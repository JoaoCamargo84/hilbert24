import ProofsWithoutSyntax.LKStarMContext

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

variable {j : ι → κ}

lemma forced_comp (t : MPT) (f : t.Wire → ι) (j : ι → κ) :
    forced t (j ∘ f) = Prod.map j id '' forced t f := by
  induction t with
  | star | ax => simp [forced]
  | wk _ _ _ ih | un _ _ _ ih => exact ih f
  | mix _ _ l r | and _ _ _ l r =>
    simp only [forced,Set.image_union]
    exact congrArg₂ (· ∪ ·) (l (f ∘ Sum.inl)) (r (f ∘ Sum.inr))
  | mark x p ih =>
    change p.Wire → ι at f
    simp only [forced,Set.image_union]
    refine congrArg₂ (· ∪ ·) (ih f) ?_
    change {u | u ∈ endsAt (lax p (j ∘ f)) x} = Prod.map j id '' {u | u ∈ endsAt (lax p f) x}
    rw [ends_map]
    ext u; simp [Multiset.mem_map]

lemma keep_rename (j : ι → κ) (K : Set κ) (g : Graph ι) :
    keep K (g.rename j) = (keep (j ⁻¹' K) g).rename j := by
  simp only [keep,Graph.rename,Multiset.filter_map,Function.comp_def]
  rfl

lemma skew_rename_iff (hj : Function.Injective j) : Skew A (g.rename j) ↔ Skew A g := by
  refine ⟨skew_of_rename hj,?_⟩
  intro h u a m b e
  obtain ⟨⟨w,s⟩,r,d⟩ := Multiset.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  obtain ⟨v,c,n,l,k⟩ := h r b e
  refine ⟨Prod.map j id v,c,Multiset.mem_map.mpr ⟨_,n,rfl⟩,?_,k⟩
  rcases l with l|l
  · exact .inl (Multiset.mem_map.mpr ⟨_,l,rfl⟩)
  exact .inr (Multiset.mem_map.mpr ⟨_,l,rfl⟩)

lemma accept_comp (hj : Function.Injective j) {L : Set κ} :
    Accept t (j ∘ f) L ↔ Accept t f (j ⁻¹' L) := by
  constructor
  · rintro ⟨h,d⟩
    refine ⟨?_,fun u m => d (u:=Prod.map j id u) (by rw [forced_comp]; exact Set.mem_image_of_mem _ m)⟩
    intro z A g a
    have b : At t (j ∘ f) z A (g.rename j) :=
      ⟨a.1, by rw [lax_comp,a.2]; rfl⟩
    exact ⟨(skew_rename_iff hj).mp (keep_rename _ _ _ ▸ (h b).1),by simp⟩
  rintro ⟨h,d⟩
  constructor
  · intro z A g a
    have w := a.2
    rw [lax_comp] at w
    obtain ⟨k,e,rfl⟩ := Option.map_eq_some_iff.mp w
    rw [keep_rename]
    exact ⟨(skew_rename_iff hj).mpr (h ⟨a.1,e⟩).1,by simp⟩
  rw [forced_comp]
  rintro _ ⟨u,m,rfl⟩
  exact d m

theorem sem_comp (t : MPT) (f : t.Wire → ι) (hj : Function.Injective j) (z : Addr) :
    sem t (j ∘ f) z = (sem t f z).map (Graph.rename j) := by
  let L := pool t.concl (lax t (j ∘ f)) (forced t (j ∘ f))
  let K := pool t.concl (lax t f) (forced t f)
  have eq : j ⁻¹' L = K := by
    apply Set.Subset.antisymm
    · exact ((accept_comp hj).mp (show Accept t (j ∘ f) L from pool_valid _ _ _)).subset_pool
    have h : Accept t (j ∘ f) (j '' K) := (accept_comp hj).mpr (by
      rw [Set.preimage_image_eq _ hj]; exact pool_valid _ _ _)
    exact fun _ a => h.subset_pool (Set.mem_image_of_mem j a)
  change (lax t (j ∘ f) z).map (keep L) = ((lax t f z).map (keep K)).map _
  rw [lax_comp]
  cases lax t f z <;> simp only [Option.map_some,Option.map_none,keep_rename,eq]

/-- Common injective names compare exactly the surviving labelled drawings.
Unused names and erased wires need not match. -/
def Iso (p q : MPT) : Prop := ∃ (ι : Type) (l : p.Wire → ι) (j : q.Wire → ι),
  Function.Injective l ∧ Function.Injective j ∧ sem p l = sem q j

lemma Iso.refl (p : MPT) : Iso p p := ⟨_,id,id,Function.injective_id,Function.injective_id,rfl⟩
lemma Iso.symm (h : Iso p q) : Iso q p := by
  obtain ⟨ι,l,j,a,b,e⟩ := h
  exact ⟨ι,j,l,b,a,e.symm⟩

lemma amalgamate {α : Type} {l : α → ι} {r : α → κ}
    (hl : Function.Injective l) (hr : Function.Injective r) :
    ∃ v : κ → ι ⊕ κ, Function.Injective v ∧ Sum.inl ∘ l = v ∘ r := by
  let v := fun y : κ => if e : y ∈ Set.range r then Sum.inl (l e.choose) else Sum.inr y
  refine ⟨v,?_,?_⟩
  · intro a b e
    simp only [v] at e
    split_ifs at e with h k k
    · exact h.choose_spec.symm.trans ((congrArg r (hl (Sum.inl.inj e))).trans k.choose_spec)
    exact Sum.inr.inj e
  funext x
  have e : r x ∈ Set.range r := ⟨x,rfl⟩
  simp only [Function.comp_apply,v,dite_eq_left e,hr e.choose_spec]

lemma sem_post {l : p.Wire → ι} {m : q.Wire → ι}
    (e : sem p l = sem q m) (hj : Function.Injective j) :
    sem p (j ∘ l) = sem q (j ∘ m) := by
  funext z; rw [sem_comp p _ hj,sem_comp q _ hj,e]

lemma Iso.trans (a : Iso p q) (b : Iso q t) : Iso p t := by
  obtain ⟨ι,i,l,hi,hl,e⟩ := a
  obtain ⟨κ,r,k,hr,hk,d⟩ := b
  obtain ⟨v,hv,c⟩ := amalgamate hl hr
  refine ⟨_,Sum.inl ∘ i,v ∘ k,Sum.inl_injective.comp hi,hv.comp hk,?_⟩
  exact (sem_post e Sum.inl_injective).trans ((congrArg (sem q) c).trans (sem_post d hv))

lemma plug_concl (C : Context) (c : p.concl = q.concl) : (C.plug p).concl = (C.plug q).concl := by
  induction C <;> simp [Context.plug,MPT.concl, *]

lemma plug_wf (C : Context) (c : p.concl = q.concl) (w : p.WF ↔ q.WF) :
    (C.plug p).WF ↔ (C.plug q).WF := by
  induction C <;> simp only [Context.plug,MPT.WF,plug_concl _ c, *]

lemma plug_good (C : Context) (c : p.concl = q.concl) (w : p.WF ↔ q.WF) :
    MGood (C.plug p) ↔ MGood (C.plug q) := by
  simp only [MGood,plug_wf C c w,plug_concl C c]

lemma layer {C : Context} (c : p.concl = q.concl) (hp : MGood (C.plug p)) (hq : MGood (C.plug q))
    {l : (C.plug p).Wire → ι} {j : (C.plug q).Wire → ι}
    (hl : Function.Injective l) (hj : Function.Injective j)
    (e : C.fill p (tidy p) l = C.fill q (tidy q) j) : Iso (C.plug p) (C.plug q) := by
  refine ⟨_,l,j,hl,hj,?_⟩
  rw [lemmaG hp hl,lemmaG hq hj,e,plug_concl C c]

lemma injL {α β : Type} {l : α → ι} (hl : Function.Injective l) :
    Function.Injective (Sum.elim (Sum.inl ∘ l) (Sum.inr : β → ι ⊕ β)) := by
  apply sum_inj (Sum.inl_injective.comp hl) Sum.inr_injective
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,e⟩; cases e

lemma injR {α β : Type} {l : α → ι} (hl : Function.Injective l) :
    Function.Injective (Sum.elim (Sum.inr : β → ι ⊕ β) (Sum.inl ∘ l)) := by
  apply sum_inj Sum.inr_injective (Sum.inl_injective.comp hl)
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,e⟩; cases e

lemma tidy_eq {l : p.Wire → ι} {j : q.Wire → ι} (e : sem p l = sem q j) : tidy p l = tidy q j :=
  congrArg (fun N => Trace.mk N ∅) e

theorem Iso.context (C : Context) (c : p.concl = q.concl) (a : Iso p q)
    (hp : MGood (C.plug p)) (hq : MGood (C.plug q)) : Iso (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact a
  | wk x A C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.wk hq.wk
    refine layer (C:=.wk x A .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=l) (j:=j) hl hj ?_
    exact congrArg (fun X : Trace ι => X.wk x) (tidy_eq e)
  | mark x C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.mark hq.mark
    refine layer (C:=.mark x .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=l) (j:=j) hl hj ?_
    exact congrArg (fun X : Trace ι => X.mark x) (tidy_eq e)
  | un r x C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.un hq.un
    refine layer (C:=.un r x .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=l) (j:=j) hl hj ?_
    exact congrArg (fun X : Trace ι => X.un r x) (tidy_eq e)
  | andL x C t ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.and.1 hq.and.1
    refine layer (C:=.andL x .hole t) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=(Sum.elim (Sum.inl ∘ l) Sum.inr)) (j:=(Sum.elim (Sum.inl ∘ j) Sum.inr)) (injL hl) (injL hj) ?_
    exact congrArg (fun X : Trace (ι ⊕ t.Wire) => X.pair (raw t Sum.inr) x) (tidy_eq (sem_post e Sum.inl_injective))
  | andR x t C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.and.2 hq.and.2
    refine layer (C:=.andR x t .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=(Sum.elim Sum.inr (Sum.inl ∘ l))) (j:=(Sum.elim Sum.inr (Sum.inl ∘ j))) (injR hl) (injR hj) ?_
    exact congrArg (fun X : Trace (ι ⊕ t.Wire) => (raw t Sum.inr).pair X x) (tidy_eq (sem_post e Sum.inl_injective))
  | mixL C t ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.mix.1 hq.mix.1
    refine layer (C:=.mixL .hole t) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=(Sum.elim (Sum.inl ∘ l) Sum.inr)) (j:=(Sum.elim (Sum.inl ∘ j) Sum.inr)) (injL hl) (injL hj) ?_
    exact congrArg (fun X : Trace (ι ⊕ t.Wire) => X.mix (raw t Sum.inr)) (tidy_eq (sem_post e Sum.inl_injective))
  | mixR t C ih =>
    obtain ⟨ι,l,j,hl,hj,e⟩ := ih hp.mix.2 hq.mix.2
    refine layer (C:=.mixR t .hole) (p:=C.plug p) (q:=C.plug q)
      (plug_concl C c) hp hq (l:=(Sum.elim Sum.inr (Sum.inl ∘ l))) (j:=(Sum.elim Sum.inr (Sum.inl ∘ j))) (injR hl) (injR hj) ?_
    exact congrArg (fun X : Trace (ι ⊕ t.Wire) => (raw t Sum.inr).mix X) (tidy_eq (sem_post e Sum.inl_injective))

theorem Iso.ordinary {p q : WPT} (a : Iso (embed p) (embed q)) (hp : WGood p) (hq : WGood q) :
    HubIso p q := by
  obtain ⟨ι,l,j,hl,hj,e⟩ := a
  obtain ⟨u,hu,d⟩ := gc_labels hp (hl.comp (embWire p).symm.injective)
  obtain ⟨v,hv,b⟩ := gc_labels hq (hj.comp (embWire q).symm.injective)
  rw [← sem_embed] at d b
  simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at d b
  exact (hubIso_iff_gc hp hq).mpr (iso_of_lax (gc_proves hp).good (gc_proves hq).good
    hu hv (d.trans (e.trans b.symm)))

lemma iso_raw (c : p.concl = q.concl)
    {l : p.Wire → ι} {j : q.Wire → ι}
    (hl : Function.Injective l) (hj : Function.Injective j)
    (v : lax p l = lax q j) (d : forced p l = forced q j) : Iso p q :=
  ⟨_,l,j,hl,hj,by unfold sem; rw [c,v,d]⟩

lemma iso_id (c : p.concl = q.concl) (j : q.Wire → p.Wire)
    (hj : Function.Injective j) (v : lax p id = lax q j) (d : forced p id = forced q j) :
    Iso p q := iso_raw c Function.injective_id hj v d

lemma iso_step {l : p.Wire → ι} {j : q.Wire → ι} (_c : p.concl = q.concl)
    (hl : Function.Injective l) (hj : Function.Injective j)
    (v : lax p l = lax q j) (a : ∀ K, Accept p l K ↔ Accept q j K) : Iso p q := by
  have e : pool p.concl (lax p l) (forced p l) = pool q.concl (lax q j) (forced q j) := by
    ext u
    exact exists_congr fun K => and_congr_left fun _ => a K
  exact ⟨_,l,j,hl,hj,by unfold sem harvest; rw [e,v]⟩
