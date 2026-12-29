import ProofsWithoutSyntax.LKStarFSem

/-! # Lemma G‡ and isomorphism for the full syntax

A context acts on the drawing and the forced tokens of its hole through the
generic operations of `Marked.Trace`. The hub of a plugged tree depends only on
the evaluated hub of the hole. Contexts may contain contraction on any
formula and compound identities.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked (Clear Eligible pool pool_valid pool_greatest harvest passing Trace
  keep_rename skew_rename_iff amalgamate injL injR)

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : FPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

def raw (p : FPT) (f : p.Wire → ι) : Trace ι := ⟨lax p f, forced p f⟩
def tidy (p : FPT) (f : p.Wire → ι) : Trace ι := ⟨sem p f, ∅⟩

lemma raw_cap (h : FGood t) (hf : Function.Injective f) (s : Set.range f ⊆ J) :
    (raw t f).cap J = raw t f := by
  simp only [raw,Trace.cap,cut_self h hf s,Trace.mk.injEq,true_and]
  ext u
  exact ⟨And.left,fun m => ⟨m,s (forced_range h hf m)⟩⟩

def Trim (p : FPT) (f : p.Wire → ι) (X : Trace ι) : Prop :=
  ∃ J : Set ι, (Set.range f)ᶜ ⊆ J ∧ X = (raw p f).cap J ∧ (∀ K, Accept p f K → K ⊆ J)

lemma trim_tidy (h : FGood t) (hf : Function.Injective f) : Trim t f (tidy t f) := by
  let K := pool t.concl (lax t f) (forced t f)
  refine ⟨K ∪ (Set.range f)ᶜ,Set.subset_union_right,?_,fun _ v => v.subset_pool.trans
    Set.subset_union_left⟩
  have e := cut_range h hf (K := K) (J := K ∪ (Set.range f)ᶜ)
    (fun i => (or_iff_left (fun a => a ⟨i,rfl⟩)).symm)
  refine congrArg₂ Trace.mk e ?_
  ext u
  exact ⟨False.elim, fun ⟨m,a⟩ => a.elim (fun b => (pool_valid _ _ _).2 m b)
    (fun b => b (forced_range h hf m))⟩

lemma Trim.up {X : Trace ι} {i : p.Wire → ι} (h : Trim t f X)
    (B : Trace ι → Trace ι) (r : Set.range f ⊆ Set.range i)
    (a : ∀ K, Accept p i K → Accept t f K)
    (c : ∀ J, (Set.range f)ᶜ ⊆ J → ((raw p i).cap J) = B ((raw t f).cap J)) :
    Trim p i (B X) := by
  obtain ⟨J,s,rfl,d⟩ := h
  exact ⟨J,(Set.compl_subset_compl.mpr r).trans s,(c J s).symm,fun K v => d K (a K v)⟩

def Context.fill (p : FPT) (B : (p.Wire → ι) → Trace ι) :
    (C : Context) → ((C.plug p).Wire → ι) → Trace ι
  | .hole, f => B f
  | .wk x _ C, f => (C.fill p B f).wk x
  | .un r x C, f => (C.fill p B f).un r x
  | .mark x C, f => (C.fill p B f).mark x
  | .andL x C q, f => (C.fill p B (f ∘ Sum.inl)).pair (raw q (f ∘ Sum.inr)) x
  | .andR x q C, f => (raw q (f ∘ Sum.inl)).pair (C.fill p B (f ∘ Sum.inr)) x
  | .mixL C q, f => (C.fill p B (f ∘ Sum.inl)).mix (raw q (f ∘ Sum.inr))
  | .mixR q C, f => (raw q (f ∘ Sum.inl)).mix (C.fill p B (f ∘ Sum.inr))

variable {C : Context} {i : (C.plug p).Wire → ι}

theorem Context.fill_raw (C : Context) (p : FPT) (f : (C.plug p).Wire → ι) :
    C.fill p (raw p) f = raw (C.plug p) f := by
  induction C with
  | hole => rfl
  | wk x _ _ ih => exact congrArg (fun X => X.wk x) (ih f)
  | un r x _ ih => exact congrArg (fun X => X.un r x) (ih f)
  | mark x _ ih => exact congrArg (fun X => X.mark x) (ih f)
  | andL x _ q ih => exact congrArg (fun X => X.pair (raw q (f ∘ Sum.inr)) x) (ih (f ∘ Sum.inl))
  | andR x q _ ih => exact congrArg (fun X => (raw q (f ∘ Sum.inl)).pair X x) (ih (f ∘ Sum.inr))
  | mixL _ q ih => exact congrArg (fun X => X.mix (raw q (f ∘ Sum.inr))) (ih (f ∘ Sum.inl))
  | mixR q _ ih => exact congrArg (fun X => (raw q (f ∘ Sum.inl)).mix X) (ih (f ∘ Sum.inr))

lemma Context.fill_tidy (h : FGood (C.plug p)) (hi : Function.Injective i) :
    Trim (C.plug p) i (C.fill p (tidy p) i) := by
  induction C with
  | hole => exact trim_tidy h hi
  | wk x A C ih =>
    exact (ih h.wk hi).up (fun X => X.wk x) (Set.Subset.refl _)
      (fun _ v => ⟨(valid_wk h).mp v.1,v.2⟩) (fun J _ => Marked.Trace.cap_wk (raw (C.plug p) i) (x:=x) J)
  | mark x C ih =>
    exact (ih h.mark hi).up (fun X => X.mark x) (Set.Subset.refl _)
      (fun _ v => ⟨v.1,fun _ a => v.2 (.inl a)⟩) (fun J _ => Marked.Trace.cap_mark (raw (C.plug p) i) (x:=x) J)
  | un r x C ih =>
    exact (ih h.un hi).up (fun X => X.un r x) (Set.Subset.refl _)
      (fun _ v => ⟨valid_shrink ((valid_un h hi).mp v.1) (Set.empty_subset _),v.2⟩)
      (fun J _ => Marked.Trace.cap_un (raw (C.plug p) i) (x:=x) (r:=r) J)
  | andL x C q ih =>
    have hi' := hi.comp Sum.inl_injective
    refine (ih h.and.1 hi').up (fun X => X.pair (raw q (i ∘ Sum.inr)) x)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inl w,rfl⟩)
      (fun _ v => (accept_and h hi v).1) ?_
    intro J a
    have e := raw_cap h.and.2 (hi.comp Sum.inr_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Marked.Trace.cap_pair (raw (C.plug p) (i ∘ Sum.inl)) (raw q (i ∘ Sum.inr)) (x:=x) J).trans
      (congrArg (fun Y => ((raw (C.plug p) (i ∘ Sum.inl)).cap J).pair Y x) e)
  | andR x q C ih =>
    have hi' := hi.comp Sum.inr_injective
    refine (ih h.and.2 hi').up (fun X => (raw q (i ∘ Sum.inl)).pair X x)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inr w,rfl⟩)
      (fun _ v => (accept_and h hi v).2) ?_
    intro J a
    have e := raw_cap h.and.1 (hi.comp Sum.inl_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Marked.Trace.cap_pair (raw q (i ∘ Sum.inl)) (raw (C.plug p) (i ∘ Sum.inr)) (x:=x) J).trans
      (congrArg (fun Y => Y.pair ((raw (C.plug p) (i ∘ Sum.inr)).cap J) x) e)
  | mixL C q ih =>
    have hi' := hi.comp Sum.inl_injective
    refine (ih h.mix.1 hi').up (fun X => X.mix (raw q (i ∘ Sum.inr)))
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inl w,rfl⟩)
      (fun _ v => (accept_mix h v).1) ?_
    intro J a
    have e := raw_cap h.mix.2 (hi.comp Sum.inr_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Marked.Trace.cap_mix (raw (C.plug p) (i ∘ Sum.inl)) (raw q (i ∘ Sum.inr)) J).trans
      (congrArg (fun Y => ((raw (C.plug p) (i ∘ Sum.inl)).cap J).mix Y) e)
  | mixR q C ih =>
    have hi' := hi.comp Sum.inr_injective
    refine (ih h.mix.2 hi').up (fun X => (raw q (i ∘ Sum.inl)).mix X)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inr w,rfl⟩)
      (fun _ v => (accept_mix h v).2) ?_
    intro J a
    have e := raw_cap h.mix.1 (hi.comp Sum.inl_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Marked.Trace.cap_mix (raw q (i ∘ Sum.inl)) (raw (C.plug p) (i ∘ Sum.inr)) J).trans
      (congrArg (fun Y => Y.mix ((raw (C.plug p) (i ∘ Sum.inr)).cap J)) e)

/-- Lemma G‡. The outer hub sees only the marks of the context when its
hole has already been evaluated. -/
theorem lemmaG (h : FGood (C.plug p)) (hi : Function.Injective i) :
    sem (C.plug p) i = (C.fill p (tidy p) i).read (C.plug p).concl := by
  obtain ⟨J,_,e,a⟩ := Context.fill_tidy h hi
  rw [e]
  exact ((raw (C.plug p) i).read_cap a).symm
variable {j : ι → κ}

lemma forced_comp (t : FPT) (f : t.Wire → ι) (j : ι → κ) :
    forced t (j ∘ f) = Prod.map j id '' forced t f := by
  induction t with
  | star | ax | ident => simp [forced]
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

theorem sem_comp (t : FPT) (f : t.Wire → ι) (hj : Function.Injective j) (z : Addr) :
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
def Iso (p q : FPT) : Prop := ∃ (ι : Type) (l : p.Wire → ι) (j : q.Wire → ι),
  Function.Injective l ∧ Function.Injective j ∧ sem p l = sem q j

lemma Iso.refl (p : FPT) : Iso p p := ⟨_,id,id,Function.injective_id,Function.injective_id,rfl⟩
lemma Iso.symm (h : Iso p q) : Iso q p := by
  obtain ⟨ι,l,j,a,b,e⟩ := h
  exact ⟨ι,j,l,b,a,e.symm⟩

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
  induction C <;> simp [Context.plug,FPT.concl, *]

lemma plug_wf (C : Context) (c : p.concl = q.concl) (w : p.WF ↔ q.WF) :
    (C.plug p).WF ↔ (C.plug q).WF := by
  induction C <;> simp only [Context.plug,FPT.WF,plug_concl _ c, *]

lemma plug_good (C : Context) (c : p.concl = q.concl) (w : p.WF ↔ q.WF) :
    FGood (C.plug p) ↔ FGood (C.plug q) := by
  simp only [FGood,plug_wf C c w,plug_concl C c]

lemma layer {C : Context} (c : p.concl = q.concl) (hp : FGood (C.plug p)) (hq : FGood (C.plug q))
    {l : (C.plug p).Wire → ι} {j : (C.plug q).Wire → ι}
    (hl : Function.Injective l) (hj : Function.Injective j)
    (e : C.fill p (tidy p) l = C.fill q (tidy q) j) : Iso (C.plug p) (C.plug q) := by
  refine ⟨_,l,j,hl,hj,?_⟩
  rw [lemmaG hp hl,lemmaG hq hj,e,plug_concl C c]

lemma tidy_eq {l : p.Wire → ι} {j : q.Wire → ι} (e : sem p l = sem q j) : tidy p l = tidy q j :=
  congrArg (fun N => Trace.mk N ∅) e

theorem Iso.context (C : Context) (c : p.concl = q.concl) (a : Iso p q)
    (hp : FGood (C.plug p)) (hq : FGood (C.plug q)) : Iso (C.plug p) (C.plug q) := by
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

end PWS.LKStar.Weak.Full
