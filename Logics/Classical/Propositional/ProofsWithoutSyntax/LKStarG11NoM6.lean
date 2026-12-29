import ProofsWithoutSyntax.LKStarG11Clear

/-! # G11-b: the rules M6 are redundant between ordinary proofs

`local_m6`: beside a stack that can be used, M6 follows from M1. `global_m6`: a step M6 anywhere
in a proof of a provable sequent of literals and conjunctions follows, because every root is
contracted from two copies and the first copies form such a stack. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Slim

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Plain Nrm kill hat kill_kill kill_congr kill_none occurs_kill
  concl_kill nrm_hat SRule SStep)

variable {b : Bool} {p q s t t' u v ρ : MPT} {x y z w a c d : Addr} {A B C D E F : Formula}
  {r : URule} {f g : Addr → Prop} {n m i : ℕ} {l k j : List (Addr × Formula)}

/-! ## M6 beside a stack -/

/-- A marked root beside a stack is a weakening. -/
lemma mark_weak (k : Plain p) (F₀ : Full l) (h : MGood (wks l (.mark y p))) :
    ∃ C v, Walk false (wks l (.mark y p)) (.wk y C v) := by
  have g := wks_good h
  have e : kill (fun _ => False) (hat p) = hat p := kill_none (nrm_hat k) (by simp)
  have a := (walk_hat k g.mark).mark (x := y)
  have g₁ := a.good g
  have c := push_all (nrm_hat k) (fun _ => False) y (by rwa [e])
  rw [e] at c
  have a₁ := wks_walk l (a.trans c)
  have h₁ := a₁.good h
  obtain ⟨v,kv,e₁,G⟩ := clear (b := false) (nrm_hat k).kill F₀ h₁
  have m : (kill (y <:+ ·) (hat p)).concl y ≠ none := by
    rw [← (a.trans c).concl]; exact g.1.2
  have gv := G y m (by rw [kill_kill (nrm_hat k)]; exact kill_congr fun _ _ => by simp)
  have h₂ := e₁.good h₁
  obtain ⟨C,v',e₂,-⟩ := expose (b := false) kv h₂ (by
    rw [← e₁.concl,wks_base h₁ m]; exact m) gv
  exact ⟨C,v',a₁.trans (e₁.trans e₂)⟩

lemma local_m6R (k : Plain p) (F₀ : Full l)
    (h : MGood (wks l (.and x (.mark (0::x) p) q)))
    (h' : MGood (wks l (.and x (.mark (0::x) p) (.mark (1::x) q)))) :
    Walk false (wks l (.and x (.mark (0::x) p) q))
      (wks l (.and x (.mark (0::x) p) (.mark (1::x) q))) := by
  have a := wks_andL (b := false) h
  have h₁ := a.good h
  obtain ⟨C,v,e⟩ := mark_weak k F₀ h₁.and.1
  have a₁ := a.trans (e.andL (x := x) (t := q))
  have a₂ := (wks_andL (b := false) h').trans (e.andL (x := x) (t := .mark (1::x) q))
  exact a₁.trans ((Walk.rule .m1R (a₁.good h)).trans a₂.symm)

lemma local_m6L (k : Plain q) (F₀ : Full l)
    (h : MGood (wks l (.and x p (.mark (1::x) q))))
    (h' : MGood (wks l (.and x (.mark (0::x) p) (.mark (1::x) q)))) :
    Walk false (wks l (.and x p (.mark (1::x) q)))
      (wks l (.and x (.mark (0::x) p) (.mark (1::x) q))) := by
  have a := wks_andR (b := false) h
  have h₁ := a.good h
  obtain ⟨C,v,e⟩ := mark_weak k F₀ h₁.and.2
  have a₁ := a.trans (e.andR (x := x) (t := p))
  have a₂ := (wks_andR (b := false) h').trans (e.andR (x := x) (t := .mark (0::x) p))
  exact a₁.trans ((Walk.rule .m1L (a₁.good h)).trans a₂.symm)

/-! ## M6 in a context -/

/-- One step M6 in a context without Mix. -/
inductive M6 : MPT → MPT → Prop where
  | R {x : Addr} {p q : MPT} : Plain p →
      M6 (.and x (.mark (0::x) p) q) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | L {x : Addr} {p q : MPT} : Plain q →
      M6 (.and x p (.mark (1::x) q)) (.and x (.mark (0::x) p) (.mark (1::x) q))
  | wk {x : Addr} {A : Formula} {p q : MPT} : M6 p q → M6 (.wk x A p) (.wk x A q)
  | un {r : URule} {x : Addr} {p q : MPT} : M6 p q → M6 (.un r x p) (.un r x q)
  | mark {x : Addr} {p q : MPT} : M6 p q → M6 (.mark x p) (.mark x q)
  | andL {x : Addr} {p q t : MPT} : M6 p q → M6 (.and x p t) (.and x q t)
  | andR {x : Addr} {p q t : MPT} : M6 p q → M6 (.and x t p) (.and x t q)

lemma M6.walk (e : M6 t t') (h : MGood t) : Walk true t t' := by
  induction e with
  | R => exact .rule (.m6R rfl) h
  | L => exact .rule (.m6L rfl) h
  | wk _ i => exact (i h.wk).wk
  | un _ i => exact (i h.un).un
  | mark _ i => exact (i h.mark).mark
  | andL _ i => exact (i h.and.1).andL
  | andR _ i => exact (i h.and.2).andR

lemma plain_addr {σ : Addr → Addr} (k : Plain p) : Plain (p.readdress σ) :=
  ⟨(starFree_readdress _ _).mpr k.1,by rw [mMixes_addr]; exact k.2⟩

lemma M6.readdress {σ : Addr → Addr} (e : M6 t t')
    (h : ∀ y, t.Principals y → ∀ d, σ (d::y) = d :: σ y) :
    M6 (t.readdress σ) (t'.readdress σ) := by
  induction e with
  | @R x p q k =>
    have a := h x (.inl rfl)
    simp only [MPT.readdress,a]
    exact .R (plain_addr k)
  | @L x p q k =>
    have a := h x (.inl rfl)
    simp only [MPT.readdress,a]
    exact .L (plain_addr k)
  | wk _ i => exact .wk (i h)
  | un _ i => exact .un (i fun y m => h y (.inr m))
  | mark _ i => exact .mark (i h)
  | andL _ i => exact .andL (i fun y m => h y (.inr (.inl m)))
  | andR _ i => exact .andR (i fun y m => h y (.inr (.inr m)))

theorem stack_m6 (e : M6 t t') (F₀ : Full l) (h : MGood (wks l t)) :
    Walk false (wks l t) (wks l t') := by
  have h' : MGood (wks l t') := (wks_walk l (e.walk (wks_good h))).good h
  induction e with
  | R k => exact local_m6R k F₀ h h'
  | L k => exact local_m6L k F₀ h h'
  | @wk x A p q _ i =>
    have pe : (l ++ [(x,A)]).Perm ((x,A)::l) := List.perm_append_singleton _ _
    have a := wks_perm (b := false) pe (t := p) (by rw [wks_append]; exact h)
    have a' := wks_perm (b := false) pe (t := q) (by rw [wks_append]; exact h')
    rw [wks_append] at a a'
    exact Walk.trans a (((i (a.good h).wk (a'.good h').wk).wk).trans a'.symm)
  | un _ i =>
    have a := wks_un (b := false) h
    have a' := wks_un (b := false) h'
    exact a.trans ((i (a.good h).un (a'.good h').un).un.trans a'.symm)
  | mark _ i =>
    have a := wks_mark (b := false) h
    have a' := wks_mark (b := false) h'
    exact a.trans ((i (a.good h).mark (a'.good h').mark).mark.trans a'.symm)
  | andL _ i =>
    have a := wks_andL (b := false) h
    have a' := wks_andL (b := false) h'
    exact a.trans ((i (a.good h).and.1 (a'.good h').and.1).andL.trans a'.symm)
  | andR _ i =>
    have a := wks_andR (b := false) h
    have a' := wks_andR (b := false) h'
    exact a.trans ((i (a.good h).and.2 (a'.good h').and.2).andR.trans a'.symm)

/-! ## A copy of the whole sequent -/

lemma dup_good (h : MGood p) (m : p.concl x = some A) (cA : contractible A = true)
    (b : bound p < n) :
    MGood (.un .ctr x (.wk (2::x) A (p.readdress (pushTo 3 x n)))) := by
  have k : p.concl x ≠ none := by simp [m]
  have a := pushTo_concl (i := 3) h m b
  refine h.build ⟨⟨(wf_readdress _ _ (pushTo_respects h k b)).mpr h.1,by simp [a,h.child_none k 2]⟩,
    by simp [URule.seq,MPT.concl,addRoot,a,cA],by simp [MPT.concl,addRoot,a]⟩ ?_
  funext y
  by_cases e : y = x
  · simp [MPT.concl,addRoot,e,URule.seq,cA,a,m]
  by_cases f : y = 2::x
  · simp [MPT.concl,unOp,URule.digits,f,h.child_none k 2]
  by_cases g : y = 3::x
  · simp [MPT.concl,unOp,URule.digits,g,h.child_none k 3]
  simp [MPT.concl,unOp,URule.digits,addRoot,e,f,g,a]

lemma dup_walk (h : MGood p) (m : p.concl x = some A) (cA : contractible A = true)
    (b₁ : bound p < n) :
    Walk b (.un .ctr x (.wk (2::x) A (p.readdress (pushTo 3 x n)))) p := by
  have w := dup_good h m cA b₁
  have e := Walk.rule (b := b) (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) w
  have d := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) w).1
  have a := drop_children w.un.wk d
  have k : p.concl x ≠ none := by simp [m]
  have child := pushTo_respects (i := 3) h k b₁
  have pri (y) (o : p.Principals y) :
      (p.readdress (pushTo 3 x n)).Principals (pushTo 3 x n y) := by
    clear h w e d a m k b₁ child
    induction p <;> simp only [MPT.readdress,MPT.Principals,Equiv.apply_eq_iff_eq] at * <;> tauto
  have i : p.readdress id = p := by
    clear h w e d a m k b₁ child pri
    induction p <;> simp [MPT.readdress, *]
  have eq : (p.readdress (pushTo 3 x n)).readdress (dropCopy x 3) = p := by
    rw [readdress_twice]
    refine Eq.trans ?_ i
    apply readdress_congr h.1 _ (fun _ _ _ => rfl)
    · intro y v
      change dropCopy x 3 (pushTo 3 x n y) = y
      by_cases f : x <:+ y
      · rw [← h.2 x y k v f,pushTo_main]
        exact drop_append x 3 []
      rw [pushTo_out n f,drop_out f]
    intro y o j
    simp only [Function.comp_apply, child y o j,a _ (pri y o)]
  rw [eq] at e
  exact e

theorem copies_m6 (l k : List (Addr × Formula)) (e : M6 t t') (h : MGood (wks k t))
    (nd : (l.map Prod.fst).Nodup) (hl : ∀ e ∈ l, t.concl e.1 = some e.2) (F₀ : Full (l ++ k)) :
    Walk false (wks k t) (wks k t') := by
  induction l generalizing k t t' with
  | nil => exact stack_m6 e F₀ h
  | cons e₀ l ih =>
    obtain ⟨x,A⟩ := e₀
    have cA : contractible A = true := F₀.2.2 (x,A) (by simp)
    have g := wks_good h
    have w := e.walk g
    have g' := w.good g
    have m : t.concl x = some A := hl (x,A) (by simp)
    have m' : t'.concl x = some A := by rw [← w.concl]; exact m
    have k₀ : t.concl x ≠ none := by simp [m]
    let n := max (bound t) (bound t') + 1
    have b₁ : bound t < n := Nat.lt_succ_of_le (le_max_left _ _)
    have b₂ : bound t' < n := Nat.lt_succ_of_le (le_max_right _ _)
    have d := wks_walk k (dup_walk (b := false) g m cA b₁).symm
    have d' := wks_walk k (dup_walk (b := false) g' m' cA b₂).symm
    have hd := d.good h
    have h' : MGood (wks k t') := (wks_walk k w).good h
    have hd' := d'.good h'
    have o := wks_un (b := false) hd
    have o' := wks_un (b := false) hd'
    have ho := (o.good hd).un
    have ho' := (o'.good hd').un
    have pe : (k ++ [(2::x,A)]).Perm ((2::x,A)::k) := List.perm_append_singleton _ _
    have s := wks_perm (b := false) pe (t := t.readdress (pushTo 3 x n))
      (by rw [wks_append]; exact ho)
    have s' := wks_perm (b := false) pe (t := t'.readdress (pushTo 3 x n))
      (by rw [wks_append]; exact ho')
    rw [wks_append] at s s'
    have hs := s.good ho
    have nl : x ∉ l.map Prod.fst := (List.nodup_cons.mp nd).1
    have fresh : ∀ B, (x,B) ∉ l ++ k := by
      intro B i
      rcases List.mem_append.mp i with i | i
      · exact nl (List.mem_map.mpr ⟨_,i,rfl⟩)
      · exact k₀ (wks_fresh h i)
    have F₁ : Full (l ++ ((2::x,A)::k)) :=
      (Full.copy (l := l ++ k) F₀ 2 fresh).perm List.perm_middle.symm
    have r := ih ((2::x,A)::k) (e.readdress (pushTo_respects (i := 3) g k₀ b₁)) hs
      (List.nodup_cons.mp nd).2 (by
        intro e₁ i
        rw [pushTo_concl g m b₁]
        have q := hl e₁ (by simp [i])
        have n₁ : e₁.1 ≠ x := fun f => nl (f ▸ List.mem_map.mpr ⟨_,i,rfl⟩)
        have n₂ : e₁.1 ≠ 3::x := by
          intro f; rw [f,g.child_none k₀ 3] at q; cases q
        simp [n₁,n₂,q]) F₁
    exact d.trans (o.trans ((Walk.trans s (r.trans (Walk.symm s'))).un.trans (o'.symm.trans d'.symm)))

/-- The addresses of a proof. -/
def occs : MPT → List Addr
  | .ax a c _ => [a,c]
  | .star => []
  | .wk x _ p | .un _ x p => x :: occs p
  | .mark _ p => occs p
  | .and x p q => x :: (occs p ++ occs q)
  | .mix p q => occs p ++ occs q

lemma mem_occs (o : p.Occurs z) : z ∈ occs p := by
  induction p with
  | ax => exact List.mem_cons.mpr (Or.imp_right List.mem_singleton.mpr o)
  | star => exact o.elim
  | wk _ _ _ i | un _ _ _ i => exact List.mem_cons.mpr (o.imp_right i)
  | mark _ _ i => exact i o
  | and _ _ _ i j => exact List.mem_cons.mpr (o.imp_right fun o => List.mem_append.mpr (o.imp i j))
  | mix _ _ i j => exact List.mem_append.mpr (o.imp i j)

def rootList (p : MPT) : List (Addr × Formula) :=
  ((occs p).dedup.filter (fun z => (p.concl z).isSome)).map
    fun z => (z,(p.concl z).getD (.lit 0 false))

lemma mem_rootList (_ : p.WF) (m : p.concl z = some B) : (z,B) ∈ rootList p := by
  refine List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨List.mem_dedup.mpr (mem_occs ?_),by simp [m]⟩,
    by simp [m]⟩
  exact MPT.occurs_of_concl (by simp [m])

lemma of_mem_rootList (m : (z,B) ∈ rootList p) : p.concl z = some B := by
  obtain ⟨y,k,e⟩ := List.mem_map.mp m
  obtain ⟨-,k⟩ := List.mem_filter.mp k
  cases e
  obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp k
  simp [hA]

/-- A sequent with a conjunction in a proof has a root that is not a literal. -/
lemma M6.compound (e : M6 t t') (h : MGood t) :
    ∃ y D, t.concl y = some D ∧ ∀ i j, D ≠ .lit i j := by
  have conj {x : Addr} {p q : MPT} (h : MGood (.and x p q)) :
      ∃ y D, (MPT.and x p q).concl y = some D ∧ ∀ i j, D ≠ .lit i j := by
    obtain ⟨A,hA⟩ := Option.ne_none_iff_exists'.mp h.and_facts.1
    obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp h.and_facts.2.1
    exact ⟨x,.conj A B,by simp [MPT.concl,andOp_self,andSeq,hA,hB,andV],by simp⟩
  induction e with
  | R | L | andL | andR => exact conj h
  | mark _ i => exact i h.mark
  | @wk x A p q _ i =>
    obtain ⟨y,D,m,n⟩ := i h.wk
    refine ⟨y,D,?_,n⟩
    rwa [concl_wk_ne (by rintro rfl; rw [h.1.2] at m; cases m)]
  | @un r x p q _ i =>
    obtain ⟨y,D,m,n⟩ := i h.un
    by_cases o : y ∈ Inputs r x
    · obtain ⟨X,hX⟩ := Option.ne_none_iff_exists'.mp h.un_seq
      refine ⟨x,X,hX,?_⟩
      simp only [MPT.concl,unOp_self] at hX
      cases r with
      | or₀ B =>
        obtain rfl : y = 0::x := by simpa [Inputs,URule.digits] using o
        simp [URule.seq,m] at hX; subst hX; simp
      | or₁ B =>
        obtain rfl : y = 1::x := by simpa [Inputs,URule.digits] using o
        simp [URule.seq,m] at hX; subst hX; simp
      | or₂ =>
        obtain ⟨A,hA⟩ := Option.ne_none_iff_exists'.mp
          (URule.input_ne_none h.1.2.1 (z := 0::x) (by simp [URule.digits]))
        obtain ⟨B,hB⟩ := Option.ne_none_iff_exists'.mp
          (URule.input_ne_none h.1.2.1 (z := 1::x) (by simp [URule.digits]))
        simp [URule.seq,hA,hB] at hX; subst hX; simp
      | ctr =>
        obtain ⟨A,h₂,h₃,cA⟩ := ctr_seq_ne_none h.1.2.1
        have e : X = A := by have := ctr_seq_eq h₂ h₃ cA; rw [this] at hX; exact (Option.some.inj hX).symm
        have e' : D = A := by
          have o' : y = 2::x ∨ y = 3::x := by simpa [Inputs,URule.digits] using o
          rcases o' with rfl | rfl
          · rw [h₂] at m; exact (Option.some.inj m).symm
          · rw [h₃] at m; exact (Option.some.inj m).symm
        exact e.trans e'.symm ▸ n
    · have k : y ≠ x := by rintro rfl; rw [h.1.2.2] at m; cases m
      exact ⟨y,D,by simpa only [MPT.concl,unOp_of_ne _ _ k o] using m,n⟩

/-- **A step M6 in a proof of a provable sequent of literals and conjunctions.** -/
theorem global_m6 (e : M6 t t') (h : MGood t) (o : Clean ρ) (hρ : MGood ρ)
    (c : ρ.concl = t.concl) (n : ∀ x A B, t.concl x ≠ some (.disj A B)) : Walk false t t' := by
  refine copies_m6 (rootList t) [] e h ?_ (fun e m => of_mem_rootList m) ?_
  · have : (rootList t).map Prod.fst = (occs t).dedup.filter (fun z => (t.concl z).isSome) := by
      simp [rootList,List.map_map,Function.comp_def]
    rw [this]; exact (List.nodup_dedup _).filter _
  · rw [List.append_nil]
    refine ⟨⟨ρ,o,hρ,fun z B m => mem_rootList h.1 (by rwa [← c])⟩,?_,?_⟩
    · obtain ⟨y,D,m,k⟩ := e.compound h
      cases D with
      | lit i j => exact (k i j rfl).elim
      | disj A B => exact (n y A B m).elim
      | conj E F => exact ⟨y,E,F,mem_rootList h.1 m⟩
    · rintro ⟨z,B⟩ m
      have m := of_mem_rootList m
      cases B with
      | disj A B => exact (n z A B m).elim
      | lit | conj => rfl

/-! ## Paths -/

lemma M6.ctx (C : Context) (e : M6 p q) (k : mMixes (C.plug p) = 0) :
    M6 (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact e
  | wk _ _ _ i => exact .wk (i k)
  | un _ _ _ i => exact .un (i k)
  | mark _ _ i => exact .mark (i k)
  | andL _ _ _ i => exact .andL (i (Nat.add_eq_zero_iff.mp k).1)
  | andR _ _ _ i => exact .andR (i (Nat.add_eq_zero_iff.mp k).2)
  | mixL => simp [Context.plug,mMixes] at k
  | mixR => simp [Context.plug,mMixes] at k

lemma split_rule (e : SRule p q) (h : MGood p) (k : Plain p) : Walk false p q ∨ M6 p q := by
  cases e with
  | o2 => exact .inl (.rule (.o2 (.inr ⟨rfl,rfl⟩)) h)
  | ww => exact .inl (.rule .ww h)
  | wun _ i => exact .inl (.rule (.wun i) h)
  | wandL i => exact .inl (.rule (.wandL i) h)
  | wandR i => exact .inl (.rule (.wandR i) h)
  | o3a => exact .inl (.rule .o3a h)
  | o3b => exact .inl (.rule .o3b h)
  | o3d => exact .inl (.rule .o3d h)
  | m2un => exact .inl (.rule .m2un h)
  | m2side _ n => exact .inl (.rule (.m2side n) h)
  | m2wk n => exact .inl (.rule (.m2wk n) h)
  | m2and => exact .inl (.rule .m2and h)
  | m2andL a n => exact .inl (.rule (.m2andL a n) h)
  | m2andR a n => exact .inl (.rule (.m2andR a n) h)
  | m3 => exact .inl (.rule (.m3 rfl) h)
  | flip => exact .inl (.rule .flip h)
  | drop => exact .inl (.rule .drop h)
  | m6R => exact .inr (.R (plain_and k).1)
  | m6L => exact .inr (.L (plain_and k).2)

lemma split_step (e : SStep p q) (k : Plain p) : Walk false p q ∨ M6 p q := by
  induction e with
  | rule m h => exact split_rule m h k
  | perm m => exact .inl (.perm m)
  | ctx C _ i => exact (i (Small.plain_plug k)).imp (·.ctx C) fun e => e.ctx C k.2

theorem walk_m6 (e : Small.Walk p q) (h : MGood p) (k : Plain p) (o : Clean ρ) (hρ : MGood ρ)
    (c : ρ.concl = p.concl) (n : ∀ x A B, p.concl x ≠ some (.disj A B)) : Walk false p q := by
  induction e with
  | rel p q s => exact (split_step s k).elim id fun e => global_m6 e h o hρ c n
  | refl => exact .refl _
  | symm p q e i =>
    have e' := Small.Walk.symm e
    have c' := Small.Walk.concl e
    exact (i (e'.good h) (small_plain e' k) (c.trans c'.symm) (c' ▸ n)).symm
  | trans p q t e _ i j =>
    have c' := Small.Walk.concl e
    exact (i h k c n).trans (j (Small.Walk.good e h) (small_plain e k) (c.trans c') (c' ▸ n))

lemma clean_embed (a : WPT) (m : mMixes (embed a) = 0) : Clean (embed a) := by
  induction a with
  | ax => exact .ax
  | wk _ _ _ i => exact .wk (i m)
  | un _ _ _ i => exact .un (i m)
  | and _ _ _ i j =>
    exact .and (i (Nat.add_eq_zero_iff.mp m).1) (j (Nat.add_eq_zero_iff.mp m).2)
  | mix => simp [embed,mMixes] at m

/-- Expose a chosen occurrence, returning an ordinary premise. -/
theorem open_or {a : WPT} (h : MGood (embed a)) (m : mMixes (embed a) = 0)
    (e : (embed a).concl x = some (.disj A B)) :
    ∃ b, Walk false (embed a) (embed (.un .or₂ x b)) ∧ cost b < cost a := by
  induction a with
  | ax =>
    simp only [embed,MPT.concl,axOp] at e
    split_ifs at e <;> cases e
  | mix => simp [embed,mMixes] at m
  | wk y D a i =>
    by_cases d : x = y
    · subst y
      simp [embed,MPT.concl,addRoot] at e
      subst D
      exact ⟨.wk (1::x) B (.wk (0::x) A a), Route.fillBoth h,
        by simp [cost,orWeight]; omega⟩
    have f : (embed a).concl x = some (.disj A B) := by
      simpa [embed,MPT.concl,addRoot,d] using e
    have l := h.apart x (by simp [f])
    obtain ⟨b,j,k⟩ := i h.wk m f
    have r := j.wk (x:=y) (A:=D)
    exact ⟨.wk y D b,r.trans (Route.intoUn l (r.good h)),by simp [cost,k]⟩
  | un r y a i =>
    by_cases d : x = y
    · subst y
      cases r with
      | or₀ D => exact ⟨.wk (1::x) D a,Route.fillR h,by simp [cost,unaryWeight]⟩
      | or₁ D => exact ⟨.wk (0::x) D a,Route.fillL h,by simp [cost,unaryWeight]⟩
      | or₂ => exact ⟨a,Walk.refl _,by simp [cost,unaryWeight]⟩
      | ctr =>
        obtain ⟨D,l,k,u⟩ := ctr_seq_ne_none h.1.2.1
        have c := ctr_seq_eq l k u
        change (MPT.un .ctr x (embed a)).concl x = _ at e
        rw [MPT.concl,unOp_self,c] at e
        cases Option.some.inj e
        contradiction
    have l := roots_indep h.2 h.un_seq (show (embed (WPT.un r y a)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : (embed a).concl x = some (.disj A B) := by
      simpa only [embed,MPT.concl,unOp_of_ne _ _ d (l.symm.not_mem_inputs r)] using e
    obtain ⟨b,j,k⟩ := i h.un m f
    have v := j.un (r:=r) (x:=y)
    exact ⟨.un r y b,v.trans (Walk.perm (.uu l (v.good h))),by simp [cost,k]⟩
  | and y a b i j =>
    by_cases d : x = y
    · subst y
      simp only [embed,MPT.concl,andOp_self,andSeq,andV] at e
      split at e <;> cases e
    have l := roots_indep h.2 h.and_self (show (embed (WPT.and y a b)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : ((embed a).concl x).or ((embed b).concl x) = some (.disj A B) :=
      (and_concl_of_ne d (l.symm.ne_cons 0) (l.symm.ne_cons 1)).symm.trans e
    change mMixes (embed a) + mMixes (embed b) = 0 at m
    obtain ⟨ma,mb⟩ := Nat.add_eq_zero_iff.mp m
    rcases h.1.2.2.2.2.2.2 x with u|u
    · obtain ⟨v,r,k⟩ := j h.and.2 mb ((or_eq_right u).symm.trans f)
      have w := r.andR (x:=y) (t:=embed a)
      exact ⟨.and y a v,w.trans (Walk.perm (.andR l (w.good h))),by simp [cost,k]⟩
    obtain ⟨v,r,k⟩ := i h.and.1 ma ((or_eq_left u).symm.trans f)
    have w := r.andL (x:=y) (t:=embed b)
    exact ⟨.and y v b,w.trans (Walk.perm (.andL l (w.good h))),by simp [cost,k]⟩

lemma walk_mixes (e : Walk b p q) : mMixes p = mMixes q := by
  induction e with
  | rel _ _ s => exact s.mixes
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

/-- **Without M6, equal Mix-free proofs are joined.** -/
theorem walk_of_iso {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0) :
    Walk false (embed a) (embed b) := by
  by_cases l : ∀ x A B, (embed a).concl x ≠ some (.disj A B)
  · exact walk_m6 (Small.walk_of_iso hp hq d e ma mb) hp ⟨embed_starFree _,ma⟩
      (clean_embed a ma) hp rfl l
  push Not at l
  obtain ⟨x,A,B,m⟩ := l
  obtain ⟨a',u,k⟩ := open_or hp ma m
  obtain ⟨b',v,_⟩ := open_or hq mb (d ▸ m)
  have h := u.good hp
  have w := v.good hq
  have eq := u.concl.symm.trans (d.trans v.concl)
  have iso := (u.old.sound hp).symm.trans (e.trans (v.old.sound hq))
  obtain ⟨c,f⟩ := reflect_or h w eq iso
  have j := walk_of_iso (a:=a') (b:=b') h.un w.un c f
    ((walk_mixes u).symm.trans ma) ((walk_mixes v).symm.trans mb)
  exact u.trans (j.un.trans v.symm)
termination_by cost a

/-- **Without M3, equal Mix-free proofs are joined.** -/
theorem walk_of_iso' {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0) :
    Walk true (embed a) (embed b) := by
  have h := hat_walk (Small.walk_of_iso hp hq d e ma mb) ⟨embed_starFree _,ma⟩ hp
  rwa [hat_embed,hat_embed] at h

end PWS.LKStar.Weak.Marked.Slim
