import ProofsWithoutSyntax.LKStarG13Schemas
import ProofsWithoutSyntax.LKStarG12Local
import ProofsWithoutSyntax.LKStarN2MixFree

/-! # G13 B1: no finite family of near schemas presents

`Schema.Near`: a raw schema has no condition `above`, and the variable of every address in a clause
occurs at a rule or at an explicit occurrence of the left frame.

* `exch_not_near`, `others_near`: in `rawFamily` exactly the two exchanges are not near.
* `special_near`: an address that a clause of a near schema moves is a bounded number of digits above
  every root of the hole below it. The base of the address is below a rule or a root of a hole of the
  left frame, and no root of another hole is strictly below either (`acts_low`, `holes_apart`).
* `near_incomplete`: so a near schema keeps the clique of `piY s` for large s, as in row c4 of G12,
  and no finite list of near schemas presents, with or without Mix. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

/-! ## The definition -/

/-- The addresses in a clause. -/
def Clause.ends : Clause → List ATm
  | .cone a b | .point a b => [a,b]

/-- The address variables at the rules of a frame. -/
def Frame.vars : Frame → List ℕ
  | .hole .. | .star => []
  | .ax a b _ => [a.var,b.var]
  | .un _ a t | .wk a _ t | .mark a t => a.var :: t.vars
  | .and a t u => a.var :: (t.vars ++ u.vars)
  | .mix t u => t.vars ++ u.vars

/-- The variable occurs at a rule or at an explicit occurrence of the left frame. -/
def Schema.Seen (S : Schema) (i : ℕ) : Prop :=
  i ∈ S.lhs.vars ∨ ∃ j ∈ S.lhs.uses, ∃ e ∈ (S.holes j).explicit, e.1.var = i

/-- The clauses move only addresses at a fixed distance from the redex. -/
structure Schema.Near (S : Schema) : Prop where
  flat : ∀ a b, Cond.above a b ∉ S.conds
  seen : ∀ h ∈ S.lhs.holes ++ S.rhs.holes, ∀ c ∈ h.2, ∀ a ∈ c.ends, S.Seen a.var

/-- The two exchanges are not near: they have conditions `above`, and the exchanged addresses have
variables that occur nowhere in the left frame. -/
theorem exch_not_near : (¬ r_exchT.Near ∧ ¬ r_exchT.Seen 1 ∧ ¬ r_exchT.Seen 2) ∧
    ¬ r_exchF.Near ∧ ¬ r_exchF.Seen 1 ∧ ¬ r_exchF.Seen 2 := by
  refine ⟨⟨fun h => h.flat _ _ (.head _),?_,?_⟩,fun h => h.flat _ _ (.head _),?_,?_⟩ <;>
    (rintro (h | ⟨j,-,e,m,h⟩)
     · simp [r_exchT,r_exchF,Frame.vars] at h
     · by_cases q : j = 2 <;> simp_all [r_exchT,r_exchF,withOcc])

/-- The other schemas of `rawFamily` are near. -/
theorem others_near (β : Bool) : (r_delT β).Near ∧ (r_delF β).Near ∧ r_unitL.Near ∧
    r_unitR.Near := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    simp [r_delT,r_delF,r_unitL,r_unitR,Frame.holes]

end PWS.LKStar.Syn

namespace PWS.LKStar.G12

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.Weak.Full PWS.LKStar.Syn
open PWS.LKStar.Weak

variable {V : Syn.Val} {θ : ℕ → FPT} {s n m N : ℕ} {F : Formula} {S : Schema}

/-! ## Roots of different holes -/

lemma cross_mix {P Q : FPT} (g : FGood (.mix P Q)) {a b : Addr} (ha : P.concl a ≠ none)
    (hb : Q.concl b ≠ none) (c : a <:+ b ∨ b <:+ a) : False := by
  have ha' := (concl_mixL (P := P) (Q := Q) ha) ▸ ha
  have hb' := (concl_mixR (P := P) (Q := Q) g.1 hb) ▸ hb
  have e : a = b := c.elim (g.2 a b ha' hb') fun c => (g.2 b a hb' ha' c).symm
  subst e
  exact (g.1.2.2 a).elim ha hb

lemma cross_and {P Q : FPT} {x : Addr} (g : FGood (.and x P Q)) {a b : Addr}
    (ha : P.concl a ≠ none) (hb : Q.concl b ≠ none) (c : a <:+ b ∨ b <:+ a) : False := by
  have hx : (FPT.and x P Q).concl x ≠ none := by
    obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp g.1.2.2.1
    obtain ⟨B,f⟩ := Option.ne_none_iff_exists'.mp g.1.2.2.2.1
    simp [FPT.concl,andOp,andSeq,andV,e,f]
  have left {a : Addr} (ha : P.concl a ≠ none) (n : a ≠ 0 :: x) :
      (FPT.and x P Q).concl a ≠ none := by rwa [concl_andL g.1 ha n]
  have right {a : Addr} (ha : Q.concl a ≠ none) (n : a ≠ 1 :: x) :
      (FPT.and x P Q).concl a ≠ none := by rwa [concl_andR g.1 ha n]
  have cx {a : Addr} (ha : (FPT.and x P Q).concl a ≠ none) (c : a <:+ x ∨ x <:+ a) : a = x :=
    c.elim (g.2 _ _ ha hx) fun c => (g.2 _ _ hx ha c).symm
  by_cases n : a = 0 :: x
  · by_cases n' : b = 1 :: x
    · subst n n'
      rcases c with c | c <;> simpa using c.eq_of_length rfl
    · have q : b ≠ x := by rintro rfl; exact hb g.1.2.2.2.2.2.1
      refine q (cx (right hb n') ?_)
      rcases c with c | c
      · exact .inr ((List.suffix_cons _ _).trans (n ▸ c))
      · rw [n] at c
        rcases List.suffix_cons_iff.mp c with c | c
        · exact .inr (c ▸ List.suffix_cons _ _)
        · exact .inl c
  · have q : a ≠ x := by rintro rfl; exact ha g.1.2.2.2.2.1
    by_cases n' : b = 1 :: x
    · refine q (cx (left ha n) ?_)
      rcases c with c | c
      · rw [n'] at c
        rcases List.suffix_cons_iff.mp c with c | c
        · exact .inr (c ▸ List.suffix_cons _ _)
        · exact .inl c
      · exact .inr ((List.suffix_cons _ _).trans (n' ▸ c))
    · have e : a = b := c.elim (g.2 a b (left ha n) (right hb n'))
        fun c => (g.2 b a (right hb n') (left ha n) c).symm
      subst e
      exact (g.1.2.2.2.2.2.2 a).elim ha hb

/-- A root of a hole is below a root of its branch. -/
lemma hole_root {T : Syn.Frame} (w : ((T.toOT V).rawFill θ).WF) {i : ℕ} (h : (i,[]) ∈ T.holes)
    {r : Addr} (hr : (θ i).concl r ≠ none) :
    ∃ R, ((T.toOT V).rawFill θ).concl R ≠ none ∧ R <:+ r := by
  obtain ⟨E,e⟩ := hole_part (V := V) (θ := θ) (T := T) h
  exact FPT.exists_root w (e ▸ occurs_plug_root E hr : ((T.toOT V).rawFill θ).Occurs r)

/-- **No root of a hole is strictly above a root of a hole.** -/
lemma holes_apart {T : Syn.Frame} (g : FGood ((T.toOT V).rawFill θ)) {i j : ℕ}
    (hi : (i,[]) ∈ T.holes) (hj : (j,[]) ∈ T.holes) {r z : Addr} (hr : (θ i).concl r ≠ none)
    (hz : (θ j).concl z ≠ none) (c : r <:+ z) : r = z := by
  induction T with
  | hole k l =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hi)
    obtain ⟨rfl,-⟩ := Prod.mk.inj (List.mem_singleton.mp hj)
    exact g.2 r z hr hz c
  | ax | star => cases hi
  | un _ _ _ ih => exact ih g.un hi hj
  | wk _ _ _ ih => exact ih g.wk hi hj
  | mark _ _ ih => exact ih g hi hj
  | mix t u i₁ i₂ =>
    rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
    · exact i₁ g.mix.1 hi hj
    · obtain ⟨R,hR,Rr⟩ := hole_root g.mix.1.1 hi hr
      obtain ⟨Q,hQ,Qz⟩ := hole_root g.mix.2.1 hj hz
      exact (cross_mix g hR hQ (List.suffix_or_suffix_of_suffix (Rr.trans c) Qz)).elim
    · obtain ⟨R,hR,Rr⟩ := hole_root g.mix.2.1 hi hr
      obtain ⟨Q,hQ,Qz⟩ := hole_root g.mix.1.1 hj hz
      exact (cross_mix g hQ hR (List.suffix_or_suffix_of_suffix Qz (Rr.trans c))).elim
    · exact i₂ g.mix.2 hi hj
  | and x t u i₁ i₂ =>
    rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
    · exact i₁ g.and.1 hi hj
    · obtain ⟨R,hR,Rr⟩ := hole_root g.and.1.1 hi hr
      obtain ⟨Q,hQ,Qz⟩ := hole_root g.and.2.1 hj hz
      exact (cross_and g hR hQ (List.suffix_or_suffix_of_suffix (Rr.trans c) Qz)).elim
    · obtain ⟨R,hR,Rr⟩ := hole_root g.and.2.1 hi hr
      obtain ⟨Q,hQ,Qz⟩ := hole_root g.and.1.1 hj hz
      exact (cross_and g hQ hR (List.suffix_or_suffix_of_suffix Qz (Rr.trans c))).elim
    · exact i₂ g.and.2 hi hj

/-! ## Special addresses -/

/-- A variable at a rule is the base of the address of a rule. -/
lemma acts_of_var {T : Syn.Frame} {i : ℕ} (h : i ∈ T.vars) :
    ∃ z, ActsAt V T z ∧ V.addr i <:+ z := by
  induction T with
  | hole | star => cases h
  | ax a b n =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,.inl rfl,List.suffix_append _ _⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨_,.inr rfl,List.suffix_append _ _⟩
  | un _ a t ih | wk a _ t ih | mark a t ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,.inl rfl,List.suffix_append _ _⟩
    · obtain ⟨z,a,b⟩ := ih h; exact ⟨z,.inr a,b⟩
  | and a t u i j =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,.inl rfl,List.suffix_append _ _⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨z,a,b⟩ := i h; exact ⟨z,.inr (.inl a),b⟩
      · obtain ⟨z,a,b⟩ := j h; exact ⟨z,.inr (.inr a),b⟩
  | mix t u i j =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨z,a,b⟩ := i h; exact ⟨z,.inl a,b⟩
    · obtain ⟨z,a,b⟩ := j h; exact ⟨z,.inr a,b⟩

/-- No root of a hole is strictly below the value of a variable that is seen in the left frame. -/
lemma seen_low (hS : S.Raw) (I : RawInstance S V θ) {v : ℕ} (h : S.Seen v) {i : ℕ}
    (hi : (i,[]) ∈ S.lhs.holes) {r : Addr} (hr : (θ i).concl r ≠ none) (c : r <:+ V.addr v) :
    r = V.addr v := by
  rcases h with h | ⟨j,mj,e,me,rfl⟩
  · obtain ⟨z,a,b⟩ := acts_of_var (V := V) h
    exact (acts_low hS.markFree.1 I.left hi hr a (c.trans b)).elim
  · obtain ⟨l,ml⟩ := mem_hole mj
    obtain rfl : l = [] := hS.place _ ml
    have z := (I.fits j mj).2.1 e me
    have d : V.addr e.1.var <:+ e.1.at V := List.suffix_append _ _
    have k := holes_apart I.left hi ml hr (by rw [z]; simp) (c.trans d)
    exact c.eq_of_length_le (k ▸ d.length_le)

/-- The addresses of the clauses have at most N digits above their variables. -/
def Short (S : Schema) (N : ℕ) : Prop :=
  ∀ h ∈ S.rhs.holes, ∀ c ∈ h.2, c.src.digits.length ≤ N

/-- **The addresses that a near schema moves are close to the roots of the hole.** -/
lemma special_near (hS : S.Raw) (nS : S.Near) (sh : Short S N) (I : RawInstance S V θ) {i : ℕ}
    {l : List Clause} (hl : (i,l) ∈ S.rhs.holes) (hi : (i,[]) ∈ S.lhs.holes) :
    Clear (θ i) (edge V l) N := by
  intro r v hr lv m
  obtain ⟨c,mc,hc⟩ := List.mem_flatMap.mp m
  have va : v ++ r <:+ c.src.at V := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h
    · rw [h]
    · rw [h]; exact List.tail_suffix _
  have short := sh _ hl c mc
  have seen : S.Seen c.src.var := nS.seen _ (List.mem_append_right _ hl) c mc _ (by
    cases c <;> exact .head _)
  have ra : r <:+ c.src.at V := (List.suffix_append v r).trans va
  have ba : V.addr c.src.var <:+ c.src.at V := List.suffix_append _ _
  have le := va.length_le
  have e : (c.src.at V).length = c.src.digits.length + (V.addr c.src.var).length :=
    List.length_append
  rw [List.length_append,e] at le
  have rb : r <:+ V.addr c.src.var := (List.suffix_or_suffix_of_suffix ra ba).resolve_right fun q => by
    have := q.length_le; omega
  have := congrArg List.length (seen_low hS I seen hi hr rb)
  omega

/-! ## One step -/

section Step

variable (hS : S.Raw) (sm : Small S n) (I : RawInstance S V θ)
  (cl : ∀ i l, (i,l) ∈ S.rhs.holes → (i,[]) ∈ S.lhs.holes → Clear (θ i) (edge V l) N)
  (big : reach n N + n + 2 ≤ s) (iso : Full.Iso ((S.lhs.toOT V).rawFill θ) ((S.rhs.toOT V).rawFill θ))
  (ia : Inh (SigmaY s) ((S.lhs.toOT V).rawFill θ)) (ib : Inh (SigmaY s) ((S.rhs.toOT V).rawFill θ))
  (ma : ((S.lhs.toOT V).rawFill θ).MarkFree) (mb : ((S.rhs.toOT V).rawFill θ).MarkFree)
include hS sm I cl big iso ia ib ma mb

/-- A clique of the left side is a clique of the right side. -/
lemma clear_there (c : Clq s ((S.lhs.toOT V).rawFill θ)) : Clq s ((S.rhs.toOT V).rawFill θ) := by
  rcases Raw.redex_case (by omega) ((toOT_rules V _).trans (sm.lhs.trans (by omega)))
    I.left I.right ma mb iso ia ib I.concl c with r | ⟨h,mh,r⟩
  · exact r
  obtain ⟨l,ml,el⟩ := toOT_holes V _ h mh
  obtain ⟨i,f⟩ := h
  obtain rfl : l = [] := hS.place _ ml
  simp only [ite_true] at el ml
  subst el
  change CarriesClique (θ i) (Yform s) at r
  obtain ⟨E,eE⟩ := hole_part (V := V) (θ := θ) ml
  have gi : FGood (θ i) := Context.good (eE ▸ I.left)
  have ui : i ∈ S.lhs.uses := List.mem_map.mpr ⟨_,ml,rfl⟩
  by_cases ri : i ∈ S.rhs.uses
  · obtain ⟨l,ml'⟩ := mem_hole ri
    obtain ⟨E',eE'⟩ := Raw.part (θ := θ) (toOT_mem (V := V) ml')
    rw [read_hole] at eE'
    obtain ⟨C,p,z,e,k⟩ := carriesClique_iff_root.mp r
    obtain ⟨r₀,v,rfl,hr,d⟩ := deep_of_plug (e ▸ gi) k
    by_cases lv : v.length ≤ reach n N
    · refine shallow (θ := θ) (h := (i,none)) (by omega) (m := reach n N) ?_ I.left I.right ma mb
        iso ia ib I.concl (toOT_mem (V := V) ml) ?_
      · have := (toOT_rules V S.lhs).trans sm.lhs; omega
      · change Deep (θ i) _ _
        rw [e]; exact d.mono lv
    · have pos : N + 1 ≤ reach n N := Nat.le_mul_of_pos_left _ (by omega)
      cases v with
      | nil => simp at lv
      | cons j v =>
        have T : Mild (subst V l) (edge V l) :=
          ⟨hS.injective V I.conds _ ml',fun y hy d => subst_cons V l d y hy⟩
        have far : Far (subst V l) (v ++ r₀) := T.far fun u => by
          rw [← List.append_assoc]
          refine cl i l ml' ml r₀ (u ++ v) (by rw [e]; exact hr) ?_
          simp only [List.length_cons,List.length_append] at *
          omega
        rw [eE']
        refine cc_plug E' ?_
        rw [e]
        obtain ⟨C',eC⟩ := readdress_plug (subst V l) C p
        rw [eC]
        refine cc_plug C' (cc_of_full ((far.rootClq p [] j).mpr ?_))
        exact k
  · exfalso
    have ctx : (S.holes i).ctx = false := by
      cases q : (S.holes i).ctx with
      | false => rfl
      | true => exact absurd (hS.keep i ui q) ri
    have w := fits_width (I.fits i ui).2 ctx
    have := width_of_clq (by omega) gi (ia.sub (by rw [eE]; exact rootSub_plug E (eE ▸ I.left.1))) r
    have := sm.explicit i ui
    omega

/-- A clique of the right side is a clique of the left side. -/
lemma clear_back (c : Clq s ((S.rhs.toOT V).rawFill θ)) : Clq s ((S.lhs.toOT V).rawFill θ) := by
  rcases Raw.redex_case (by omega) ((toOT_rules V _).trans (sm.rhs.trans (by omega)))
    I.right I.left mb ma iso.symm ib ia I.concl.symm c with r | ⟨h,mh,r⟩
  · exact r
  obtain ⟨l,ml,el⟩ := toOT_holes V _ h mh
  obtain ⟨i,f⟩ := h
  simp only at el ml
  subst el
  rw [read_hole] at r
  obtain ⟨l',ml'⟩ := mem_hole (hS.uses i (List.mem_map.mpr ⟨_,ml,rfl⟩))
  obtain rfl : l' = [] := hS.place _ ml'
  obtain ⟨E,eE⟩ := hole_part (V := V) (θ := θ) ml'
  have gi : FGood (θ i) := Context.good (eE ▸ I.left)
  obtain ⟨E',eE'⟩ := Raw.part (θ := θ) mh
  rw [read_hole] at eE'
  have gi' : FGood ((θ i).readdress (subst V l)) := Context.good (eE' ▸ I.right)
  obtain ⟨C',p',z,e,k⟩ := carriesClique_iff_root.mp r
  obtain ⟨C,p,e₁,rfl⟩ := readdress_plug_inv (subst V l) C' e
  obtain ⟨r₀,v,rfl,hr,d⟩ := deep_of_plug (e ▸ gi') k
  by_cases lv : v.length ≤ reach n N
  · refine shallow (θ := θ) (by omega) (m := reach n N) ?_ I.right I.left mb ma iso.symm ib ia
      I.concl.symm mh ?_
    · have := (toOT_rules V S.rhs).trans sm.rhs; omega
    · rw [read_hole,e]; exact d.mono lv
  · have T : Mild (subst V l) (edge V l) :=
      ⟨hS.injective V I.conds _ ml,fun y hy d => subst_cons V l d y hy⟩
    have o : ((θ i).readdress (subst V l)).Occurs (v ++ r₀) := by
      rw [e]; exact occurs_plug_root C' (by rw [k.1]; simp)
    obtain ⟨y,u,j,far,ez⟩ := climb T gi gi' (cl i l ml ml')
      (by rw [e]; exact hr) o (by
        rw [edge_length]
        refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (Nat.lt_of_not_le lv)
        have := sm.clauses _ ml
        simp only at this
        omega)
    rw [ez] at k
    rw [eE,e₁]
    exact cc_plug E (cc_plug C (cc_of_full ((far.rootClq p u j).mp k)))

end Step

/-! ## The verdict -/

lemma short_exists (S : Schema) : ∃ N, Short S N :=
  ⟨((S.rhs.holes.flatMap fun h => h.2).map fun c => c.src.digits.length).sum,fun h m c mc =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨c,List.mem_flatMap.mpr ⟨h,m,mc⟩,rfl⟩)⟩

lemma bounds_all (𝓜 : List Schema) : ∃ n, ∀ S ∈ 𝓜, Small S n ∧ Short S n := by
  induction 𝓜 with
  | nil => exact ⟨0,fun _ k => nomatch k⟩
  | cons S 𝓜 ih =>
    obtain ⟨a,ha⟩ := small_exists S
    obtain ⟨b,hb⟩ := short_exists S
    obtain ⟨c,hc⟩ := ih
    refine ⟨a + b + c,fun T k => ?_⟩
    rcases List.mem_cons.mp k with rfl | k
    · exact ⟨ha.mono (by omega),fun h m c mc => (hb h m c mc).trans (by omega)⟩
    · exact ⟨(hc T k).1.mono (by omega),fun h m c mc => ((hc T k).2 h m c mc).trans (by omega)⟩

/-- An application of a near schema keeps and reflects the clique. -/
theorem near_schema_step (hS : S.Raw) (snd : S.RawSound) (nS : S.Near) (sm : Small S n)
    (sh : Short S N) (big : reach n N + n + 2 ≤ s) {a b : FPT} (h : NVertex s a)
    (h' : NVertex s b) (st : RawApplies S a b) : Clq s a ↔ Clq s b := by
  obtain ⟨V,θ,C,I,rfl,rfl,-,-⟩ := st
  have iso := snd V θ I.conds I.fits I.left I.right I.concl
  have ma := (Context.markFree_plug.mp h.2).2
  have mb := (Context.markFree_plug.mp h'.2).2
  have ia := inh_of_plug C h.1
  have ib := inh_of_plug C h'.1
  have cl : ∀ i l, (i,l) ∈ S.rhs.holes → (i,[]) ∈ S.lhs.holes → Clear (θ i) (edge V l) N :=
    fun i l a b => special_near hS nS sh I a b
  exact ⟨Raw.context_case C h.1 h'.1 ma mb iso I.concl
      (clear_there hS sm I cl big iso ia ib ma mb),
    Raw.context_case C h'.1 h.1 mb ma iso.symm I.concl.symm
      (clear_back hS sm I cl big iso ia ib ma mb)⟩

/-- **No finite family of near schemas is complete.** The endpoints have no Mix, and no path joins
them even when Mix is allowed on it. -/
theorem near_apart {𝓜 : List Schema} (h : ∀ S ∈ 𝓜, S.Raw ∧ S.RawSound ∧ S.Near) :
    ∃ (Γ : ASeq) (a b : FPT), FProves a Γ ∧ FProves b Γ ∧ a.Ordinary ∧ b.Ordinary ∧
      fMixes a = 0 ∧ fMixes b = 0 ∧ Full.HubIso a b ∧
      ¬ MixFree.PathIn (fun t => FProves t Γ ∧ t.MarkFree) (SchemaMove 𝓜) a b := by
  obtain ⟨n,hn⟩ := bounds_all 𝓜
  set s := reach n n + n + 4 with hs
  refine ⟨SigmaY s,piY s,gc (piY s),piY_proves s,gc_piY_proves s,piY_ordinary s,
    gc_piY_ordinary s,piY_mixes s,gc_piY_mixes s,piY_hubIso s,fun ⟨hp,hq,e⟩ => ?_⟩
  refine not_clq_gc (s := s) (by omega) (?_ : Clq s (gc (piY s)))
  suffices H : ∀ a b : Subtype (NVertex s),
      Relation.EqvGen (fun u v : Subtype (NVertex s) => SchemaMove 𝓜 u.val v.val) a b →
      (Clq s a.val ↔ Clq s b.val) from (H _ _ e).mp (clq_piY (by omega))
  intro a b e
  induction e with
  | rel u v d =>
    rcases d with ⟨S,mS,st⟩ | g
    · obtain ⟨r,snd,near⟩ := h S mS
      exact near_schema_step r snd near (hn S mS).1 (hn S mS).2 (by omega) u.2 v.2 st
    · have st : BRepIso s u.val v.val ∨ BRepIso s v.val u.val :=
        g.brep.imp (fun b => (b.mono (by omega)).toIso) (fun b => (b.mono (by omega)).toIso)
      exact ⟨lemmaN2_iso (by omega) st u.2.1 v.2.1,lemmaN2_iso (by omega) st.symm v.2.1 u.2.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

end PWS.LKStar.G12

namespace PWS.LKStar.Syn

open PWS.LKStar.Weak.Full

/-- **B1 without units.** No finite list of sound near schemas presents, with or without Mix. -/
theorem near_incomplete (mf : Bool) {𝓜 : List Schema}
    (h : ∀ S ∈ 𝓜, S.Raw ∧ S.RawSound ∧ S.Near) : ¬ SchemaPresents mf 𝓜 := by
  intro P
  obtain ⟨Γ,a,b,ha,hb,oa,ob,ma,mb,e,n⟩ := G12.near_apart h
  exact n (((P Γ a b ha hb oa ob (fun _ => ma) fun _ => mb).mp e).map _root_.id
    (fun _ k => ⟨k.1,k.2.1⟩) fun k => k)

end PWS.LKStar.Syn
