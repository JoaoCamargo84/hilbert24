import ProofsWithoutSyntax.LKStarG11CutTwin
import ProofsWithoutSyntax.LKStarMcKinleyExample15Run

/-!
# The net that the colours of Example 15 allow

Give the links of the first input the colour of the witness of the cut formula they come from. In
a result without a second copy of q̄ ∧ q̄ the colours fix all trees up to the names of the links.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open Perm (Val Addr ASeq NetAt andVal)
open Compound.Cell

namespace Example15

/-- The kinds of p̄, of q̄ ∧ q̄ and of (p ∨ p) ∧ (q ∧ p). The colour 3 marks dead links. -/
def kindP : Kind (lit 0 false) := .lit {0,1,2}
def kindT : Kind (conj (lit 1 false) (lit 1 false)) := .conj (n:=1) (fun _ => .lit {1}) fun _ => .lit {2}
def kindD : Kind (conj (disj (lit 0 true) (lit 0 true)) (conj (lit 1 true) (lit 0 true))) :=
  .conj (n:=2) (fun j => .disj (.lit (if j = 0 then {1} else {3})) (.lit (if j = 0 then {3} else {2})))
    fun j => .conj (n:=1) (fun _ => .lit (if j = 0 then {1} else {2})) fun _ => .lit {0}

/-- The net with six links, for any names. -/
def shaped (a e c b f d : ℕ) : List (Val ℕ) :=
  [four b a d c,twin e f,pairD (rightP b) (leftP a) f d e c]

lemma shaped_six : (shaped 11 15 17 12 14 16).map Cell.hit = six := rfl

lemma single_of {α : Type} {t : Expansion α} (h : t.terms.card ≤ 1) : ∃ x, t = .one x := by
  obtain ⟨x,e⟩ := Multiset.card_eq_one.mp (one_le h)
  exact ⟨x,Hughes.terms_ext e⟩

variable {χ : ℕ → ℕ}

abbrev DTree := Tree ℕ (disj (lit 0 true) (lit 0 true)) × Tree ℕ (conj (lit 1 true) (lit 0 true))

/-- One link below each used leaf of a witness of D, and the colours of the first or the second
input witness. -/
def Reading (χ : ℕ → ℕ) (w : DTree) : Prop :=
  (∃ a, w.1 = leftP a ∧ χ a = 1 ∧ ∀ u ∈ Expansion.terms (w.2 : Expansion _), ∃ m z,
    u = ((Expansion.one m : Expansion ℕ),(Expansion.one z : Expansion ℕ)) ∧ χ m = 1 ∧ χ z = 0) ∨
  (∃ b, w.1 = rightP b ∧ χ b = 2 ∧ ∀ u ∈ Expansion.terms (w.2 : Expansion _), ∃ m z,
    u = ((Expansion.one m : Expansion ℕ),(Expansion.one z : Expansion ℕ)) ∧ χ m = 2 ∧ χ z = 0)

lemma lit_one {a : ℕ} {s : Bool} {t : Tree ℕ (lit a s)} (h : TightTree (lit a s) t) :
    ∃ i, t = (Expansion.one i : Expansion ℕ) := single_of h

lemma mem_leftP (a : ℕ) : (a,true) ∈ supp _ (leftP a) := by rw [supp_leftP]; simp
lemma mem_rightP (a : ℕ) : (a,true) ∈ supp _ (rightP a) := by rw [supp_rightP]; simp
lemma mem_bothP (a b : ℕ) : (a,true) ∈ supp _ (bothP a b) ∧ (b,true) ∈ supp _ (bothP a b) := by
  rw [supp_bothP]; simp

lemma reads {t : Tree ℕ (conj (disj (lit 0 true) (lit 0 true)) (conj (lit 1 true) (lit 0 true)))}
    (k : kindD.On χ t) (h : TightTree _ t) (dead : ∀ i, (i,true) ∈ supp _ t → χ i ≠ 3) :
    ∀ w ∈ Expansion.terms (t : Expansion DTree), Reading χ w := by
  intro w m
  obtain ⟨j,k₁,k₂⟩ := k w m
  obtain ⟨h₁,h₂⟩ := h.1 w m
  have d {i : ℕ} (n : (i,true) ∈ supp _ w.1) : χ i ≠ 3 := dead i (by
    rw [supp_conj]; exact Multiset.mem_bind.mpr ⟨w,m,Multiset.mem_add.mpr (.inl n)⟩)
  have inner (c : ℕ) (hc : (if j = 0 then ({1} : Set ℕ) else {2}) = {c}) :
      ∀ u ∈ Expansion.terms (w.2 : Expansion _), ∃ m z,
        u = ((Expansion.one m : Expansion ℕ),(Expansion.one z : Expansion ℕ)) ∧ χ m = c ∧ χ z = 0 := by
    intro u n
    obtain ⟨_,l₁,l₂⟩ := k₂ u n
    obtain ⟨m,e₁⟩ := lit_one (h₂.1 u n).1
    obtain ⟨z,e₂⟩ := lit_one (h₂.1 u n).2
    refine ⟨m,z,Prod.ext e₁ e₂,?_,?_⟩
    · have := l₁ m (by rw [e₁]; exact Multiset.mem_singleton_self _)
      rw [hc] at this; exact this
    · exact l₂ z (by rw [e₂]; exact Multiset.mem_singleton_self _)
  obtain ⟨w₁,w₂⟩ := w
  rcases w₁ with s|s|⟨s,s'⟩
  · obtain ⟨a,rfl⟩ := lit_one h₁
    have c := k₁ a (Multiset.mem_singleton_self _)
    have n := d (i:=a) (mem_leftP a)
    by_cases e : j = 0
    · subst e; exact .inl ⟨a,rfl,c,inner 1 rfl⟩
    · rw [ite_eq_right e] at c; exact (n c).elim
  · obtain ⟨a,rfl⟩ := lit_one h₁
    have c := k₁ a (Multiset.mem_singleton_self _)
    have n := d (i:=a) (mem_rightP a)
    by_cases e : j = 0
    · rw [ite_eq_left e] at c; exact (n c).elim
    · rw [ite_eq_right e] at c; exact .inr ⟨a,rfl,c,inner 2 (ite_eq_right e)⟩
  · exfalso
    obtain ⟨a,rfl⟩ := lit_one h₁.1
    obtain ⟨b,rfl⟩ := lit_one h₁.2
    have c := k₁.1 a (Multiset.mem_singleton_self _)
    have c' := k₁.2 b (Multiset.mem_singleton_self _)
    have n := d (i:=a) (mem_bothP a b).1
    have n' := d (i:=b) (mem_bothP a b).2
    by_cases e : j = 0
    · rw [ite_eq_left e] at c'; exact n' c'
    · rw [ite_eq_right e] at c; exact n c

/-- Parts with a common element cannot occur twice. -/
lemma once {α β : Type} {s : Multiset α} {F : α → Multiset β} {x : β} (n : (s.bind F).Nodup)
    (h : ∀ a ∈ s, x ∈ F a) : s.card ≤ 1 := by
  by_contra c
  obtain ⟨a,m⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem m
  rw [Multiset.card_cons] at c
  obtain ⟨b,k⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < r.card)
  rw [Multiset.cons_bind,Multiset.nodup_add] at n
  exact Multiset.disjoint_left.mp n.2.2 (h a m) (Multiset.mem_bind.mpr
    ⟨b,k,h b (Multiset.mem_cons_of_mem k)⟩)

lemma third {α β : Type} {s t : Multiset α} {F : α → Multiset β} {u v w : α} (n : (s.bind F).Nodup)
    (e : s = u ::ₘ v ::ₘ t) (m : w ∈ t) : Disjoint (F u) (F w) ∧ Disjoint (F v) (F w) := by
  subst e
  rw [Multiset.cons_bind,Multiset.cons_bind,Multiset.nodup_add] at n
  have le : F w ≤ t.bind F := Multiset.le_bind _ m
  exact ⟨n.2.2.mono_right (le.trans (Multiset.le_add_left _ _)),
    (Multiset.nodup_add.mp n.2.1).2.2.mono_right le⟩

lemma clash {α : Type} {s t : Multiset α} {x : α} (d : Disjoint s t) (a : x ∈ s) (b : x ∈ t) : False :=
  Multiset.disjoint_left.mp d a b

lemma supp_pair (m z : ℕ) : supp (lit 1 true) (Expansion.one m : Expansion ℕ) +
    supp (lit 0 true) (Expansion.one z : Expansion ℕ) = {(m,true)} + {(z,true)} := by
  exact congrArg₂ (· + ·) (supp_lit (a:=1) (s:=true) _) (supp_lit (a:=0) (s:=true) _)

set_option maxHeartbeats 2000000 in
/-- Tight trees with these colours form the net with six links. -/
theorem read_off {P T D : Slot} (so : Sound [P,T,D]) (hP : Sees χ ⟨_,kindP⟩ P)
    (hT : Sees χ ⟨_,kindT⟩ T) (hD : Sees χ ⟨_,kindD⟩ D) (tT : Tight T) (tD : Tight D) :
    ∃ a e c b f d, [a,e,c,b,f,d].Nodup ∧ [P,T,D] = (shaped a e c b f d).map Cell.hit := by
  obtain ⟨name,r⟩ := so.raw
  have nd := so.nd
  have lab {v : Val ℕ} (m : hit v ∈ [P,T,D]) : Named name v.1 v.2 :=
    (labelled_iff v.2).mp (r.labels v (live_hit_mem.mpr m))
  have par (u : Token ℕ) : u ∈ ends [P,T,D] → (u.1,!u.2) ∈ ends [P,T,D] := r.paired u
  simp only [ends_cons,show ends ([] : Rows) = 0 from rfl,add_zero] at nd par
  have mP {i s} (h : (i,s) ∈ P.draw.support) : s = false ∧ χ i ≠ 3 ∧ name i = 0 := by
    cases hP with
    | gap => simp [Cell.draw,Graph.empty,support] at h
    | @hit _ _ t k =>
      have h : (i,s) ∈ supp (lit 0 false) t := h
      rw [supp_lit] at h
      obtain ⟨j,m,e⟩ := Multiset.mem_map.mp h
      cases e
      refine ⟨rfl,fun c => ?_,lab (v:=⟨lit 0 false,t⟩) (by simp) _ m⟩
      have := k _ m
      rw [c] at this; simp at this
  have hT' : T = gap (conj (lit 1 false) (lit 1 false)) ∨ ∃ e f, T = hit (twin e f) ∧ χ e = 1 ∧ χ f = 2 ∧ name e = 1 ∧ name f = 1 := by
    cases hT with
    | gap => exact .inl rfl
    | @hit _ _ t k =>
      obtain ⟨w,e⟩ := single_of (t:=(t : Expansion (Tree ℕ (lit 1 false) × Tree ℕ (lit 1 false))))
        (tT.2 ⟨rfl,rfl⟩)
      have m : w ∈ Expansion.terms (t : Expansion (Tree ℕ (lit 1 false) × Tree ℕ (lit 1 false))) := by
        rw [e]; exact Multiset.mem_singleton_self _
      obtain ⟨e₁,h₁⟩ := lit_one (tT.1 w m).1
      obtain ⟨f₁,h₂⟩ := lit_one (tT.1 w m).2
      obtain ⟨_,l₁,l₂⟩ := k w m
      obtain ⟨n₁,n₂⟩ := lab (v:=⟨conj (lit 1 false) (lit 1 false),t⟩) (by simp) w m
      obtain ⟨w₁,w₂⟩ := w
      cases h₁; cases h₂; cases e
      exact .inr ⟨e₁,f₁,rfl,l₁ _ (Multiset.mem_singleton_self _),l₂ _ (Multiset.mem_singleton_self _),
        n₁ _ (Multiset.mem_singleton_self _),n₂ _ (Multiset.mem_singleton_self _)⟩
  have mT {i s} (h : (i,s) ∈ T.draw.support) : s = false ∧ χ i ≠ 3 ∧ name i = 1 := by
    rcases hT' with rfl|⟨e,f,rfl,h₁,h₂,n₁,n₂⟩
    · simp [Cell.draw,Graph.empty,support] at h
    · have h : (i,s) ∈ (twin e f).toks := h
      rw [toks_twin] at h
      simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨rfl,by omega,n₁⟩
      · exact ⟨rfl,by omega,n₂⟩
  have mD {i s} (h : (i,s) ∈ D.draw.support) : s = true := by
    cases hD with
    | gap => simp [Cell.draw,Graph.empty,support] at h
    | @hit _ _ t k =>
      have o := occ_of_named (lab (v:=⟨_,t⟩) (by simp)) h
      rcases o with (o|o)|o|o <;> exact o.2
  have back {i s} (h : (i,s) ∈ P.draw.support ∨ (i,s) ∈ T.draw.support) : (i,true) ∈ D.draw.support := by
    have e : s = false := h.elim (fun h => (mP h).1) fun h => (mT h).1
    subst e
    have k := par (i,false) (by simp only [Multiset.mem_add]; tauto)
    simp only [Multiset.mem_add] at k
    rcases k with k|k|k
    · cases (mP k).1
    · cases (mT k).1
    · exact k
  have fwd {i} (h : (i,true) ∈ D.draw.support) : (i,false) ∈ P.draw.support ∨ (i,false) ∈ T.draw.support := by
    have k := par (i,true) (by simp only [Multiset.mem_add]; tauto)
    simp only [Multiset.mem_add] at k
    rcases k with k|k|k
    · exact .inl k
    · exact .inr k
    · cases mD k
  cases hD with
  | gap =>
    exfalso
    apply so.ne
    refine List.eq_nil_iff_forall_not_mem.mpr fun v m => ?_
    obtain ⟨⟨i,s⟩,hu⟩ := supp_some v.2
    have k := live_hit_mem.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at k
    have : (i,true) ∈ (gap _ : Slot).draw.support := back (s:=s) (by
      rcases k with rfl|rfl
      · exact .inl hu
      · exact .inr hu)
    simp [Cell.draw,Graph.empty,support] at this
  | @hit _ _ t k =>
  have nt := lab (v:=⟨_,t⟩) (by simp)
  have R := reads k tD fun i m => (fwd m).elim (fun h => (mP h).2.1) fun h => (mT h).2.1
  have qs {w : DTree} (m : w ∈ Expansion.terms (t : Expansion DTree)) {u} (n : u ∈ Expansion.terms (w.2 : Expansion _)) {i j : ℕ}
      (e : u = ((Expansion.one i : Expansion ℕ),(Expansion.one j : Expansion ℕ))) :
      (i,false) ∈ T.draw.support ∧ name i = 1 ∧ name j = 0 := by
    have a := (nt w m).2 u n
    have b : (i,true) ∈ supp _ t := by
      rw [supp_conj]
      refine Multiset.mem_bind.mpr ⟨w,m,Multiset.mem_add.mpr (.inr ?_)⟩
      rw [supp_conj]
      refine Multiset.mem_bind.mpr ⟨u,n,?_⟩
      rw [e]
      exact (supp_pair i j).symm ▸ (by simp)
    subst e
    have n₁ : name i = 1 := a.1 _ (Multiset.mem_singleton_self _)
    refine ⟨(fwd b).resolve_left fun h => ?_,n₁,a.2 _ (Multiset.mem_singleton_self _)⟩
    have := (mP h).2.2
    omega
  obtain ⟨w,m⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty (t : Expansion DTree))
  obtain ⟨u,n⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty (w.2 : Expansion (Tree ℕ (lit 1 true) × Tree ℕ (lit 0 true))))
  have hit' : ∃ i, (i,false) ∈ T.draw.support := by
    rcases R w m with ⟨a,-,-,h⟩|⟨a,-,-,h⟩ <;> obtain ⟨i,j,e,-⟩ := h u n <;> exact ⟨i,(qs m n e).1⟩
  rcases hT' with rfl|⟨e,f,rfl,h₁,h₂,n₁,n₂⟩
  · obtain ⟨i,h⟩ := hit'
    simp [Cell.draw,Graph.empty,support] at h
  have T' {i} (h : (i,false) ∈ (hit (twin e f) : Slot).draw.support) : i = e ∨ i = f := by
    have h : (i,false) ∈ (twin e f).toks := h
    rw [toks_twin] at h
    simpa using h
  -- The tensors below one witness.
  have R' : ∀ w ∈ Expansion.terms (t : Expansion DTree),
      (∃ a c, w = (leftP a,(andVal (atom 1 true e) (atom 0 true c)).2) ∧ name a = 0 ∧ name c = 0) ∨
      (∃ b d, w = (rightP b,(andVal (atom 1 true f) (atom 0 true d)).2) ∧ name b = 0 ∧ name d = 0) := by
    intro w m
    have nw : (supp _ w.2).Nodup := by
      have a : (supp _ t).Nodup := (Multiset.nodup_add.mp (Multiset.nodup_add.mp nd).2.1).2.1
      rw [supp_conj] at a
      exact (Multiset.nodup_add.mp ((Multiset.nodup_bind.mp a).1 w m)).2.1
    rw [supp_conj] at nw
    have main (g c : ℕ) (hc : ∀ {i}, (i,false) ∈ (hit (twin e f) : Slot).draw.support → χ i = c → i = g)
        (h : ∀ u ∈ Expansion.terms (w.2 : Expansion _), ∃ m z,
          u = ((Expansion.one m : Expansion ℕ),(Expansion.one z : Expansion ℕ)) ∧ χ m = c ∧ χ z = 0) :
        ∃ z, w.2 = (andVal (atom 1 true g) (atom 0 true z)).2 ∧ name z = 0 := by
      have c₁ := once (x:=(g,true)) nw fun u n => by
        obtain ⟨i,j,e',k₁,-⟩ := h u n
        obtain rfl := hc (qs m n e').1 k₁
        subst e'
        exact (supp_pair i j).symm ▸ (by simp)
      obtain ⟨u,e₁⟩ := single_of c₁
      have n : u ∈ Expansion.terms (w.2 : Expansion (Tree ℕ (lit 1 true) × Tree ℕ (lit 0 true))) := by
        rw [e₁]; exact Multiset.mem_singleton_self _
      obtain ⟨i,j,e',k₁,-⟩ := h u n
      obtain ⟨a₁,-,a₃⟩ := qs m n e'
      obtain rfl := hc a₁ k₁
      exact ⟨j,by rw [e₁,e']; rfl,a₃⟩
    rcases R w m with ⟨a,e₁,-,h⟩|⟨a,e₁,-,h⟩
    · obtain ⟨z,e₂,nz⟩ := main e 1 (fun h c => (T' h).resolve_right fun q => by rw [q] at c; omega) h
      refine .inl ⟨a,z,Prod.ext e₁ e₂,?_,nz⟩
      have := (nt w m).1
      rw [e₁] at this
      exact this _ (Multiset.mem_singleton_self _)
    · obtain ⟨z,e₂,nz⟩ := main f 2 (fun h c => (T' h).resolve_left fun q => by rw [q] at c; omega) h
      refine .inr ⟨a,z,Prod.ext e₁ e₂,?_,nz⟩
      have := (nt w m).1
      rw [e₁] at this
      exact this _ (Multiset.mem_singleton_self _)
  have sl (a g c : ℕ) : supp _ (leftP a) + supp _ (andVal (atom 1 true g) (atom 0 true c)).2 =
      {(a,true)} + ({(g,true)} + {(c,true)}) := by
    refine congrArg₂ (· + ·) (supp_leftP a) ((toks_and _ _).trans ?_)
    rw [Smaller.toks_atom,Smaller.toks_atom]
  have sr (a g c : ℕ) : supp _ (rightP a) + supp _ (andVal (atom 1 true g) (atom 0 true c)).2 =
      {(a,true)} + ({(g,true)} + {(c,true)}) := by
    refine congrArg₂ (· + ·) (supp_rightP a) ((toks_and _ _).trans ?_)
    rw [Smaller.toks_atom,Smaller.toks_atom]
  have ne : e ≠ f := by rintro rfl; omega
  have nD : ((Expansion.terms (t : Expansion DTree)).bind fun w => supp _ w.1 + supp _ w.2).Nodup := by
    have a : (supp _ t).Nodup := (Multiset.nodup_add.mp (Multiset.nodup_add.mp nd).2.1).2.1
    rwa [supp_conj] at a
  have find {i} (h : (i,false) ∈ (hit (twin e f) : Slot).draw.support) :
      ∃ w ∈ Expansion.terms (t : Expansion DTree), (i,true) ∈ supp _ w.1 + supp _ w.2 := by
    have a : (i,true) ∈ supp _ t := back (.inr h)
    rw [supp_conj] at a
    exact Multiset.mem_bind.mp a
  obtain ⟨w₁,m₁,h₁'⟩ := find (i:=e) (by
    change _ ∈ (twin e f).toks; rw [toks_twin]; simp)
  obtain ⟨w₂,m₂,h₂'⟩ := find (i:=f) (by
    change _ ∈ (twin e f).toks; rw [toks_twin]; simp)
  obtain ⟨a,c,rfl,na,nc⟩ : ∃ a c, w₁ = (leftP a,(andVal (atom 1 true e) (atom 0 true c)).2) ∧
      name a = 0 ∧ name c = 0 := by
    refine (R' w₁ m₁).resolve_right ?_
    rintro ⟨b,d,rfl,nb,nd'⟩
    have q := (sr b f d) ▸ h₁'
    simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,and_true] at q
    rcases q with rfl|rfl|rfl <;> omega
  obtain ⟨b,d,rfl,nb,nd'⟩ : ∃ b d, w₂ = (rightP b,(andVal (atom 1 true f) (atom 0 true d)).2) ∧
      name b = 0 ∧ name d = 0 := by
    refine (R' w₂ m₂).resolve_left ?_
    rintro ⟨b,d,rfl,nb,nd'⟩
    have q := (sl b e d) ▸ h₂'
    simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,and_true] at q
    rcases q with rfl|rfl|rfl <;> omega
  obtain ⟨t₁,q₁⟩ := Multiset.exists_cons_of_mem m₂
  have m₁' : (leftP a,(andVal (atom 1 true e) (atom 0 true c)).2) ∈ t₁ := by
    rw [q₁] at m₁
    refine (Multiset.mem_cons.mp m₁).resolve_left fun h => ?_
    cases congrArg Prod.fst h
  obtain ⟨t₂,rfl⟩ := Multiset.exists_cons_of_mem m₁'
  have z₂ : t₂ = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun w m => ?_
    obtain ⟨d₁,d₂⟩ := third nD q₁ m
    rcases R' w (by rw [q₁]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem m)) with
      ⟨a',c',rfl,-⟩|⟨a',c',rfl,-⟩
    · refine clash (x:=(e,true)) d₂ ?_ ?_
      · exact (sl a e c).symm ▸ (by simp)
      · exact (sl a' e c').symm ▸ (by simp)
    · refine clash (x:=(f,true)) d₁ ?_ ?_
      · exact (sr b f d).symm ▸ (by simp)
      · exact (sr a' f c').symm ▸ (by simp)
  subst z₂
  have et : (⟨_,t⟩ : Val ℕ) = pairD (rightP b) (leftP a) f d e c :=
    congrArg (Sigma.mk _) (Hughes.terms_ext (s:=(t : Expansion DTree)) q₁)
  have six₁ : (Perm.Val.toks (pairD (rightP b) (leftP a) f d e c)).Nodup := by
    rw [← et]; exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp nd).2.1).2.1
  have six₂ : (hit ⟨_,t⟩ : Slot).draw.support = _ := (congrArg Perm.Val.toks et).trans (toks_pairD _ _ _ _ _ _)
  rw [toks_pairD,supp_rightP,supp_leftP] at six₁
  rw [supp_rightP,supp_leftP] at six₂
  have dist : [a,e,c,b,f,d].Nodup := by
    have : (Multiset.map Prod.fst ({(b,true)} + ({(f,true)} + {(d,true)}) +
        ({(a,true)} + ({(e,true)} + {(c,true)})))).Nodup := by
      refine Multiset.Nodup.map_on ?_ six₁
      rintro ⟨x,s⟩ hx ⟨y,s'⟩ hy (rfl : x = y)
      simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at hx hy
      have : s = s' := by
        have h₁ : s = true := by tauto
        have h₂ : s' = true := by tauto
        rw [h₁,h₂]
      rw [this]
    have p : ([b,f,d,a,e,c] : List ℕ).Nodup := this
    exact (List.perm_append_comm (l₁:=[b,f,d]) (l₂:=[a,e,c])).nodup_iff.mp p
  refine ⟨a,e,c,b,f,d,dist,?_⟩
  -- The links of p̄.
  have tokP (i : ℕ) (h : name i = 0) (h' : (i,true) ∈ (hit ⟨_,t⟩ : Slot).draw.support) :
      (i,false) ∈ P.draw.support := (fwd h').resolve_right fun k => by
    have := (mT k).2.2; omega
  have tP : P = hit (four b a d c) := by
    cases hP with
    | gap =>
      have := tokP a na (by rw [six₂]; simp)
      simp [Cell.draw,Graph.empty,support] at this
    | @hit _ _ s k =>
      refine congrArg hit (congrArg (Sigma.mk _) (Hughes.terms_ext (s:=(s : Expansion ℕ)) ?_))
      have ns : (Expansion.terms (s : Expansion ℕ)).Nodup := by
        have a : (supp (lit 0 false) s).Nodup := (Multiset.nodup_add.mp nd).1
        rw [supp_lit] at a
        exact Multiset.Nodup.of_map _ a
      have ms (i : ℕ) : i ∈ Expansion.terms (s : Expansion ℕ) ↔ (i,false) ∈ (hit ⟨lit 0 false,s⟩ : Slot).draw.support := by
        change _ ↔ _ ∈ supp (lit 0 false) s
        rw [supp_lit]; simp
      have nf : (({b} : Multiset ℕ) + ({a} + ({d} + {c}))).Nodup := by
        change ([b,a,d,c] : List ℕ).Nodup
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at dist ⊢
        tauto
      refine (Multiset.Nodup.ext ns nf).mpr fun i => ?_
      rw [ms]
      constructor
      · intro h
        have j := back (.inl h)
        have ni := (mP h).2.2
        rw [six₂] at j
        simp only [Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,and_true] at j ⊢
        rcases j with (rfl|rfl|rfl)|rfl|rfl|rfl <;> first | (exfalso; omega) | simp
      · intro h
        simp only [Multiset.mem_add,Multiset.mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl <;> refine tokP _ (by assumption) ?_ <;> rw [six₂] <;> simp
  rw [tP]
  exact congrArg (fun v => [hit (four b a d c),hit (twin e f),hit v]) et

end Example15

end PWS.LKStar.McKinley
