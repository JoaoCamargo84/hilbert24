import ProofsWithoutSyntax.LKStarG12Rotate

/-!
# d1 · No finite family of schemes gives equality of φ on G3p

The sequent `wide n` is a, ā, c ∧ (p₀ ∧ (p₁ ∧ … ∧ pₙ)), p̄₀, …, p̄ₙ. Its derivation `far n` has the
last rule on c ∧ …, a left premise `a ā` that does not use c, and a right premise that uses all pᵢ. So
the saturation keeps only the link `a ā`, and φ is that of the axiom `ax [0] [1]`.

A path from the axiom to `far n` has a step between the axiom and a derivation with this last rule. That
step is an application at the root. Its frame is smaller than n, so the end of the right premise lies in a
hole, and the hole uses too many pᵢ for a sequent without a context variable. Hence the hole can be
filled with an axiom on two further formulas. Then the right premise does not use its formula any more, the
saturation has a mix, and φ has two links in place of one.
-/

namespace PWS.LKStar.G12.G3p

open Converse (Pos)
open PWS.LKStar.Formula
open Syn (Val Clause ATm FTm)
open Scheme

variable {Γ Δ : List Formula} {S T E : Set Pos} {X Y Z p q : Pos} {d d' t u : Der} {A B : Formula}

/-! ## Positions of derivations -/

/-- An axiom of d is on the position p. -/
def Der.At (p : Pos) : Der → Prop
  | .ax a b => p = a ∨ p = b
  | .or _ t => t.At p
  | .and _ l r => l.At p ∨ r.At p

lemma at_root {m : ℕ} (h : Proves Γ S d) (k : d.At [m]) : [m] ∈ S := by
  induction h with
  | ax hp hq _ _ => rcases k with rfl|rfl <;> assumption
  | or hX e h ih =>
    rcases ih k with g|g|g
    · exact g.1
    · cases ‹Pos› with
      | nil => cases e
      | cons x X => have := congrArg List.length g; simp at this
    · cases ‹Pos› with
      | nil => cases e
      | cons x X => have := congrArg List.length (Set.mem_singleton_iff.mp g); simp at this
  | and hX e h h' ih ih' =>
    rcases k with k|k
    · rcases ih k with g|g
      · exact g.1
      · cases ‹Pos› with
        | nil => cases e
        | cons x X => have := congrArg List.length (Set.mem_singleton_iff.mp g); simp at this
    · rcases ih' k with g|g
      · exact g.1
      · cases ‹Pos› with
        | nil => cases e
        | cons x X => have := congrArg List.length (Set.mem_singleton_iff.mp g); simp at this

/-! ## More formulas -/

lemma look_mono (h : look Γ X = some A) (Δ : List Formula) : look (Γ ++ Δ) X = some A := by
  cases X with
  | nil => cases h
  | cons k p =>
    simp only [look] at h ⊢
    cases e : Γ[k]? with
    | none => simp [e] at h
    | some B =>
      have : (Γ ++ Δ)[k]? = some B := by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
      rw [this]; rw [e] at h; exact h

/-- The positions of the formulas of Δ in Γ ++ Δ. -/
def news (Γ Δ : List Formula) : Set Pos := {z | ∃ k, Γ.length ≤ k ∧ k < (Γ ++ Δ).length ∧ z = [k]}

lemma roots_append : roots (Γ ++ Δ) = roots Γ ∪ news Γ Δ := by
  ext z
  constructor
  · rintro ⟨k,h,rfl⟩
    by_cases l : k < Γ.length
    · exact .inl ⟨k,l,rfl⟩
    · exact .inr ⟨k,by omega,h,rfl⟩
  · rintro (⟨k,h,rfl⟩|⟨k,-,h,rfl⟩)
    · exact ⟨k,by simp; omega,rfl⟩
    · exact ⟨k,h,rfl⟩

lemma not_news (h : look Γ X = some A) : X ∉ news Γ Δ := by
  rintro ⟨k,l,-,rfl⟩
  simp [look,List.getElem?_eq_none l] at h

lemma news_sub {U : Set Pos} (h : X ∉ E) : (S ∪ E) \ {X} ∪ U = (S \ {X} ∪ U) ∪ E := by
  ext z
  have : z ∈ E → z ≠ X := fun k e => h (e ▸ k)
  simp only [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff]
  tauto

lemma Proves.wider (h : Proves Γ S d) (Δ : List Formula) : Proves (Γ ++ Δ) S d := by
  induction h with
  | ax hp hq ep eq => exact .ax hp hq (look_mono ep Δ) (look_mono eq Δ)
  | or hX e _ ih => exact .or hX (look_mono e Δ) ih
  | and hX e _ _ ih ih' => exact .and hX (look_mono e Δ) ih ih'

lemma Proves.more (h : Proves Γ S d) (Δ : List Formula) : Proves (Γ ++ Δ) (S ∪ news Γ Δ) d := by
  induction h with
  | ax hp hq ep eq => exact .ax (.inl hp) (.inl hq) (look_mono ep Δ) (look_mono eq Δ)
  | or hX e _ ih => exact .or (.inl hX) (look_mono e Δ) (by rw [news_sub (not_news e)]; exact ih)
  | and hX e _ _ ih ih' =>
    exact .and (.inl hX) (look_mono e Δ) (by rw [news_sub (not_news e)]; exact ih)
      (by rw [news_sub (not_news e)]; exact ih')

/-! ## Refilling one hole -/

variable {V : Val} {θ : ℕ → Der} {F : Scheme.Frame} {i : ℕ}

lemma fill_more (h : Proves Γ S (F.fill V θ)) (pl : ∀ h ∈ F.holes, h.2 = []) {w : Der}
    (hw : ∀ S, news Γ Δ ⊆ S → Proves (Γ ++ Δ) S w) :
    Proves (Γ ++ Δ) (S ∪ news Γ Δ) (F.fill V (Function.update θ i w)) := by
  induction F generalizing S with
  | hole j σ =>
    obtain rfl : σ = [] := pl _ (List.mem_singleton_self _)
    simp only [Frame.fill] at h ⊢
    by_cases e : j = i
    · subst e
      have : w.map (subst V []) = w := by
        clear hw h; induction w <;> simp_all [Der.map,subst]
      rw [Function.update_self,this]
      exact hw _ Set.subset_union_right
    · rw [Function.update_of_ne e]; exact h.more Δ
  | ax a b => exact h.more Δ
  | or a t ih =>
    cases h with
    | or hX e h =>
      exact .or (.inl hX) (look_mono e Δ) (by rw [news_sub (not_news e)]; exact ih h pl)
  | and a t u i₁ i₂ =>
    cases h with
    | and hX e h h' =>
      exact .and (.inl hX) (look_mono e Δ)
        (by rw [news_sub (not_news e)]; exact i₁ h fun k m => pl k (List.mem_append_left _ m))
        (by rw [news_sub (not_news e)]; exact i₂ h' fun k m => pl k (List.mem_append_right _ m))

lemma room_more {T T' : ℕ → Set Pos} (h : Proves Γ S (F.fill V θ)) (r : F.Room V T S)
    (k : ∀ i, T' i ⊆ T i ∪ news Γ Δ) : F.Room V T' (S ∪ news Γ Δ) := by
  induction F generalizing S with
  | hole j σ => exact (k j).trans (Set.union_subset_union_left _ r)
  | ax a b => trivial
  | or a t ih =>
    cases h with
    | or hX e h => simp only [Frame.Room]; rw [news_sub (not_news e)]; exact ih h r
  | and a t u i₁ i₂ =>
    cases h with
    | and hX e h h' =>
      simp only [Frame.Room]
      rw [news_sub (not_news e),news_sub (not_news e)]
      exact ⟨i₁ h r.1,i₂ h' r.2⟩

/-! ## The sequent -/

/-- p_j ∧ (p_{j+1} ∧ … ), with k conjunctions. The atom of p_j is j + 2. -/
def long (j : ℕ) : ℕ → Formula
  | 0 => lit (j+2) false
  | k+1 => conj (lit (j+2) false) (long (j+1) k)

/-- The sequent a, ā, c ∧ (p₀ ∧ …), p̄₀, …, p̄ₙ. -/
def wide (n : ℕ) : List Formula :=
  lit 0 false :: lit 0 true :: conj (lit 1 false) (long 0 n) ::
    (List.range (n+1)).map fun j => lit (j+2) true

/-- The derivation of p_j ∧ … on the position Z. -/
def run (Z : Pos) (j : ℕ) : ℕ → Der
  | 0 => .ax Z [j+3]
  | k+1 => .and Z (.ax (Z ++ [0]) [j+3]) (run (Z ++ [1]) (j+1) k)

/-- The axiom. -/
abbrev link : Der := .ax [0] [1]

/-- The derivation with the redundant ∧. -/
def far (n : ℕ) : Der := .and [2] link (run [2,1] 0 n)

lemma look_neg {n j : ℕ} (h : j ≤ n) : look (wide n) [j+3] = some (lit (j+2) true) := by
  simp only [look,wide,List.getElem?_cons_succ]
  rw [List.getElem?_map,List.getElem?_range (by omega)]; rfl

/-- The sequents above: roots with a literal, and one further position. -/
def Side (n : ℕ) (S : Set Pos) (Z : Pos) : Prop :=
  (∀ z ∈ S, z = Z ∨ z = [0] ∨ z = [1] ∨ ∃ j ≤ n, z = [j+3]) ∧ Z ∈ S

lemma look_pos {n : ℕ} {z Z : Pos} {a : ℕ} (hz : z = Z ∨ z = [0] ∨ z = [1] ∨ ∃ j ≤ n, z = [j+3])
    (e : look (wide n) z = some (lit a false)) : z = Z ∨ z = [0] := by
  rcases hz with h|h|rfl|⟨j,l,rfl⟩
  · exact .inl h
  · exact .inr h
  · simp [look,wide,at?] at e
  · rw [look_neg l] at e; simp at e

lemma look_negs {n : ℕ} {z Z : Pos} {a : ℕ} (hz : z = Z ∨ z = [0] ∨ z = [1] ∨ ∃ j ≤ n, z = [j+3])
    (hZ : ∀ a, look (wide n) Z ≠ some (lit a true)) (e : look (wide n) z = some (lit a true)) :
    (z = [1] ∧ a = 0) ∨ ∃ j ≤ n, z = [j+3] ∧ a = j+2 := by
  rcases hz with rfl|rfl|rfl|⟨j,l,rfl⟩
  · exact (hZ _ e).elim
  · simp [look,wide,at?] at e
  · simp [look,wide,at?] at e; exact .inl ⟨rfl,e.symm⟩
  · rw [look_neg l] at e; simp at e; exact .inr ⟨j,l,rfl,e.symm⟩

/-- Above a literal there are only two axioms. -/
lemma side_ax {n j : ℕ} (s : Side n S Z) (hZ : look (wide n) Z = some (lit (j+1) false))
    (h : Proves (wide n) S d) : d = link ∨ (∃ i, j = i+1 ∧ d = .ax Z [i+3]) := by
  have lit_only {z A B} (m : z ∈ S) : look (wide n) z ≠ some (conj A B) ∧
      look (wide n) z ≠ some (disj A B) := by
    rcases s.1 z m with rfl|rfl|rfl|⟨j,l,rfl⟩
    · rw [hZ]; simp
    · simp [look,wide,at?]
    · simp [look,wide,at?]
    · rw [look_neg l]; simp
  cases h with
  | or m e _ => exact ((lit_only m).2 e).elim
  | and m e _ _ => exact ((lit_only m).1 e).elim
  | @ax _ p q a hp hq ep eq =>
    rcases look_pos (s.1 p hp) ep with rfl|rfl
    · rw [hZ] at ep
      obtain rfl : j+1 = a := by simpa using ep
      rcases look_negs (s.1 q hq) (by rw [hZ]; simp) eq with ⟨-,e⟩|⟨i,-,rfl,e⟩
      · omega
      · exact .inr ⟨i,by omega,rfl⟩
    · obtain rfl : 0 = a := by simpa [look,wide,at?] using ep
      rcases look_negs (s.1 q hq) (by rw [hZ]; simp) eq with ⟨rfl,-⟩|⟨i,-,-,e⟩
      · exact .inl rfl
      · omega

lemma Side.left {n : ℕ} {i : ℕ} (s : Side n S Z) : Side n (S \ {Z} ∪ {Z ++ [i]}) (Z ++ [i]) := by
  refine ⟨?_,.inr rfl⟩
  rintro z (⟨m,k⟩|rfl)
  · exact .inr ((s.1 z m).resolve_left k)
  · exact .inl rfl

lemma look_append (h : look Γ X = some A) (Y : List ℕ) : look Γ (X ++ Y) = at? A Y := by
  have go : ∀ (p : List ℕ) (B : Formula), at? B p = some A → at? B (p ++ Y) = at? A Y := by
    intro p
    induction p with
    | nil => intro B e; simp only [at?,Option.some.injEq] at e; rw [e]; rfl
    | cons a p ih =>
      intro B e
      cases B with
      | lit => simp [at?] at e
      | conj C D | disj C D =>
        match a with
        | 0 => exact ih C e
        | 1 => exact ih D e
        | n+2 => simp [at?] at e
  cases X with
  | nil => cases h
  | cons k p =>
    simp only [look,List.cons_append] at h ⊢
    cases e : Γ[k]? with
    | none => simp [e] at h
    | some B => rw [e] at h; exact go p B h

/-- A saturation that uses Z comes from the whole run. -/
lemma run_unique {n k j : ℕ} (an : Anti S) (s : Side n S Z) (hZ : look (wide n) Z = some (long j k))
    (low : ∀ m, ¬ Z <+: [m]) (h : Proves (wide n) S d) (u : (saturate d).Has Z) : d = run Z j k := by
  induction k generalizing S Z j d with
  | zero =>
    rcases side_ax (j := j+1) s hZ h with rfl|⟨i,e,rfl⟩
    · rcases u with u|u <;> exact (low _ u).elim
    · obtain rfl : j = i := by omega
      rfl
  | succ k ih =>
    have lit_ {z} (m : z ∈ S) (n₀ : z ≠ Z) {A} (e : look (wide n) z = some A) : ∃ a b, A = lit a b := by
      rcases s.1 z m with e'|rfl|rfl|⟨j,l,rfl⟩
      · exact (n₀ e').elim
      · exact ⟨0,false,by simpa [look,wide,at?] using e.symm⟩
      · exact ⟨0,true,by simpa [look,wide,at?] using e.symm⟩
      · rw [look_neg l] at e; exact ⟨_,_,(Option.some.inj e).symm⟩
    cases h with
    | or m e _ =>
      by_cases n₀ : ‹Pos› = Z
      · subst n₀; rw [hZ] at e; simp [long] at e
      · obtain ⟨_,_,e'⟩ := lit_ m n₀ e; cases e'
    | @ax _ p q a hp hq ep eq =>
      exfalso
      have no {z} (m : z ∈ S) {b} (e : look (wide n) z = some (lit a b)) : ¬ Z <+: z := by
        intro k'
        rcases s.1 z m with rfl|rfl|rfl|⟨j,l,rfl⟩
        · rw [hZ] at e; simp [long] at e
        · exact low _ k'
        · exact low _ k'
        · exact low _ k'
      rcases u with u|u
      · exact no hp ep u
      · exact no hq eq u
    | @and _ X A B l r m e h h' =>
      by_cases n₀ : X = Z
      swap
      · obtain ⟨_,_,e'⟩ := lit_ m n₀ e; cases e'
      subst n₀
      have hl : look (wide n) (X ++ [0]) = some (lit (j+2) false) := by
        rw [look_append hZ]; rfl
      have hr : look (wide n) (X ++ [1]) = some (long (j+1) k) := by
        rw [look_append hZ]; simp only [long,at?]
      have low' (i m : ℕ) : ¬ X ++ [i] <+: [m] := fun k => low m ((List.prefix_append _ _).trans k)
      have L := side_ax (j := j+1) s.left hl h
      have key (i : ℕ) {d : Der} (h : Proves (wide n) (S \ {X} ∪ {X ++ [i]}) d)
          (u : (saturate d).Has X) : (saturate d).Has (X ++ [i]) := by
        obtain ⟨p,a,b⟩ := has_iff.mp u
        exact has_iff.mpr ⟨p,a,at_side an m h a b⟩
      simp only [saturate] at u
      split_ifs at u with u₀ u₁ u₁
      · rcases L with rfl|⟨i,e,rfl⟩
        · rcases u₀ with u|u <;> exact (low' _ _ u).elim
        · obtain rfl : j = i := by omega
          rw [ih (an.and m 1) s.left hr (low' 1) h' u₁]
          rfl
      · exact (u₁ (key 1 h' u)).elim
      · exact (u₀ (key 0 h u)).elim
      · exact (u.elim (fun u => u₀ (key 0 h u)) fun u => u₁ (key 1 h' u)).elim

/-! ## Derivations with one link -/

lemma sat_mix {l r : Der} (a : ¬ (saturate l).Has (X ++ [0])) (b : ¬ (saturate r).Has (X ++ [1])) :
    saturate (.and X l r) = .mix (saturate l) (saturate r) := by
  simp only [saturate]; rw [if_neg a,if_neg b]

lemma sat_right {l r : Der} (a : (saturate l).Has (X ++ [0])) (b : ¬ (saturate r).Has (X ++ [1])) :
    saturate (.and X l r) = saturate r := by
  simp only [saturate]; rw [if_pos a,if_neg b]

lemma sat_left {l r : Der} (a : ¬ (saturate l).Has (X ++ [0])) (b : (saturate r).Has (X ++ [1])) :
    saturate (.and X l r) = saturate l := by
  simp only [saturate]; rw [if_neg a,if_pos b]

lemma sat_both {l r : Der} (a : (saturate l).Has (X ++ [0])) (b : (saturate r).Has (X ++ [1])) :
    saturate (.and X l r) = .and X (saturate l) (saturate r) := by
  simp only [saturate]; rw [if_pos a,if_pos b]

lemma ax_on (Z p : Pos) : (saturate (.ax Z p)).Has Z := Or.inl List.prefix_rfl

/-- Two positions of the sequent use nothing in the conjunction. -/
lemma ax_off (a b i : ℕ) : ¬ (saturate (.ax [a] [b])).Has ([2] ++ [i]) := by
  rintro (k|k) <;> simpa using k.length_le


/-- φ has one link. -/
def One (d : Der) : Prop := Nonempty ((saturate d).Ax ≃ Unit)

lemma ax_nonempty : (s : Sat) → Nonempty s.Ax
  | .ax .. => ⟨()⟩
  | .or _ t => ax_nonempty t
  | .and _ l _ | .mix l _ => (ax_nonempty l).map Sum.inl

lemma not_one_mix {l r : Sat} (h : saturate d = .mix l r) : ¬ One d := by
  rintro ⟨e⟩
  rw [h] at e
  obtain ⟨x⟩ := ax_nonempty l
  obtain ⟨y⟩ := ax_nonempty r
  have : (Sum.inl x : l.Ax ⊕ r.Ax) = Sum.inr y := e.injective (Subsingleton.elim _ _)
  cases this

lemma one_of_same (h : SamePhi d d') : One d ↔ One d' := by
  obtain ⟨e,-⟩ := h
  exact ⟨fun ⟨k⟩ => ⟨e.symm.trans k⟩,fun ⟨k⟩ => ⟨e.trans k⟩⟩

lemma side_root (n : ℕ) : Side n (roots (wide n)) [2] := by
  constructor
  · rintro _ ⟨k,h,rfl⟩
    match k with
    | 0 => exact .inr (.inl rfl)
    | 1 => exact .inr (.inr (.inl rfl))
    | 2 => exact .inl rfl
    | j+3 =>
      refine .inr (.inr (.inr ⟨j,?_,rfl⟩))
      simp [wide] at h; omega
  · exact ⟨2,by simp [wide],rfl⟩

lemma look_two (n : ℕ) : look (wide n) [2] = some (conj (lit 1 false) (long 0 n)) := rfl

lemma classify {n : ℕ} (h : Derives (wide n) d) (o : One d) : d = link ∨ d = far n := by
  have s := side_root n
  have two {z A} (m : z ∈ roots (wide n)) (n₀ : z ≠ [2]) (e : look (wide n) z = some A) :
      ∃ a b, A = lit a b := by
    rcases s.1 z m with e'|rfl|rfl|⟨j,l,rfl⟩
    · exact (n₀ e').elim
    · exact ⟨0,false,by simpa [look,wide,at?] using e.symm⟩
    · exact ⟨0,true,by simpa [look,wide,at?] using e.symm⟩
    · rw [look_neg l] at e; exact ⟨_,_,(Option.some.inj e).symm⟩
  cases h with
  | @or _ X _ _ _ m e _ =>
    by_cases n₀ : X = [2]
    · subst n₀; rw [look_two] at e; simp at e
    · obtain ⟨_,_,e'⟩ := two m n₀ e; cases e'
  | @ax _ p q a hp hq ep eq =>
    rcases look_pos (s.1 p hp) ep with rfl|rfl
    · rw [look_two] at ep; simp at ep
    · obtain rfl : 0 = a := by simpa [look,wide,at?] using ep
      rcases look_negs (s.1 q hq) (by rw [look_two]; simp) eq with ⟨rfl,-⟩|⟨i,-,-,e⟩
      · exact .inl rfl
      · omega
  | @and _ X A B l r m e h h' =>
    by_cases n₀ : X = [2]
    swap
    · obtain ⟨_,_,e'⟩ := two m n₀ e; cases e'
    subst n₀
    have hl : look (wide n) ([2] ++ [0]) = some (lit (0+1) false) := rfl
    have hr : look (wide n) ([2] ++ [1]) = some (long 0 n) := by
      rw [look_append (look_two n)]; simp only [at?]
    rcases side_ax s.left hl h with rfl|⟨_,e,-⟩
    swap
    · omega
    by_cases u : (saturate r).Has ([2] ++ [1])
    · exact .inr (congrArg _ (run_unique ((anti_roots _).and m 1) s.left hr
        (fun m k => by simpa using k.length_le) h' u))
    · exact (not_one_mix (sat_mix (ax_off 0 1 0) u) o).elim

/-! ## Frames -/

/-- The number of rules of a frame. -/
def _root_.PWS.LKStar.G12.G3p.Scheme.Frame.size : Scheme.Frame → ℕ
  | .hole .. => 0
  | .ax .. => 1
  | .or _ t => t.size + 1
  | .and _ t u => t.size + u.size + 1

/-- The number of rules ∧. -/
def Der.ands : Der → ℕ
  | .ax .. => 0
  | .or _ t => t.ands
  | .and _ l r => l.ands + r.ands + 1

lemma ands_map (f : Pos → Pos) (d : Der) : (d.map f).ands = d.ands := by
  induction d <;> simp_all [Der.map,Der.ands]

lemma ands_run (Z : Pos) (j k : ℕ) : (run Z j k).ands = k := by
  induction k generalizing Z j with
  | zero => rfl
  | succ k ih => simp only [run,Der.ands,ih]; omega

lemma map_nil (d : Der) : d.map (subst V []) = d := by
  induction d <;> simp_all [Der.map,subst]

lemma ands_fill (h : ∀ h ∈ F.holes, (θ h.1).ands = 0) : (F.fill V θ).ands ≤ F.size := by
  induction F with
  | hole i σ => simp only [Frame.fill,ands_map]; exact (h _ (List.mem_singleton_self _)).le
  | ax => exact Nat.zero_le _
  | or a t ih => exact (ih h).trans (Nat.le_succ _)
  | and a t u i j =>
    exact Nat.succ_le_succ (Nat.add_le_add (i fun k m => h k (List.mem_append_left _ m))
      (j fun k m => h k (List.mem_append_right _ m)))

/-- A small frame of a derivation without ∧ does not see a hole with ∧. -/
lemma fill_update {w : Der} (h : (F.fill V θ).ands = 0) (k : (θ i).ands ≠ 0) :
    F.fill V (Function.update θ i w) = F.fill V θ := by
  induction F with
  | hole j σ =>
    simp only [Frame.fill,ands_map] at h ⊢
    rw [Function.update_of_ne]
    rintro rfl; exact k h
  | ax => rfl
  | or a t ih => exact congrArg _ (ih h)
  | and a t u => simp [Frame.fill,Der.ands] at h

/-- A frame smaller than the run has the end of the run in a hole. -/
lemma cut {j k : ℕ} (pl : ∀ h ∈ F.holes, h.2 = []) (e : F.fill V θ = run Z j k) (sz : F.size < k)
    (low : ∀ m, ¬ Z <+: [m]) : ∃ i, (i,[]) ∈ F.holes ∧ (∃ Z' j' m, k ≤ m + F.size ∧ j' + m = j + k ∧
      θ i = run Z' j' m) ∧ ∀ a b, saturate (F.fill V (Function.update θ i (.ax [a] [b]))) = .ax [a] [b] := by
  induction F generalizing Z j k with
  | hole i σ =>
    obtain rfl : σ = [] := pl _ (List.mem_singleton_self _)
    refine ⟨i,List.mem_singleton_self _,⟨Z,j,k,le_rfl,rfl,?_⟩,fun a b => ?_⟩
    · rw [← e]; exact (map_nil _).symm
    · simp only [Frame.fill,map_nil,Function.update_self]; rfl
  | ax a b => cases k <;> simp [Frame.size,Frame.fill,run] at sz e
  | or a t => cases k <;> simp [Frame.fill,run] at e
  | and a t u i₁ i₂ =>
    cases k with
    | zero => simp at sz
    | succ k =>
      simp only [Frame.fill,run,Der.and.injEq] at e
      obtain ⟨ea,et,eu⟩ := e
      simp only [Frame.size] at sz
      obtain ⟨i,hi,⟨Z',j',m,hm,hj,hθ⟩,h⟩ := i₂ (fun k m => pl k (List.mem_append_right _ m)) eu
        (by omega) fun m k => low m ((List.prefix_append _ _).trans k)
      refine ⟨i,List.mem_append_right _ hi,⟨Z',j',m,by simp only [Frame.size]; omega,by omega,hθ⟩,
        fun a' b' => ?_⟩
      have t' : t.fill V (Function.update θ i (.ax [a'] [b'])) = t.fill V θ :=
        fill_update (by rw [et]; rfl) (by rw [hθ,ands_run]; omega)
      simp only [Frame.fill,t',et,ea]
      refine (sat_right (ax_on _ _) ?_).trans (h a' b')
      rw [h]
      rintro (k|k) <;> exact low _ ((List.prefix_append _ _).trans k)

/-! ## A step -/

/-- Bounds on a scheme. -/
structure Schema.Small (S : Scheme.Schema) (s : ℕ) : Prop where
  lhs : S.lhs.size ≤ s
  rhs : S.rhs.size ≤ s
  explicit : ∀ h ∈ S.lhs.holes, (S.holes h.1).explicit.length ≤ s

lemma run_at {Z : Pos} {j k i : ℕ} (h : i ≤ k) : (run Z j k).At [j+i+3] := by
  induction k generalizing Z j i with
  | zero => obtain rfl : i = 0 := by omega
            exact .inr rfl
  | succ k ih =>
    cases i with
    | zero => exact .inl (.inr rfl)
    | succ i =>
      refine .inr ?_
      have := ih (Z := Z ++ [1]) (j := j+1) (i := i) (by omega)
      rwa [show j + 1 + i + 3 = j + (i+1) + 3 by omega] at this

/-- A hole with a long run has a context variable. -/
lemma roomy {H : Scheme.Hole} {s m j : ℕ} (hs : H.explicit.length ≤ s) (f : H.Fits Γ V T)
    (h : Proves Γ T d) (k : ∀ i ≤ m, d.At [j+i+3]) (hm : s ≤ m) : H.ctx = true := by
  by_contra c
  have c := f.2.2 (Bool.eq_false_iff.mpr c)
  have sub : (Finset.range (m+1)).image (fun i => ([j+i+3] : Pos)) ⊆
      (H.explicit.map fun e => pos V e.1).toFinset := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨e,he,q⟩ := c _ (at_root h (k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,q.symm⟩)
  have := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun a b e => by simpa using e),Finset.card_range] at this
  have := this.trans (List.toFinset_card_le _)
  rw [List.length_map] at this
  omega

/-- Formulas for two fresh positions, after M others. -/
def pad (M : ℕ) : List Formula := List.replicate M (lit 0 false) ++ [lit 0 false,lit 0 true]

lemma pad_news (Γ : List Formula) (M : ℕ) : {[Γ.length+M],[Γ.length+M+1]} ⊆ news Γ (pad M) := by
  rintro z (rfl|rfl)
  · exact ⟨_,by omega,by simp [pad],rfl⟩
  · exact ⟨_,by omega,by simp [pad]; omega,rfl⟩

lemma pad_look (Γ : List Formula) (M : ℕ) : look (Γ ++ pad M) [Γ.length+M] = some (lit 0 false) ∧
    look (Γ ++ pad M) [Γ.length+M+1] = some (lit 0 true) := by
  constructor
  · simp [look,pad,at?,List.getElem?_append_right]
  · simp only [look]
    rw [List.getElem?_append_right (by omega),pad,List.getElem?_append_right (by simp; omega)]
    simp [at?,Nat.add_assoc]

lemma fresh_exists (l : List Pos) (N : ℕ) : ∃ M, ∀ p ∈ l, p ≠ [N+M] ∧ p ≠ [N+M+1] := by
  refine ⟨(l.map fun p => p.headD 0).sum+1,fun p m => ?_⟩
  have : p.headD 0 ≤ (l.map fun p => p.headD 0).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨p,m,rfl⟩)
  constructor <;> (rintro rfl; simp at this; omega)

variable {R : Scheme.Schema}

/-- **The refilled application.** If a hole with a context variable is filled with w, then both sides
still have the same φ. -/
lemma refill (sd : R.Sound) (pl : ∀ h ∈ R.lhs.holes, h.2 = []) {T : ℕ → Set Pos}
    (cd : ∀ c ∈ R.conds, Holds V c)
    (ft : ∀ h ∈ R.lhs.holes, Proves Γ (T h.1) (θ h.1) ∧ (R.holes h.1).Fits Γ V (T h.1))
    (rm : R.lhs.Room V T (roots Γ)) (dl : Derives Γ (R.lhs.fill V θ))
    (cx : (R.holes i).ctx = true) {M : ℕ}
    (fr : ∀ a ∈ (R.holes i).absent, pos V a ≠ [Γ.length+M] ∧ pos V a ≠ [Γ.length+M+1]) {w : Der}
    (hw' : Derives (Γ ++ pad M) (R.lhs.fill V (Function.update θ i w)))
    (hT : Proves (Γ ++ pad M) (T i ∪ {[Γ.length+M],[Γ.length+M+1]}) w)
    (dr : Derives (Γ ++ pad M) (R.rhs.fill V (Function.update θ i w))) :
    SamePhi (R.lhs.fill V (Function.update θ i w)) (R.rhs.fill V (Function.update θ i w)) := by
  refine sd (Γ ++ pad M) _ _ ⟨V,Function.update θ i w,
    Function.update T i (T i ∪ {[Γ.length+M],[Γ.length+M+1]}),.gap,cd,fun h m => ?_,?_,rfl,rfl,hw',dr⟩
  · obtain ⟨p,f⟩ := ft h m
    by_cases e : h.1 = i
    · rw [e] at f ⊢
      rw [Function.update_self,Function.update_self]
      refine ⟨hT,fun e he => ⟨.inl (f.1 e he).1,look_mono (f.1 e he).2 _⟩,?_,fun c => ?_⟩
      · rintro a ha (k|k|k)
        · exact f.2.1 a ha k
        · exact (fr a ha).1 k
        · exact (fr a ha).2 k
      · rw [cx] at c; cases c
    · rw [Function.update_of_ne e,Function.update_of_ne e]
      exact ⟨p.wider _,fun e he => ⟨(f.1 e he).1,look_mono (f.1 e he).2 _⟩,f.2.1,f.2.2⟩
  · rw [Scheme.Ctx.seq,roots_append]
    refine room_more dl rm fun j => ?_
    by_cases e : j = i
    · subst e
      rw [Function.update_self]
      exact Set.union_subset_union_right _ (pad_news Γ M)
    · rw [Function.update_of_ne e]; exact Set.subset_union_left

/-- An application joins the axiom and `far n` in neither direction. -/
lemma no_jump {s n : ℕ} (hn : 2*s+1 ≤ n) (sd : R.Sound) (bs : R.Basic) (sm : Schema.Small R s)
    (st : R.Step (wide n) d d') (a : d = link ∨ d = far n) (b : d' = link ∨ d' = far n) :
    d = link ↔ d' = link := by
  have ne : far n ≠ link := by simp [far]
  obtain ⟨V,θ,T,C,cd,ft,rm,rfl,rfl,dl,dr⟩ := st
  rcases a with a|a <;> rcases b with b|b
  · exact ⟨fun _ => b,fun _ => a⟩
  · -- the axiom on the left: all rules of `far n` would be in the frame
    exfalso
    cases C <;> simp only [Scheme.Ctx.plug] at a b <;> try cases a
    have z : ∀ h ∈ R.lhs.holes, (θ h.1).ands = 0 := by
      intro h m
      cases e : R.lhs with
      | hole i σ =>
        rw [e] at a m
        obtain rfl := List.mem_singleton.mp m
        have := congrArg Der.ands a
        simpa [Frame.fill,ands_map,Der.ands] using this
      | ax => rw [e] at m; cases m
      | or | and => rw [e] at a; simp [Frame.fill] at a
    have := ands_fill (V := V) (F := R.rhs) (θ := θ) fun h m => by
      obtain ⟨k,mk,e⟩ := bs.2 h m
      rw [← e]; exact z k mk
    rw [b,far,Der.ands,ands_run] at this
    have := sm.rhs
    omega
  · -- the axiom on the right
    exfalso
    cases C <;> simp only [Scheme.Ctx.plug] at a b <;> try cases b
    simp only [Scheme.Ctx.plug,Scheme.Ctx.seq] at dl dr rm
    -- the right side after refilling a hole that has a rule ∧
    have right {i : ℕ} (k : (θ i).ands ≠ 0) (w : Der) :
        R.rhs.fill V (Function.update θ i w) = link := by
      rw [fill_update (by rw [b]; rfl) k,b]
    have dr' (M : ℕ) : Derives (wide n ++ pad M) link := by
      have := dr.more (pad M)
      rw [b,← roots_append] at this; exact this
    -- a refilled left side with a mix
    have finish {i j m : ℕ} (hi : (i,[]) ∈ R.lhs.holes) (hr : ∀ l ≤ m, (θ i).At [j+l+3])
        (hm : s ≤ m) (k : (θ i).ands ≠ 0) (w : ℕ → Der)
        (hw : ∀ M, Proves (wide n ++ pad M) (T i ∪ {[(wide n).length+M],[(wide n).length+M+1]}) (w M))
        (hw' : ∀ M, Derives (wide n ++ pad M) (R.lhs.fill V (Function.update θ i (w M))))
        (mx : ∀ M, ∃ l r, saturate (R.lhs.fill V (Function.update θ i (w M))) = .mix l r) : False := by
      obtain ⟨p,f⟩ := ft _ hi
      have cx := roomy (sm.explicit _ hi) f p hr hm
      obtain ⟨M,hM⟩ := fresh_exists ((R.holes i).absent.map (pos V)) (wide n).length
      have same := refill sd bs.1 cd ft rm dl cx
        (fun a ha => hM _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) (hw' M) (hw M) (by rw [right k]; exact dr' M)
      rw [right k] at same
      obtain ⟨l,r,e⟩ := mx M
      exact not_one_mix e ((one_of_same same).mpr ⟨Equiv.refl _⟩)
    cases e : R.lhs with
    | ax => rw [e] at a; simp [Frame.fill,far] at a
    | or => rw [e] at a; simp [Frame.fill,far] at a
    | hole i σ =>
      have hi : (i,σ) ∈ R.lhs.holes := by rw [e]; exact List.mem_singleton_self _
      obtain rfl : σ = [] := bs.1 _ hi
      have ei : θ i = far n := by rw [← a,e]; exact (map_nil _).symm
      have p := (ft _ hi).1
      have TS : T i ⊆ roots (wide n) := by have := rm; rw [e] at this; exact this
      simp only [ei] at p
      obtain ⟨h₂,h₀,h₁⟩ : [2] ∈ T i ∧ [0] ∈ T i ∧ [1] ∈ T i := by
        cases p with
        | and m e h h' =>
          refine ⟨m,?_,?_⟩
          · exact at_root (Proves.and m e h h') (.inl (.inl rfl))
          · exact at_root (Proves.and m e h h') (.inl (.inr rfl))
      have fw (M : ℕ) (S : Set Pos) (h₂ : [2] ∈ S) (h₀ : [0] ∈ S) (h₁ : [1] ∈ S)
          (h₃ : [(wide n).length+M] ∈ S) (h₄ : [(wide n).length+M+1] ∈ S) :
          Proves (wide n ++ pad M) S (.and [2] link
            (.ax [(wide n).length+M] [(wide n).length+M+1])) := by
        have len : (wide n).length = n+4 := by simp [wide]
        refine .and h₂ (look_mono (look_two n) _) ?_ ?_
        · exact .ax (a := 0) (.inl ⟨h₀,by simp⟩) (.inl ⟨h₁,by simp⟩) (look_mono rfl _) (look_mono rfl _)
        · refine .ax (a := 0) (.inl ⟨h₃,?_⟩) (.inl ⟨h₄,?_⟩) (pad_look _ _).1 (pad_look _ _).2
          · simp only [Set.mem_singleton_iff,List.cons.injEq,and_true]; omega
          · simp only [Set.mem_singleton_iff,List.cons.injEq,and_true]; omega
      have lf (w : Der) : R.lhs.fill V (Function.update θ i w) = w := by
        rw [e]; simp only [Frame.fill,map_nil,Function.update_self]
      refine finish (i := i) (j := 0) (m := n) hi ?_ (by omega) (by rw [ei]; simp [far,Der.ands])
        (fun M => .and [2] link (.ax [(wide n).length+M] [(wide n).length+M+1])) ?_ ?_ ?_
      · intro l hl; rw [ei]; exact .inr (run_at hl)
      · exact fun M => fw M _ (.inl h₂) (.inl h₀) (.inl h₁) (.inr (.inl rfl)) (.inr (.inr rfl))
      · intro M
        rw [lf,Derives,roots_append]
        exact fw M _ (.inl (TS h₂)) (.inl (TS h₀)) (.inl (TS h₁)) (.inr (pad_news _ _ (.inl rfl)))
          (.inr (pad_news _ _ (.inr rfl)))
      · intro M
        refine ⟨.ax [0] [1],.ax [(wide n).length+M] [(wide n).length+M+1],?_⟩
        rw [lf]
        exact sat_mix (ax_off _ _ _) (ax_off _ _ _)
    | and x t u =>
      have a' := a
      rw [e] at a'
      simp only [Frame.fill,far,Der.and.injEq] at a'
      obtain ⟨ex,et,eu⟩ := a'
      have szL := sm.lhs
      have pl := bs.1
      rw [e] at szL pl
      simp only [Frame.size] at szL
      obtain ⟨i,hi,⟨Z',j',m,hm,-,hθ⟩,h⟩ := cut (fun k m => pl k (List.mem_append_right _ m)) eu
        (by omega) fun m k => by simpa using k.length_le
      have k : (θ i).ands ≠ 0 := by rw [hθ,ands_run]; omega
      refine finish (i := i) (j := j') (m := m) (by rw [e]; exact List.mem_append_right _ hi) ?_
        (by omega) k (fun M => .ax [(wide n).length+M] [(wide n).length+M+1]) ?_ ?_ ?_
      · intro l hl; rw [hθ]; exact run_at hl
      · exact fun M => .ax (.inr (.inl rfl)) (.inr (.inr rfl)) (pad_look _ _).1 (pad_look _ _).2
      · intro M
        rw [Derives,roots_append]
        exact fill_more dl bs.1 fun S hS =>
          .ax (hS (pad_news _ _ (.inl rfl))) (hS (pad_news _ _ (.inr rfl)))
            (pad_look _ _).1 (pad_look _ _).2
      · intro M
        refine ⟨.ax [0] [1],.ax [(wide n).length+M] [(wide n).length+M+1],?_⟩
        rw [e]
        simp only [Frame.fill,fill_update (F := t) (by rw [et]; rfl) k,et,ex]
        refine (sat_mix (ax_off _ _ _) ?_).trans (congrArg _ (h _ _))
        rw [h]; exact ax_off _ _ _
  · exact ⟨fun h => (ne (a.symm.trans h)).elim,fun h => (ne (b.symm.trans h)).elim⟩

/-! ## The verdict -/

lemma run_proves {n : ℕ} (k : ℕ) {j : ℕ} (hj : j + k = n) (hZ : Z ∈ S)
    (e : look (wide n) Z = some (long j k)) (neg : ∀ i ≤ n, [i+3] ∈ S) (low : ∀ m, Z ≠ [m+3]) :
    Proves (wide n) S (run Z j k) := by
  induction k generalizing S Z j with
  | zero => exact .ax hZ (neg j (by omega)) e (look_neg (by omega))
  | succ k ih =>
    have keep (i l : ℕ) (hl : l ≤ n) : [l+3] ∈ S \ {Z} ∪ {Z ++ [i]} :=
      .inl ⟨neg l hl,fun q => low l q.symm⟩
    refine .and hZ e (.ax (.inr rfl) (keep 0 j (by omega)) ?_ (look_neg (by omega)))
      (ih (by omega) (.inr rfl) ?_ (keep 1) fun m q => ?_)
    · rw [look_append e]; rfl
    · rw [look_append e]; simp only [long,at?]
    · have := congrArg List.length q
      cases Z with
      | nil => cases e
      | cons => simp at this

lemma far_derives (n : ℕ) : Derives (wide n) (far n) := by
  have s := side_root n
  have r (i : ℕ) (h : i < n+4) : [i] ∈ roots (wide n) := ⟨i,by simp [wide]; omega,rfl⟩
  refine .and s.2 (look_two n) (.ax (a := 0) (.inl ⟨r 0 (by omega),by simp⟩)
    (.inl ⟨r 1 (by omega),by simp⟩) rfl rfl) ?_
  refine run_proves n (by omega) (.inr rfl) ?_ (fun i h => .inl ⟨r _ (by omega),by simp⟩) (by simp)
  exact (look_append (look_two n) [1]).trans (by simp only [at?])

lemma link_derives (n : ℕ) : Derives (wide n) link :=
  .ax (a := 0) ⟨0,by simp [wide],rfl⟩ ⟨1,by simp [wide],rfl⟩ rfl rfl

lemma run_has (Z : Pos) (j k : ℕ) : (saturate (run Z j k)).Has Z := by
  induction k generalizing Z j with
  | zero => exact .inl List.prefix_rfl
  | succ k ih =>
    rw [run,sat_both (ax_on _ _) (ih _ _)]
    exact .inl (.inl (List.prefix_append _ _))

lemma far_same (n : ℕ) : saturate (far n) = saturate link :=
  sat_left (ax_off 0 1 0) (run_has [2,1] 0 n)

lemma same_link (n : ℕ) : SamePhi link (far n) := by
  unfold SamePhi
  rw [far_same]
  exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ => Iff.rfl⟩

lemma small_exists (R : Scheme.Schema) : ∃ s, Schema.Small R s := by
  refine ⟨R.lhs.size + R.rhs.size + (R.lhs.holes.map fun h => (R.holes h.1).explicit.length).sum,
    by omega,by omega,fun h m => ?_⟩
  have : (R.holes h.1).explicit.length ≤
      (R.lhs.holes.map fun h => (R.holes h.1).explicit.length).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨h,m,rfl⟩)
  omega

lemma Schema.Small.mono {s t : ℕ} (h : Schema.Small R s) (k : s ≤ t) : Schema.Small R t :=
  ⟨h.lhs.trans k,h.rhs.trans k,fun i m => (h.explicit i m).trans k⟩

lemma small_all (𝓜 : List Scheme.Schema) : ∃ s, ∀ R ∈ 𝓜, Schema.Small R s := by
  induction 𝓜 with
  | nil => exact ⟨0,fun _ k => nomatch k⟩
  | cons R 𝓜 ih =>
    obtain ⟨a,ha⟩ := small_exists R
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b,fun Q k => ?_⟩
    rcases List.mem_cons.mp k with rfl|k
    · exact ha.mono (by omega)
    · exact (hb Q k).mono (by omega)

/-- **d1, the negative verdict.** No finite family of sound schemes gives equality of φ on G3p. -/
theorem d1 : Qd1None := by
  rintro ⟨𝓜,h𝓜,complete⟩
  obtain ⟨s,hs⟩ := small_all 𝓜
  have path := (complete (wide (2*s+1)) link (far (2*s+1))
    ⟨link_derives _,far_derives _⟩).mp (same_link _)
  obtain ⟨p,q,e⟩ := path
  suffices H : ∀ a b : Subtype (Derives (wide (2*s+1))),
      Relation.EqvGen (fun u v : Subtype (Derives (wide (2*s+1))) =>
        ∃ S ∈ 𝓜, S.Step (wide (2*s+1)) u.val v.val) a b →
      (One a.val ↔ One b.val) ∧ (One a.val → (a.val = link ↔ b.val = link)) by
    have := ((H _ _ e).2 ⟨Equiv.refl _⟩).mp rfl
    simp [far] at this
  intro a b e
  induction e with
  | rel u v d =>
    obtain ⟨S,mS,st⟩ := d
    have o := one_of_same ((h𝓜 S mS).2 _ _ _ st)
    exact ⟨o,fun k => no_jump le_rfl (h𝓜 S mS).2 (h𝓜 S mS).1 (hs S mS) st
      (classify u.2 k) (classify v.2 (o.mp k))⟩
  | refl => exact ⟨Iff.rfl,fun _ => Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun k => (ih.2 (ih.1.mpr k)).symm⟩
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,fun k => (i.2 k).trans (j.2 (i.1.mp k))⟩

end PWS.LKStar.G12.G3p
