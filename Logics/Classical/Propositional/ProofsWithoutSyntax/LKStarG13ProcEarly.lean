import ProofsWithoutSyntax.LKStarG13ProcInsert

/-!
# G13 I3: early collection and G7e at a literal, ⊤ or ⊥

Garbage is collected before every reduction. `early_agreement`: at every cut on a literal, on ⊤ or on ⊥
and for all Annals proofs X and Y, this gives exactly the results of G7e iff

* X or Y uses its cut formula, and
* an input that uses its cut formula has no part without it that is a proof on its own.

The proof compares both relations with the unit-free ones on the dressed proofs. The missing end of
a ⊤-axiom tells from which input it comes, but so does its first end (`Marked`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Proc

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals target Signing)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame Blank Keeps Erases Reduce falsehood_blank
  erase_total literal_blank atomic_agreement)
open PWS.LKStar.Units.Structural.G13.Dress
open PWS.LKStar.Hughes (Linking Facing Within Clear Meets EliminateEarly Early frame_facing
  ofAnnals ofAnnals_proof ofAnnals_iso ofAnnals_reaches ofAnnals_lifts g8a_iff g8a_right g8a_left
  g8a_neither start start_rest start_ok Loc Leaf State separated_compose separated_compose_swap
  eliminateEarly_literal)
open PWS.LKStar.Hughes.Linking (insert_congr rest_congr Iso)
open PWS.LKStar.G13.Proc hiding Ends

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {E E' : Set ℕ} {d d' : ℕ} {r : Rule} {x : ℕ} {s : Bool}
  {P : LKStar.Image.Annals (dressSeq {0} Γ)} {Q : LKStar.Image.Annals (dressSeq {1} Δ)}
  {W : LKStar.Image.Annals (dressSeq {0,1} Ω)}

/-! ## The dressed proofs -/

/-- Every proof can be dressed as a unit-free Annals proof. -/
theorem flat (X : Annals Γ) (m : d ∈ E) :
    ∃ P : LKStar.Image.Annals (dressSeq E Γ), Worn (ofAnnals P) X := by
  obtain ⟨L,l,_⟩ := dressed X m
  exact ⟨_,l.onto (ofAnnals_proof L l.live l.lifts).symm⟩

/-- A linking of a proof is an Annals proof. -/
lemma Worn.flat {N : Linking (dressSeq E Ω)} (h : Worn N Z) :
    ∃ W : LKStar.Image.Annals (dressSeq E Ω), N.Iso (ofAnnals W) ∧ Worn (ofAnnals W) Z :=
  let e := (ofAnnals_proof N h.live h.lifts).symm
  ⟨_,e,h.onto e⟩

lemma meets_iff {P : LKStar.Image.Annals (dressSeq E Γ)} (h : Worn (ofAnnals P) X) :
    Meets P (home i) ↔ ¬ Blank X i := by
  rw [← ofAnnals_reaches]
  obtain ⟨w⟩ := h
  constructor
  · rintro ⟨u,_,e⟩ b
    exact rest_all w b u e
  · intro b
    unfold Blank at b
    push Not at b
    obtain ⟨x,e⟩ := b
    exact ⟨(w.e.symm x).1,trivial,by rw [w.loc,w.e.apply_symm_apply,← e]; rfl⟩

/-- An atomic formula becomes a literal. -/
lemma atomic_dual (e : dress A = .lit x s) : dress A.dual = .lit x (!s) := by
  rw [dress_dual,e]; rfl

/-! ## G7e on the dressed proofs -/

/-- With an unused port G7e keeps a proof with an unused port. -/
lemma blank_reduce (f : Frame Γ Δ Ω i j A) (e : dress A = .lit x s) (b : Blank X i ∨ Blank Y j) :
    Reduce f X Y Z ↔ Erases i X Z ∨ Erases j Y Z := by
  cases A with
  | lit a t => exact literal_blank (f.atom X Y) b
  | top | bot => exact Iff.rfl
  | conj | disj => cases e

/-- Only a literal can be used on both sides. -/
lemma both_literal (f : Frame Γ Δ Ω i j A) (e : dress A = .lit x s) (a : ¬ Blank X i)
    (b : ¬ Blank Y j) : ∃ n t, A = .lit n t := by
  cases A with
  | lit n t => exact ⟨n,t,rfl⟩
  | top => exact (b (falsehood_blank f.second Y)).elim
  | bot => exact (a (falsehood_blank f.first X)).elim
  | conj | disj => cases e

/-- To keep a proof with an unused port, on the dressed proof. -/
lemma flat_rest {P : LKStar.Image.Annals (dressSeq E Γ)}
    (g : Within (dressSeq E Γ) (dressSeq {0,1} Ω) (home i)) (p : Worn (ofAnnals P) X)
    (b : Blank X i) : (∃ W : LKStar.Image.Annals (dressSeq {0,1} Ω), Worn (ofAnnals W) Z ∧
      ((ofAnnals P).rest (home i) g).Iso (ofAnnals W)) ↔ Keeps X Z := by
  rw [← rest_worn g p b]
  exact ⟨fun ⟨_,w,k⟩ => w.onto k.symm,fun w => let ⟨W,k,w⟩ := Worn.flat w; ⟨W,w,k⟩⟩

section Reduct

variable (p : Worn (ofAnnals P) X) (q : Worn (ofAnnals Q) Y)
include p q

/-- The two insertions are the two compositions. -/
lemma insert_both {n : ℕ} {t : Bool} (f : Frame Γ Δ Ω i j (.lit n t))
    (g : LKStar.Compound.Frame (dressSeq {0} Γ) (dressSeq {1} Δ) (dressSeq {0,1} Ω) (home i)
      (home j) (.lit (n+1) t)) :
    (∀ k, Worn ((ofAnnals P).insert (ofAnnals Q) (frame_facing g))
      (Atomic.compose (f.atom X Y) k)) ∧
    ∀ k, Worn ((ofAnnals Q).insert (ofAnnals P) (frame_facing g).swap)
      (Atomic.compose (f.atom X Y).swap k) := by
  let σ := Atomic.Port.of X f.first
  let τ := Atomic.Port.of Y (a:=n) (s:=!t) f.second
  have a : (make 0 σ.d (E:={0}) rfl).Iso (ofAnnals P) :=
    Worn.back ⟨make_wear σ.d rfl⟩ p (single_of _) (single_of _) (LKStar.Image.iso_refl _)
  have b : (make 1 τ.d (E:={1}) rfl).Iso (ofAnnals Q) :=
    Worn.back ⟨make_wear τ.d rfl⟩ q (single_of _) (single_of _) (LKStar.Image.iso_refl _)
  constructor
  · intro k
    exact (insert_worn (P:=σ) (Q:=τ) (F:={0,1}) rfl rfl (f.atom X Y) k (frame_facing g)).onto
      (insert_congr a b _)
  · intro k
    exact (insert_worn (P:=τ) (Q:=σ) (F:={0,1}) rfl rfl (f.atom X Y).swap k
      (frame_facing g).swap).onto (insert_congr b a _)

/-- **G7e at an atomic cut is G8a on the dressed proofs.** -/
theorem reduce_flat (f : Frame Γ Δ Ω i j A) (e : dress A = .lit x s)
    (g : LKStar.Compound.Frame (dressSeq {0} Γ) (dressSeq {1} Δ) (dressSeq {0,1} Ω) (home i)
      (home j) (.lit x s)) :
    Reduce f X Y Z ↔ ∃ W : LKStar.Image.Annals (dressSeq {0,1} Ω),
      Worn (ofAnnals W) Z ∧ LKStar.Compound.Reduce g P Q W := by
  have hP := meets_iff (i:=i) p
  have hQ := meets_iff (i:=j) q
  have l := flat_rest (Z:=Z) (frame_facing g).left p
  have m := flat_rest (Z:=Z) (frame_facing g).right q
  by_cases bX : Blank X i
  · have hP : ¬ Meets P (home i) := fun h => hP.mp h bX
    rw [blank_reduce f e (.inl bX)]
    by_cases bY : Blank Y j
    · have hQ : ¬ Meets Q (home j) := fun h => hQ.mp h bY
      simp only [g8a_neither hP hQ,and_or_left,exists_or]
      exact or_congr ((and_iff_right bX).trans (l bX).symm) ((and_iff_right bY).trans (m bY).symm)
    · simp only [g8a_left hP (hQ.mpr bY)]
      exact (or_iff_left fun h => bY h.1).trans ((and_iff_right bX).trans (l bX).symm)
  by_cases bY : Blank Y j
  · have hQ : ¬ Meets Q (home j) := fun h => hQ.mp h bY
    rw [blank_reduce f e (.inr bY)]
    simp only [g8a_right (hP.mpr bX) hQ]
    exact (or_iff_right fun h => bX h.1).trans ((and_iff_right bY).trans (m bY).symm)
  obtain ⟨n,t,rfl⟩ := both_literal f e bX bY
  obtain ⟨rfl,rfl⟩ : n + 1 = x ∧ t = s := by simpa [dress] using e
  obtain ⟨one,two⟩ := insert_both p q f g
  have k : Atomic.Allowed (Atomic.Port.of X f.first) (Atomic.Port.of Y (a:=n) (s:=!t) f.second) :=
    fun _ => by_contra fun n => bY (Compound.hit_blank.mp n)
  have k' : Atomic.Allowed (Atomic.Port.of Y (a:=n) (s:=!t) f.second) (Atomic.Port.of X f.first) :=
    fun _ => by_contra fun n => bX (Compound.hit_blank.mp n)
  simp only [g8a_iff (hP.mpr bX) (hQ.mpr bY),and_or_left,exists_or]
  refine (atomic_agreement f).trans (or_congr ⟨?_,?_⟩ ⟨?_,?_⟩)
  · rintro ⟨k,z⟩
    obtain ⟨W,o,w⟩ := Worn.flat ((one k).map z)
    exact ⟨W,w,o⟩
  · rintro ⟨W,w,o⟩
    exact ⟨k,(one k).iso w o⟩
  · rintro ⟨k,z⟩
    obtain ⟨W,o,w⟩ := Worn.flat ((two k).map z)
    exact ⟨W,w,o⟩
  · rintro ⟨W,w,o⟩
    exact ⟨k',(two k').iso w o⟩

/-- Every result of G8a on the dressed proofs is a dressed proof. -/
theorem reduce_undress (f : Frame Γ Δ Ω i j A) (e : dress A = .lit x s)
    (g : LKStar.Compound.Frame (dressSeq {0} Γ) (dressSeq {1} Δ) (dressSeq {0,1} Ω) (home i)
      (home j) (.lit x s))
    (h : LKStar.Compound.Reduce g P Q W) : ∃ Z, Worn (ofAnnals W) Z ∧ Reduce f X Y Z := by
  have hP := meets_iff (i:=i) p
  have hQ := meets_iff (i:=j) q
  -- a kept proof
  have one (b : Blank X i)
      (k : ((ofAnnals P).rest (home i) (frame_facing g).left).Iso (ofAnnals W)) :
      ∃ Z, Worn (ofAnnals W) Z ∧ Reduce f X Y Z := by
    obtain ⟨Z,z⟩ := erase_total f b
    exact ⟨Z,((rest_worn (frame_facing g).left p b).mpr z.2).onto k,
      (blank_reduce f e (.inl b)).mpr (.inl z)⟩
  have two (b : Blank Y j)
      (k : ((ofAnnals Q).rest (home j) (frame_facing g).right).Iso (ofAnnals W)) :
      ∃ Z, Worn (ofAnnals W) Z ∧ Reduce f X Y Z := by
    obtain ⟨Z,z⟩ := erase_total f.swap b
    exact ⟨Z,((rest_worn (frame_facing g).right q b).mpr z.2).onto k,
      (blank_reduce f e (.inr b)).mpr (.inr z)⟩
  by_cases bX : Blank X i
  · have hP : ¬ Meets P (home i) := fun h => hP.mp h bX
    by_cases bY : Blank Y j
    · have hQ : ¬ Meets Q (home j) := fun h => hQ.mp h bY
      exact ((g8a_neither hP hQ).mp h).elim (one bX) (two bY)
    · exact one bX ((g8a_left hP (hQ.mpr bY)).mp h)
  by_cases bY : Blank Y j
  · have hQ : ¬ Meets Q (home j) := fun h => hQ.mp h bY
    exact two bY ((g8a_right (hP.mpr bX) hQ).mp h)
  obtain ⟨n,t,rfl⟩ := both_literal f e bX bY
  obtain ⟨rfl,rfl⟩ : n + 1 = x ∧ t = s := by simpa [dress] using e
  obtain ⟨one,two⟩ := insert_both p q f g
  have k : Atomic.Allowed (Atomic.Port.of X f.first) (Atomic.Port.of Y (a:=n) (s:=!t) f.second) :=
    fun _ => by_contra fun n => bY (Compound.hit_blank.mp n)
  have k' : Atomic.Allowed (Atomic.Port.of Y (a:=n) (s:=!t) f.second) (Atomic.Port.of X f.first) :=
    fun _ => by_contra fun n => bX (Compound.hit_blank.mp n)
  rcases (g8a_iff (hP.mpr bX) (hQ.mpr bY)).mp h with o|o
  · exact ⟨_,(one k).onto o,(atomic_agreement f).mpr (.inl ⟨k,LKStar.Image.iso_refl _⟩)⟩
  · exact ⟨_,(two k').onto o,(atomic_agreement f).mpr (.inr ⟨k',LKStar.Image.iso_refl _⟩)⟩

end Reduct

/-! ## Hughes's early procedure on the dressed proofs -/

/-- Early runs with ⊤ and ⊥ as literals are those of G8h. -/
lemma ends_early {Θ : LKStar.Perm.ASeq} {S : State} {W : LKStar.Image.Annals Θ} :
    LKStar.G13.Proc.Ends true .copy false S (ofAnnals W) ↔ Early S W := by
  have go {s t : State} : Go true .copy false s t ↔ Hughes.Eager s t := by
    unfold Go
    rw [ite_eq_left rfl]
    exact hughes_eager
  constructor
  · rintro ⟨t,g,⟨a,b,_⟩,i⟩
    exact ⟨t,Relation.ReflTransGen.mono (fun _ _ => go.mp) _ _ g,⟨a,b⟩,i⟩
  · rintro ⟨t,g,⟨a,b⟩,i⟩
    exact ⟨t,Relation.ReflTransGen.mono (fun _ _ => go.mpr) _ _ g,⟨a,b,nofun⟩,i⟩

lemma any_rule {f : Frame Γ Δ Ω i j A} {thin : Bool} : Eliminate true r thin f X Y Z ↔
    Eliminate true .copy thin f X Y Z := by
  cases r with
  | copy => exact Iff.rfl
  | drop => exact rules_agree.symm

section Early

variable {B : LKStar.Formula} (p : Worn (ofAnnals P) X) (q : Worn (ofAnnals Q) Y)
include p q

theorem eliminate_flat (f : Frame Γ Δ Ω i j A) (e : dress A = B)
    (g : LKStar.Compound.Frame (dressSeq {0} Γ) (dressSeq {1} Δ) (dressSeq {0,1} Ω) (home i)
      (home j) B) :
    Eliminate true r false f X Y Z ↔ ∃ W : LKStar.Image.Annals (dressSeq {0,1} Ω),
      Worn (ofAnnals W) Z ∧ EliminateEarly g P Q W := by
  subst e
  rw [any_rule]
  constructor
  · intro h
    obtain ⟨_,_,_,c,k,_⟩ := id h
    obtain ⟨N,n,e⟩ := (eliminate_iff k p q).mp h
    obtain ⟨W,o,w⟩ := Worn.flat n
    exact ⟨W,w,c,k,ends_early.mp (e.iso o)⟩
  · rintro ⟨W,w,c,k,h⟩
    exact (eliminate_iff k p q).mpr ⟨_,w,ends_early.mpr h⟩

/-- Every early result on the dressed proofs is a dressed proof. -/
theorem eliminate_undress (f : Frame Γ Δ Ω i j A) (e : dress A = B)
    (g : LKStar.Compound.Frame (dressSeq {0} Γ) (dressSeq {1} Δ) (dressSeq {0,1} Ω) (home i)
      (home j) B) (h : EliminateEarly g P Q W) :
    ∃ Z, Worn (ofAnnals W) Z ∧ Eliminate true r false f X Y Z := by
  subst e
  obtain ⟨c,k,h⟩ := id h
  obtain ⟨t,a,b,i⟩ := ends_early.mpr h
  obtain ⟨o,u⟩ := run_good (goes_run a) (start_good (f:=f) k p q)
  obtain ⟨N,Z,n,i'⟩ := stop_worn o (u.trans (start_rest k)) b
  have w := n.onto (i'.symm.trans i)
  exact ⟨Z,w,any_rule.mpr ((eliminate_iff k p q).mpr ⟨_,w,ends_early.mpr h⟩)⟩

end Early

/-! ## The place of the missing ends -/

section Marks

variable {F : Addr → Loc} {N N' : Linking (dressSeq E Ω)} {κ : Type} [Fintype κ]
  {L : Linking (dressSeq E Γ)} {M : Linking (dressSeq E' Δ)}

lemma marked_iso (h : Marked F N) (e : N.Iso N') : Marked F N' := by
  obtain ⟨e,_,l⟩ := e
  rintro ⟨k,b⟩ n
  obtain ⟨k,rfl⟩ := e.surjective k
  have a : N'.loc (e k,b) = N.loc (k,b) := l (k,b)
  have a' : N'.loc (e k,false) = N.loc (k,false) := l (k,false)
  change N'.loc (e k,b) = F (N'.loc (e k,false)).1
  rw [a,a']
  exact h (k,b) fun ⟨z,o⟩ => n ⟨z,(congrArg Prod.fst a).trans o⟩

lemma marked_keep (h : Marked F N) (K : Set N.ι) : Marked F (N.keep K) :=
  fun u n => h (u.1.val,u.2) n

lemma marked_copies (h : Marked F N) : Marked F (Hughes.Linking.copies κ N) :=
  fun u n => h (u.1.2,u.2) n

lemma marked_mix (h : Marked F N) (k : Marked F N') : Marked F (N.mix N') := by
  rintro ⟨m|m,b⟩ n
  · exact h (m,b) n
  · exact k (m,b) n

lemma first_end {k : L.ι} {i : Addr} (n : (L.loc (k,false)).1 ≠ home i)
    (hF : ∀ z, z ≠ i → Γ z ≠ none → F (home z) = (spare d,[])) :
    F (L.loc (k,false)).1 = (spare d,[]) := by
  obtain ⟨z,o⟩ := kept_false L k
  have l := (L.leaf (k,false)).live
  rw [o] at l n ⊢
  refine hF z (fun q => n (q ▸ rfl)) fun q => l ?_
  rw [dress_home,q]; rfl

lemma marked_rest (one : Single L d) (g : Within (dressSeq E Γ) (dressSeq E' Ω) (home i))
    (hF : ∀ z, z ≠ i → Γ z ≠ none → F (home z) = (spare d,[])) :
    Marked F (L.rest (home i) g) := by
  rintro ⟨k,b⟩ n
  exact (one (k.val,b) n).trans (first_end (k.property false) hF).symm

lemma missing_name (b : Bare L) {k : L.ι} {t : Bool} (n : ¬ Kept L (k,t)) :
    t = true ∧ L.name k = 0 := by
  cases t with
  | false => exact (n (kept_false L k)).elim
  | true => exact ⟨rfl,by_contra fun h => n ((kept_true b k).mpr h)⟩

/-- No token of the variable 0 lies over the second literal. -/
lemma not_low (b : Bare L) {k : L.ι} {z : Addr} (o : (L.loc (k,true)).1 = home z)
    (n : L.name k = 0) : False := by
  refine b (k,true) z o ?_
  have := L.leaf (k,true)
  simpa [litLabel,n] using this

lemma marked_insert {E₀ : Set ℕ} (bL : Bare L) (bM : Bare M) (oL : Single L d) (oM : Single M d')
    (g : Facing (dressSeq E Γ) (dressSeq E' Δ) (dressSeq E₀ Ω) (home i) (home j) x s)
    (hF : ∀ z, z ≠ i → Γ z ≠ none → F (home z) = (spare d,[]))
    (hG : ∀ z, z ≠ j → Δ z ≠ none → F (home z) = (spare d',[])) : Marked F (L.insert M g) := by
  let S := L.hits (home i) s
  have key (m : L.ι) (o : (L.loc (m,false)).1 = home i) : (L.loc (m,s)).1 = home i := by
    rw [← (L.over_literal g.first o).2]
    exact o
  rintro ⟨k|⟨k,v⟩,t⟩ n
  · have n : ¬ Kept L (k.val,t) := n
    refine (oL _ n).trans (first_end (L:=L) (k:=k.val) (fun o => k.property ?_) hF).symm
    exact key _ o
  · have locs (b : Bool) : (L.insert M g).loc (.inr (k,v),b) =
        if (M.loc (v,b)).1 = home j then L.loc (k.val,b) else M.loc (v,b) := by
      by_cases o : (M.loc (v,b)).1 = home j
      · rw [ite_eq_left o]
        exact congrArg (Sum.elim L.loc fun q : S × Token M.ι => M.loc q.2)
          (Hughes.Linking.origin_moved (X:=L) (Y:=M) (S:=S) k (v:=(v,b)) o)
      · rw [ite_eq_right o]
        exact congrArg (Sum.elim L.loc fun q : S × Token M.ι => M.loc q.2)
          (Hughes.Linking.origin_kept (X:=L) (Y:=M) (S:=S) k (v:=(v,b)) o)
    have hk := L.over_literal g.first (show (L.loc (k.val,s)).1 = home i from k.property)
    have n : ¬ ∃ z, ((L.insert M g).loc (.inr (k,v),t)).1 = home z := n
    change (L.insert M g).loc (.inr (k,v),t) = F ((L.insert M g).loc (.inr (k,v),false)).1
    rw [locs] at n ⊢
    by_cases o : (M.loc (v,t)).1 = home j
    · -- the link of L is a ⊤-axiom, so M has a token over ⊥
      rw [ite_eq_left o] at n
      obtain ⟨rfl,z⟩ := missing_name bL (k:=k.val) n
      have m := M.over_literal g.second o
      exact (not_low bM o (m.1.trans (hk.1.symm.trans z))).elim
    · rw [ite_eq_right o] at n ⊢
      obtain ⟨rfl,z⟩ := missing_name bM (k:=v) n
      rw [locs]
      have o' : (M.loc (v,false)).1 ≠ home j := by
        intro o'
        have m := M.over_literal g.second o'
        have t : s = true := by cases s <;> simp_all
        subst t
        exact not_low bL k.property (hk.1.trans (m.1.symm.trans z))
      rw [ite_eq_right o']
      exact (oM _ n).trans (first_end o' hG).symm

end Marks

/-! ## The criterion on the dressed proofs -/

/-- The place of a missing end, read off from the first end. -/
def side (Γ : ASeq) (i : Addr) (w : Addr) : Loc :=
  (spare (if ∃ z, w = home z ∧ z ≠ i ∧ Γ z ≠ none then 0 else 1),[])

lemma side_first {z : Addr} (n : z ≠ i) (l : Γ z ≠ none) : side Γ i (home z) = (spare 0,[]) := by
  rw [side,ite_eq_left ⟨z,rfl,n,l⟩]

lemma side_second (f : Frame Γ Δ Ω i j A) {z : Addr} (n : z ≠ j) (l : Δ z ≠ none) :
    side Γ i (home z) = (spare 1,[]) := by
  rw [side,ite_eq_right]
  rintro ⟨w,e,n',l'⟩
  obtain rfl := home_inj.mp e
  exact f.apart n' l' n l

section Criterion

variable (p : Worn (ofAnnals P) X) (q : Worn (ofAnnals Q) Y) (f : Frame Γ Δ Ω i j A)
  (g : LKStar.Compound.Frame (dressSeq {0} Γ) (dressSeq {1} Δ) (dressSeq {0,1} Ω) (home i)
    (home j) (.lit x s))
include p q f

lemma reduce_marked (h : LKStar.Compound.Reduce g P Q W) : Marked (side Γ i) (ofAnnals W) := by
  rcases (LKStar.Compound.atomic_agreement g).mp h with ⟨k,z⟩|⟨k,z⟩
  · exact marked_iso (marked_insert p.bare q.bare (single_of _) (single_of _) (frame_facing g)
      (fun _ => side_first) fun _ => side_second f)
      ((separated_compose g P Q k).trans (ofAnnals_iso.mpr z))
  · exact marked_iso (marked_insert q.bare p.bare (single_of _) (single_of _) (frame_facing g).swap
      (fun _ => side_second f) fun _ => side_first)
      ((separated_compose_swap g P Q k).trans (ofAnnals_iso.mpr z))

lemma eliminate_marked (h : EliminateEarly g P Q W) : Marked (side Γ i) (ofAnnals W) := by
  obtain ⟨c,k,_⟩ := id h
  have bare {E : Set ℕ} {Θ : ASeq} {L : Linking (dressSeq E Θ)} (b : Bare L) (K : Set L.ι) :
      Bare (L.keep K) := fun u z e => b (u.1.val,u.2) z e
  rcases (eliminateEarly_literal g k).mp h with o|o
  · refine marked_iso (marked_keep (marked_mix (marked_insert (bare p.bare _) (bare q.bare _)
      (single_of _) (single_of _) (frame_facing g) (fun _ => side_first) fun _ => side_second f)
      (marked_mix (marked_copies (marked_rest (single_of _) _ fun _ => side_first))
        (marked_rest (single_of _) _ fun _ => side_second f))) _) o
  · refine marked_iso (marked_keep (marked_mix (marked_insert (bare q.bare _) (bare p.bare _)
      (single_of _) (single_of _) (frame_facing g).swap (fun _ => side_second f)
      fun _ => side_first)
      (marked_mix (marked_copies (marked_rest (single_of _) _ fun _ => side_second f))
        (marked_rest (single_of _) _ fun _ => side_first))) _) o

/-- **The two relations agree iff they agree on the dressed proofs.** -/
theorem agree_flat (e : dress A = .lit x s) :
    (∀ Z, Eliminate true r false f X Y Z ↔ Reduce f X Y Z) ↔
      ∀ W, EliminateEarly g P Q W ↔ LKStar.Compound.Reduce g P Q W := by
  have same {W W' : LKStar.Image.Annals (dressSeq {0,1} Ω)} {Z : Annals Ω}
      (w : Worn (ofAnnals W) Z) (w' : Worn (ofAnnals W') Z) (m : Marked (side Γ i) (ofAnnals W))
      (m' : Marked (side Γ i) (ofAnnals W')) : W'.toData.Iso W.toData :=
    ofAnnals_iso.mp (w'.back_by w m' m (LKStar.Image.iso_refl _))
  constructor
  · intro h W
    constructor
    · intro k
      obtain ⟨Z,w,z⟩ := eliminate_undress (r:=r) p q f e g k
      obtain ⟨W',w',k'⟩ := (reduce_flat p q f e g).mp ((h Z).mp z)
      exact (LKStar.Compound.reduce_congr (LKStar.Image.iso_refl _) (LKStar.Image.iso_refl _)
        (same w w' (eliminate_marked p q f g k) (reduce_marked p q f g k'))).mp k'
    · intro k
      obtain ⟨Z,w,z⟩ := reduce_undress p q f e g k
      obtain ⟨W',w',k'⟩ := (eliminate_flat (r:=r) p q f e g).mp ((h Z).mpr z)
      exact (Hughes.eliminateEarly_congr (LKStar.Image.iso_refl _) (LKStar.Image.iso_refl _)
        (same w w' (reduce_marked p q f g k) (eliminate_marked p q f g k'))).mp k'
  · intro h Z
    rw [eliminate_flat p q f e g,reduce_flat p q f e g]
    exact exists_congr fun W => and_congr_right fun _ => h W

end Criterion

/-! ## The criterion -/

/-- X uses the formula at i. -/
def Uses (X : Annals Γ) (i : Addr) : Prop := ∃ v, (X.h v).z = i

/-- X has a part that is a proof on its own and has no vertex at i: a nonempty set of whole links in
which every neighbour of a leaf is answered. -/
def Spare (X : Annals Γ) (i : Addr) : Prop :=
  ∃ K : Set X.W, K.Nonempty ∧ (∀ v ∈ K, ∀ w, X.colouring.r v w → w ∈ K) ∧
    (∀ v ∈ K, (X.h v).z ≠ i) ∧
    ∀ v ∈ K, ∀ a, (target Γ).Adj (X.h v) a → ∃ w ∈ K, X.C.Adj v w ∧ ¬ (target Γ).Adj (X.h w) a

/-- The parts of X are the parts of its linking. -/
theorem part_flat {L : Linking (dressSeq E Γ)} (w : Wear L X) (K : Set L.ι) :
    L.Lifts K ↔ ∀ v, (w.e.symm v).1.1 ∈ K → ∀ a, (target Γ).Adj (X.h v) a →
      ∃ v', (w.e.symm v').1.1 ∈ K ∧ X.C.Adj v v' ∧ ¬ (target Γ).Adj (X.h v') a := by
  have loc (v : X.W) : L.loc (w.e.symm v).1 = spot (X.h v) := by rw [w.loc,w.e.apply_symm_apply]
  have adj (v v' : X.W) : L.C.Adj (w.e.symm v).1 (w.e.symm v').1 ↔ X.C.Adj v v' := by
    rw [w.adj,w.e.apply_symm_apply,w.e.apply_symm_apply]
  constructor
  · intro l v m a h
    obtain ⟨u,n,o,k⟩ := l m (y:=spot a) (by rw [loc]; exact (adj_spot _ _).mpr h)
    let u' : Body L := ⟨u,(kept_adj o).2⟩
    obtain ⟨v',e⟩ := w.e.symm.surjective u'
    have e : (w.e.symm v').1 = u := congrArg Subtype.val e
    refine ⟨v',by rw [e]; exact n,(adj v v').mp (by rw [e]; exact o),fun b => k ?_⟩
    rw [← e,loc]; exact (adj_spot _ _).mpr b
  · intro h u m y r
    obtain ⟨z,hz,hy⟩ := adj_homes r
    obtain ⟨v,e⟩ := w.e.symm.surjective ⟨u,z,hz⟩
    have e : (w.e.symm v).1 = u := congrArg Subtype.val e
    subst e
    obtain ⟨b,l⟩ := (Hughes.raw_leaf r).2
    obtain ⟨a,rfl,_⟩ := leaf_home l hy
    rw [loc] at r
    obtain ⟨v',n,o,k⟩ := h v m a ((adj_spot _ _).mp r)
    refine ⟨(w.e.symm v').1,n,(adj v v').mpr o,fun b => k ?_⟩
    rw [loc] at b; exact (adj_spot _ _).mp b

theorem spare_flat {L : Linking (dressSeq E Γ)} (h : Worn L X) :
    Spare X i ↔ L.Residual (home i) := by
  obtain ⟨w⟩ := h
  have loc (v : X.W) : L.loc (w.e.symm v).1 = spot (X.h v) := by rw [w.loc,w.e.apply_symm_apply]
  have col (v v' : X.W) : (w.e.symm v).1.1 = (w.e.symm v').1.1 ↔ X.colouring.r v v' := by
    rw [w.col,w.e.apply_symm_apply,w.e.apply_symm_apply]
  constructor
  · rintro ⟨K,⟨v,m⟩,cl,off,l⟩
    -- the links of the vertices of K
    have mem (v : X.W) : (w.e.symm v).1.1 ∈ {k | ∃ v ∈ K, (w.e.symm v).1.1 = k} ↔ v ∈ K :=
      ⟨fun ⟨v',m,e⟩ => cl v' m v ((col v' v).mp e),fun m => ⟨v,m,rfl⟩⟩
    refine ⟨{k | ∃ v ∈ K, (w.e.symm v).1.1 = k},⟨_,v,m,rfl⟩,(part_flat w _).mpr ?_,?_⟩
    · intro v m a h
      obtain ⟨v',m',o⟩ := l v ((mem v).mp m) a h
      exact ⟨v',(mem v').mpr m',o⟩
    · rintro ⟨u,m,e⟩
      obtain ⟨v,e'⟩ := w.e.symm.surjective ⟨u,i,e⟩
      have e' : (w.e.symm v).1 = u := congrArg Subtype.val e'
      subst e'
      rw [loc] at e
      exact off v ((mem v).mp m) (home_inj.mp e)
  · rintro ⟨K,⟨k,m⟩,l,r⟩
    refine ⟨{v | (w.e.symm v).1.1 ∈ K},⟨w.e ⟨(k,false),kept_false L k⟩,?_⟩,?_,?_,?_⟩
    · change (w.e.symm (w.e _)).1.1 ∈ K
      rw [w.e.symm_apply_apply]; exact m
    · intro v m v' e
      change (w.e.symm v').1.1 ∈ K
      rw [← (col v v').mpr e]; exact m
    · exact fun v m e => r ⟨(w.e.symm v).1,m,by rw [loc,← e]; rfl⟩
    · exact (part_flat w K).mp l

/-- **Exactly when early collection gives the results of G7e**, at a literal, ⊤ or ⊥ and for all
Annals proofs, with either rule for ⊤ and ⊥. -/
theorem early_agreement (f : Frame Γ Δ Ω i j A) (e : ∃ x s, dress A = .lit x s)
    (fin : Structural.Image.FiniteRoots Ω) (X : Annals Γ) (Y : Annals Δ) :
    (∀ Z, Eliminate true r false f X Y Z ↔ Reduce f X Y Z) ↔
      (Uses X i ∨ Uses Y j) ∧ (Uses X i → ¬ Spare X i) ∧ (Uses Y j → ¬ Spare Y j) := by
  obtain ⟨x,s,e⟩ := e
  obtain ⟨P,p⟩ := flat (E:={0}) X rfl
  obtain ⟨Q,q⟩ := flat (E:={1}) Y rfl
  have g := frame f
  rw [e] at g
  obtain ⟨c,h⟩ := Hughes.exists_clear (dress_finite (E:={0,1}) (Set.toFinite _) fin)
  have uses {E : Set ℕ} {Θ : ASeq} {T : Annals Θ} {S : LKStar.Image.Annals (dressSeq E Θ)}
      (w : Worn (ofAnnals S) T) (i : Addr) : Meets S (home i) ↔ Uses T i := by
    rw [meets_iff w,Blank,Uses]
    push Not
    exact Iff.rfl
  rw [agree_flat p q f g e,Hughes.early_agreement h,uses p,uses q,spare_flat p,spare_flat q]
  exact Iff.rfl

end PWS.LKStar.Units.Structural.G13.Proc
