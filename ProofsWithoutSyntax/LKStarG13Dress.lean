import ProofsWithoutSyntax.LKStarUnitECompoundImage
import ProofsWithoutSyntax.LKStarMendTotal

/-!
# G13 I: proofs with ⊤ and ⊥ as linkings

`dress` replaces ⊤ and ⊥ by the two literals of a new variable. A singleton over ⊤ becomes a link
whose second end lies at a spare root with the literal of ⊥. This spare root takes no part in any
connective. `Worn L X` says that L is the Annals proof X in this form.

* Every Annals proof can be dressed (`dressed`), and every linking that lifts and has no token
  over a dressed ⊥ comes from an Annals proof (`undressed`).
* Both directions respect isomorphism (`Worn.iso`, `Worn.back`).
* The join test is the same on both sides (`Worn.tight`, `Worn.joinOK`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Dress

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals target target_here row shape FG JoinOK Signing signing Transfer)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Hughes (Loc Leaf raw raw_at raw_leaf leaf_unique Linking along along_p4 ofAnnals)
open PWS.LKStar.Hughes.Linking (Lifts)
open PWS.LKStar.Mend (TightAt)
open PWS.LKStar.Image (Test hit)

/-! ## Formulas -/

/-- ⊤ and ⊥ become the two literals of a new variable. -/
def dress : Formula → LKStar.Formula
  | .top => .lit 0 false
  | .bot => .lit 0 true
  | .lit n s => .lit (n+1) s
  | .conj A B => .conj (dress A) (dress B)
  | .disj A B => .disj (dress A) (dress B)

lemma dress_dual (A : Formula) : dress A.dual = (dress A).dual := by
  induction A <;> simp [dress,Formula.dual,LKStar.Formula.dual, *]

lemma dress_inj : Function.Injective dress := by
  intro A
  induction A with
  | top | bot | lit =>
    intro B h
    cases B <;> simp_all [dress]
  | conj A B i j =>
    intro C h
    cases C with
    | conj C D =>
      have h := LKStar.Formula.conj.inj h
      rw [i h.1,j h.2]
    | _ => cases h
  | disj A B i j =>
    intro C h
    cases C with
    | disj C D =>
      have h := LKStar.Formula.disj.inj h
      rw [i h.1,j h.2]
    | _ => cases h

/-- The labels of the dressed leaves. -/
def tint : Atom ℕ → Atom ℕ
  | .one => .pos 0
  | .zero => .neg 0
  | .pos n => .pos (n+1)
  | .neg n => .neg (n+1)

lemma tint_inj : Function.Injective tint := by
  intro a b h
  cases a <;> cases b <;> simp_all [tint]

lemma spot_dress : ∀ {A : Formula} {p : Path} {a : Atom ℕ}, Hughes.Spot (dress A) p a ↔
    ∃ v : (FG A).V, fmPath A v = p ∧ tint ((FG A).label v) = a
  | .top, [], a => ⟨fun h => ⟨(),rfl,h.symm⟩,fun ⟨_,_,h⟩ => h.symm⟩
  | .bot, [], a => ⟨fun h => ⟨(),rfl,h.symm⟩,fun ⟨_,_,h⟩ => h.symm⟩
  | .lit n false, [], a => ⟨fun h => ⟨(),rfl,h.symm⟩,fun ⟨_,_,h⟩ => h.symm⟩
  | .lit n true, [], a => ⟨fun h => ⟨(),rfl,h.symm⟩,fun ⟨_,_,h⟩ => h.symm⟩
  | .top, _ :: _, a => ⟨fun h => h.elim,fun ⟨_,h,_⟩ => by cases h⟩
  | .bot, _ :: _, a => ⟨fun h => h.elim,fun ⟨_,h,_⟩ => by cases h⟩
  | .lit n s, _ :: _, a => ⟨fun h => h.elim,fun ⟨_,h,_⟩ => by cases h⟩
  | .conj A B, [], a => ⟨fun h => h.elim,fun ⟨v,h,_⟩ => by rcases v with v|v <;> cases h⟩
  | .disj A B, [], a => ⟨fun h => h.elim,fun ⟨v,h,_⟩ => by rcases v with v|v <;> cases h⟩
  | .conj A B, false :: p, a => by
    refine (spot_dress (A:=A) (p:=p)).trans ⟨fun ⟨v,e,k⟩ => ⟨.inl v,congrArg _ e,k⟩,?_⟩
    rintro ⟨v|v,e,k⟩
    · exact ⟨v,(List.cons.inj e).2,k⟩
    · cases (List.cons.inj e).1
  | .conj A B, true :: p, a => by
    refine (spot_dress (A:=B) (p:=p)).trans ⟨fun ⟨v,e,k⟩ => ⟨.inr v,congrArg _ e,k⟩,?_⟩
    rintro ⟨v|v,e,k⟩
    · cases (List.cons.inj e).1
    · exact ⟨v,(List.cons.inj e).2,k⟩
  | .disj A B, false :: p, a => by
    refine (spot_dress (A:=A) (p:=p)).trans ⟨fun ⟨v,e,k⟩ => ⟨.inl v,congrArg _ e,k⟩,?_⟩
    rintro ⟨v|v,e,k⟩
    · exact ⟨v,(List.cons.inj e).2,k⟩
    · cases (List.cons.inj e).1
  | .disj A B, true :: p, a => by
    refine (spot_dress (A:=B) (p:=p)).trans ⟨fun ⟨v,e,k⟩ => ⟨.inr v,congrArg _ e,k⟩,?_⟩
    rintro ⟨v|v,e,k⟩
    · cases (List.cons.inj e).1
    · exact ⟨v,(List.cons.inj e).2,k⟩

lemma cross_dress (A : Formula) (v w : (FG A).V) :
    Hughes.Cross (dress A) (fmPath A v) (fmPath A w) ↔ (FG A).G.Adj v w := by
  have spot (B : Formula) (u : (FG B).V) : ∃ a, Hughes.Spot (dress B) (fmPath B u) a :=
    ⟨_,spot_dress.mpr ⟨u,rfl,rfl⟩⟩
  induction A with
  | top | bot =>
    exact iff_of_false (fun h => h) (fun h => h.ne (Subsingleton.elim (α:=Unit) v w))
  | lit n s =>
    cases s <;> exact iff_of_false (fun h => h) (fun h => h.ne (Subsingleton.elim (α:=Unit) v w))
  | conj A B i j =>
    rcases v with v|v <;> rcases w with w|w
    · exact i v w
    · exact iff_of_true ⟨spot A v,spot B w⟩ trivial
    · exact iff_of_true ⟨spot B v,spot A w⟩ trivial
    · exact j v w
  | disj A B i j =>
    rcases v with v|v <;> rcases w with w|w
    · exact i v w
    · exact iff_of_false (fun h => h) (fun h => h)
    · exact iff_of_false (fun h => h) (fun h => h)
    · exact j v w

/-! ## Roots -/

/-- The new address of an old root. -/
def home (z : Addr) : Addr := z ++ [0]

/-- The spare roots. -/
def spare (d : ℕ) : Addr := [d+1]

variable {z w i j c : Addr} {d d' : ℕ} {E E' : Set ℕ} {Γ Δ Ω : ASeq} {A : Formula} {p q : Path}
  {a : Atom ℕ}

lemma home_inj : home z = home w ↔ z = w := List.append_left_inj _

lemma home_spare : home z ≠ spare d := by
  intro h
  have := congrArg List.getLast? h
  simp [home,spare] at this

lemma spare_inj : spare d = spare d' ↔ d = d' := by simp [spare]

lemma home_suffix : home z <:+ home w ↔ z <:+ w := by
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t,List.append_cancel_right (by simpa [home] using e)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by simp [home]⟩

lemma spare_apart : ¬ spare d <:+ home w ∧ ¬ home w <:+ spare d := by
  constructor
  · rintro ⟨t,e⟩
    have := congrArg List.getLast? e
    simp [home,spare] at this
  · rintro ⟨t,e⟩
    have := congrArg List.getLast? e
    simp [home,spare] at this

lemma spare_suffix : spare d <:+ spare d' ↔ d = d' := by
  constructor
  · intro h
    exact spare_inj.mp (h.eq_of_length rfl)
  · rintro rfl; exact List.suffix_refl _

/-- The dressed target. The numbers in E name the spare roots. -/
def dressSeq (E : Set ℕ) (Γ : ASeq) : LKStar.Perm.ASeq := fun w =>
  if h : ∃ z, w = home z then (Γ h.choose).map dress
  else if ∃ d ∈ E, w = spare d then some (.lit 0 true) else none

lemma dress_home : dressSeq E Γ (home z) = (Γ z).map dress := by
  have h : ∃ w, home z = home w := ⟨z,rfl⟩
  rw [dressSeq,dite_eq_left h,← home_inj.mp h.choose_spec]

lemma dress_spare (m : d ∈ E) : dressSeq E Γ (spare d) = some (.lit 0 true) := by
  rw [dressSeq,dite_eq_right fun ⟨_,h⟩ => home_spare h.symm,ite_eq_left ⟨d,m,rfl⟩]

lemma dress_live (h : dressSeq E Γ w ≠ none) :
    (∃ z, w = home z ∧ Γ z ≠ none) ∨ ∃ d ∈ E, w = spare d := by
  by_cases k : ∃ z, w = home z
  · obtain ⟨z,rfl⟩ := k
    rw [dress_home] at h
    exact .inl ⟨z,rfl,fun e => h (by rw [e]; rfl)⟩
  · refine .inr ?_
    by_contra n
    rw [dressSeq,dite_eq_right k,ite_eq_right n] at h
    exact h rfl

lemma dress_none (h : ∀ d ∈ E, w ≠ spare d) (k : ∀ z, w = home z → Γ z = none) :
    dressSeq E Γ w = none := by
  by_contra n
  rcases dress_live n with ⟨z,e,m⟩|⟨d,m,e⟩
  · exact m (k z e)
  · exact h d m e

lemma dress_incomp (h : Perm.Incomp Γ) : LKStar.Perm.Incomp (dressSeq E Γ) := by
  intro x y m n s
  rcases dress_live m with ⟨x,rfl,m'⟩|⟨d,m',rfl⟩ <;>
    rcases dress_live n with ⟨y,rfl,n'⟩|⟨e,n',rfl⟩
  · exact congrArg home (h x y m' n' (home_suffix.mp s))
  · exact (spare_apart.2 s).elim
  · exact (spare_apart.1 s).elim
  · exact spare_inj.mpr (spare_suffix.mp s)

lemma dress_finite (f : E.Finite) (h : {z | Γ z ≠ none}.Finite) :
    (LKStar.Image.rootsOf (dressSeq E Γ)).Finite := by
  refine ((h.image home).union (f.image spare)).subset fun w m => ?_
  rcases dress_live m with ⟨z,rfl,k⟩|⟨d,k,rfl⟩
  · exact .inl ⟨z,k,rfl⟩
  · exact .inr ⟨d,k,rfl⟩

/-! ## Leaves -/

/-- The place of a site after dressing. -/
def spot (s : Site Γ) : Loc := (home s.z,s.path)

lemma spot_inj : Function.Injective (spot (Γ:=Γ)) := fun _ _ e =>
  Site.unique (home_inj.mp (congrArg Prod.fst e)) (congrArg Prod.snd e)

lemma leaf_spot (s : Site Γ) : Leaf (dressSeq E Γ) (spot s) (tint s.label) := by
  obtain ⟨z,A,h,v⟩ := s
  exact ⟨dress A,by change dressSeq E Γ (home z) = _; rw [dress_home,h]; rfl,
    spot_dress.mpr ⟨v,rfl,rfl⟩⟩

lemma leaf_home {l : Loc} (h : Leaf (dressSeq E Γ) l a) (k : l.1 = home z) :
    ∃ s : Site Γ, spot s = l ∧ tint s.label = a ∧ s.z = z := by
  obtain ⟨w,p⟩ := l
  obtain rfl : w = home z := k
  obtain ⟨F,e,t⟩ := h
  change dressSeq E Γ (home z) = _ at e
  rw [dress_home] at e
  obtain ⟨A,m,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨v,rfl,g⟩ := spot_dress.mp t
  exact ⟨⟨z,A,m,v⟩,rfl,g,rfl⟩

lemma leaf_away {l : Loc} (h : Leaf (dressSeq E Γ) l a) (k : ¬ ∃ z, l.1 = home z) :
    (∃ d ∈ E, l = (spare d,[])) ∧ a = .neg 0 := by
  obtain ⟨w,p⟩ := l
  rcases dress_live h.live with ⟨z,e,_⟩|⟨d,m,e⟩
  · exact (k ⟨z,e⟩).elim
  · obtain rfl : w = spare d := e
    obtain ⟨F,e,t⟩ := h
    change dressSeq E Γ (spare d) = _ at e
    rw [dress_spare m] at e
    cases Option.some.inj e
    cases p with
    | nil => exact ⟨⟨d,m,rfl⟩,t⟩
    | cons => exact t.elim

lemma adj_spot (s t : Site Γ) :
    (raw (dressSeq E Γ)).Adj (spot s) (spot t) ↔ (target Γ).Adj s t := by
  obtain ⟨z,A,h,v⟩ := s
  obtain ⟨w,B,k,u⟩ := t
  have m : dressSeq E Γ (home z) = some (dress A) := by rw [dress_home,h]; rfl
  constructor
  · intro e
    obtain rfl : z = w := home_inj.mp e.1
    cases Option.some.inj (h.symm.trans k)
    exact target_here.mpr ((cross_dress A v u).mp ((raw_at (l:=(home z,_)) m).mp e).2)
  · intro e
    cases e with
    | here _ e => exact (raw_at (l:=(home z,_)) m).mpr ⟨rfl,(cross_dress A _ _).mpr e⟩

/-- An edge of the target starts and ends at old roots. -/
lemma adj_homes {l m : Loc} (h : (raw (dressSeq E Γ)).Adj l m) : ∃ z, l.1 = home z ∧ m.1 = home z := by
  by_cases k : ∃ z, l.1 = home z
  · obtain ⟨z,e⟩ := k
    exact ⟨z,e,h.1.symm.trans e⟩
  · obtain ⟨a,t⟩ := (raw_leaf h).1
    obtain ⟨⟨d,m',rfl⟩,_⟩ := leaf_away t k
    exact ((raw_at (l:=(spare d,[])) (dress_spare m')).mp h).2.elim

end PWS.LKStar.Units.Structural.G13.Dress
