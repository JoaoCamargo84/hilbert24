import ProofsWithoutSyntax.LKStarG12PathRead

/-!
# Extending individual input paths at a connective
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A B : Formula}
  {T : Table κ} {w v : Word κ} {X : Linking Γ} {Y : Linking Δ}

open Strand

/-- Transport a test along a constructor whose attainable values are
exactly the admissible terms. -/
theorem read_range {μ : Type} {R : Table μ} {P : μ → Prop} (f : μ → Strand κ)
    (inj : Function.Injective f)
    (range : ∀ y, fits T v y ↔ ∃ i, P i ∧ f i = y)
    (site : ∀ i b, (f i).site T b = R.loc (i,b))
    (near : ∀ i b j d, (f i).near T b (f j) d = R.adj (i,b) (j,d))
    (h : ∀ (g : Language T v → μ), Function.Injective g →
      (∀ i, P i ↔ ∃ j, g j = i) → Y.Shows (R.pick g)) :
    Reads Y T v := by
  have ref (x : Language T v) := (range x.val).mp x.property
  choose g ok val using ref
  have u : Function.Injective g :=
    fun _ _ e => Subtype.ext ((val _).symm.trans ((congrArg f e).trans (val _)))
  have l (i) : P i ↔ ∃ j, g j = i := by
    constructor
    · intro p
      let x : Language T v := ⟨f i,(range _).mpr ⟨i,p,rfl⟩⟩
      exact ⟨x,inj (val x)⟩
    · rintro ⟨j,rfl⟩
      exact ok j
  obtain ⟨e,a,b⟩ := h g u l
  refine ⟨e,?_,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩
    have eq := near (g i) s (g j) t
    rw [val,val] at eq
    exact (a (i,s) (j,t)).trans (iff_of_eq (congrArg (· = true) eq.symm))
  · rintro ⟨i,s⟩
    have eq := site (g i) s
    rw [val] at eq
    exact (b (i,s)).trans eq.symm

abbrev tests (T : Table κ) (w : Word κ) : Table (Language T w) :=
  (queries T).pick Subtype.val

def paint (T : Table κ) (w : Word κ) (c : Addr) :
    Language T w × Option Bool → Strand κ := fun i => .colour c i.2 i.1.val

omit [DecidableEq κ] in
lemma paint_inj : Function.Injective (paint T w c) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ e
  obtain ⟨_,v,a⟩ := Strand.colour.inj e
  exact Prod.ext (Subtype.ext a) v

lemma paint_range (o : Bool) (y : Strand κ) :
    fits T (.fork c o :: w) y ↔
    ∃ i, (tests T w).Part c o i ∧ paint T w c i = y := by
  constructor
  · cases y with
    | colour z t x =>
      simp only [fits]
      rintro ⟨rfl,m,k⟩
      exact ⟨(⟨x,m⟩,t),by cases t <;> exact k,rfl⟩
    | _ => simp [fits]
  · rintro ⟨⟨i,t⟩,p,rfl⟩
    simp only [paint,fits]
    exact ⟨trivial,i.property,by cases t <;> exact p⟩

lemma paint_near (i : Language T w × Option Bool) b (j : Language T w × Option Bool) d :
    (paint T w c i).near T b (paint T w c j) d =
    ((tests T w).compound c).adj (i,b) (j,d) := by
  rw [paint,paint,near]
  rfl

variable {D E : Formula}

lemma Reads.reduceOr (a : Reads X T w) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A B) (conj D E))) :
    Reads (X.reduceOr f h) T (.fork c false :: w) :=
  read_range (R:=(tests T w).compound c) (paint T w c) paint_inj (paint_range false)
    (fun _ _ => by rw [paint,Strand.site]; rfl) paint_near
    (fun _ i m => Shows.reduceOr (T:=tests T w) a f h i m)

lemma Reads.reduceAnd (a : Reads X T w) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A B) (disj D E))) :
    Reads (X.reduceAnd f h) T (.fork c true :: w) :=
  read_range (R:=(tests T w).compound c) (paint T w c) paint_inj (paint_range true)
    (fun _ _ => by rw [paint,Strand.site]; rfl) paint_near
    (fun _ i m => Shows.reduceAnd (T:=tests T w) a f h i m)

end PWS.LKStar.G12.Fibres
