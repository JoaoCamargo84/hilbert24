import ProofsWithoutSyntax.LKStarUnitImageTest

/-! G7c. Reindexing the hit vertices. Unused coordinates outside the image
of the embedding play no part in any of the tests or counts. -/

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Image


variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {P : V → Path → Prop} {Q : W → Path → Prop} {e : V ↪ W}

/-- The rows agree on the injection, and the codomain has no other records. -/
structure Transfer (G : SimpleGraph V) (P : V → Path → Prop)
    (H : SimpleGraph W) (Q : W → Path → Prop) (e : V ↪ W) : Prop where
  adj : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)
  row : ∀ x s, P x s ↔ Q (e x) s
  onto : ∀ y ∈ hit Q, y ∈ Set.range e

namespace Transfer

variable (d : Transfer G P H Q e)
include d

lemma mem (x) : x ∈ hit P ↔ e x ∈ hit Q := exists_congr (d.row x)

lemma child (s : Bool) : Transfer G (down P s) H (down Q s) e :=
  ⟨d.adj,fun x t => d.row x (s::t),fun y m => d.onto y (hit_down m)⟩

lemma together {x y : V} : Together G (hit P) x y ↔ Together H (hit Q) (e x) (e y) := by
  constructor
  · intro u S c z
    exact u (e ⁻¹' S) (fun a b m n r =>
      c ((d.mem a).mp m) ((d.mem b).mp n) ((d.adj _ _).mp r)) z
  · intro h S c z
    have k : ClosedIn H (hit Q) (e '' S) := by
      intro u v a b
      obtain ⟨x,rfl⟩ := d.onto u a
      obtain ⟨y,rfl⟩ := d.onto v b
      rw [← d.adj,e.injective.mem_set_image,e.injective.mem_set_image]
      exact c ((d.mem _).mpr a) ((d.mem _).mpr b)
    exact e.injective.mem_set_image.mp (h _ k (Set.mem_image_of_mem _ z))

lemma part (x : V) : Transfer G (keepOn P (block G (hit P) x))
    H (keepOn Q (block H (hit Q) (e x))) e :=
  ⟨d.adj,fun y s => and_congr d.together (d.row y s),
    fun y m => d.onto y (hit_keep.mp m).2⟩

lemma units (A : Formula) : UnitsOK G A P ↔ UnitsOK H A Q := by
  induction A generalizing P Q with
  | lit => exact Iff.rfl
  | bot =>
    rw [UnitsOK,UnitsOK]
    refine ⟨?_,fun h x m => h _ ((d.mem x).mp m)⟩
    intro h y m
    obtain ⟨x,rfl⟩ := d.onto y m
    exact h _ ((d.mem x).mpr m)
  | top =>
    rw [UnitsOK,UnitsOK]
    constructor
    · intro h u a v b
      obtain ⟨x,rfl⟩ := d.onto u a
      obtain ⟨y,rfl⟩ := d.onto v b
      exact congrArg e (h ((d.mem _).mpr a) ((d.mem _).mpr b))
    · exact fun h x a y b => e.injective (h ((d.mem x).mp a) ((d.mem y).mp b))
  | disj A B i j =>
    rw [UnitsOK,UnitsOK]
    exact and_congr (i (d.child _)) (j (d.child _))
  | conj A B i j =>
    rw [UnitsOK,UnitsOK]
    constructor
    · intro h y m
      obtain ⟨x,rfl⟩ := d.onto y m
      exact (and_congr (i ((d.part x).child _)) (j ((d.part x).child _))).mp
        (h x ((d.mem _).mpr m))
    · intro h x m
      exact (and_congr (i ((d.part x).child _)) (j ((d.part x).child _))).mpr
        (h _ ((d.mem _).mp m))

lemma join : Join G P ↔ Join H Q := by
  constructor
  · intro h
    constructor
    · intro b y m
      obtain ⟨x,rfl⟩ := (d.child b).onto y m
      obtain ⟨v,n,r⟩ := h.crosses b x (((d.child b).mem _).mpr m)
      exact ⟨_,((d.child _).mem v).mp n,(d.adj _ _).mp r⟩
    · intro u a v b
      obtain ⟨x,rfl⟩ := (d.child _).onto u a
      obtain ⟨y,rfl⟩ := (d.child _).onto v b
      exact fun t => (d.adj _ _).mp (h.full _ (((d.child _).mem _).mpr a)
        _ (((d.child _).mem _).mpr b) (d.together.mpr t))
  · intro h
    constructor
    · intro b x m
      obtain ⟨v,n,r⟩ := h.crosses b _ (((d.child b).mem _).mp m)
      obtain ⟨y,rfl⟩ := (d.child _).onto v n
      exact ⟨_,((d.child _).mem y).mpr n,(d.adj _ _).mpr r⟩
    · exact fun x a y b t => (d.adj _ _).mpr (h.full _ (((d.child _).mem x).mp a)
        _ (((d.child _).mem y).mp b) (d.together.mp t))

lemma test (A : LKStar.Formula) : Test G A P ↔ Test H A Q := by
  induction A generalizing P Q with
  | lit => exact Iff.rfl
  | disj A B i j => exact and_congr (i (d.child _)) (j (d.child _))
  | conj A B i j => exact and_congr d.join (and_congr (i (d.child _)) (j (d.child _)))

lemma check (A : Formula) : Check G A P ↔ Check H A Q :=
  and_congr (d.test _) (d.units _)

lemma component_count : (blocks G (hit P)).ncard = (blocks H (hit Q)).ncard := by
  have eq (u : V) (hu : u ∈ hit P) : e '' block G (hit P) u = block H (hit Q) (e u) := by
    ext w
    constructor
    · rintro ⟨v,m,rfl⟩
      exact d.together.mp m
    · intro m
      obtain ⟨v,rfl⟩ := d.onto w (block_mem ((d.mem _).mp hu) m)
      exact ⟨v,d.together.mpr m,rfl⟩
  have b : (fun U => e '' U) '' blocks G (hit P) = blocks H (hit Q) := by
    ext U
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨e u,(d.mem _).mp hu,(eq u hu).symm⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨u,rfl⟩ := d.onto w hw
      exact ⟨_,⟨u,(d.mem _).mpr hw,rfl⟩,eq u ((d.mem _).mpr hw)⟩
  rw [← b,Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]

lemma count (A : LKStar.Formula) : localJoins G A P = localJoins H A Q := by
  induction A generalizing P Q with
  | lit => rfl
  | disj _ _ i j => rw [localJoins,localJoins,i (d.child false),j (d.child true)]
  | conj _ _ i j =>
    rw [localJoins,localJoins,i (d.child false),j (d.child true),d.component_count]

end Transfer

end PWS.LKStar.Units.Image
