import ProofsWithoutSyntax.LKStarG13Rows
import ProofsWithoutSyntax.LKStarG12A3
import ProofsWithoutSyntax.LKStarG12A4
import Mathlib.Data.Finset.Sort

/-!
# G13 E2: contracted cut formulas

`e2_same` and `e2_common` are the criteria of G12 a3 and a4. Both respect isomorphism
(`e2_same_invariant`, `e2_common_invariant`), and both are computed from finite data
(`decideExact`, `decideIntersect`). The data are the rows of expansion trees of the two inputs.
Every input in the image has such rows (`has_sheet`).
-/

namespace PWS.LKStar.G13

open PWS.LKStar.Formula Graph Compound Hughes Hughes.Linking
open PWS.LKStar.G12 (Input NoMix Agreement Contact)
open PWS.LKStar.G12.Fibres
open PWS.LKStar.G12.Probes (Exact Intersect)
open Image (Annals Enumerates JoinOK)
open Perm (Addr ASeq)
open Compound.Cell

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {f : Compound.Frame Γ Δ Ω i j A}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z : Annals Ω}

/-! ## The criteria -/

/-- **E2, the same results.** -/
theorem e2_same (g : Input f) : Agreement f X Y ↔ Exact f X Y := G12.Probes.exact_iff g

/-- **E2, a common result.** -/
theorem e2_common (g : Input f) : Contact f X Y ↔ Intersect f X Y := G12.Probes.intersect_iff g

lemma agreement_congr (x : X.toData.Iso X'.toData) (y : Y.toData.Iso Y'.toData) :
    Agreement f X Y ↔ Agreement f X' Y' :=
  forall_congr' fun _ => iff_congr (eliminateEarly_congr x y (Image.iso_refl _))
    (Compound.reduce_congr x y (Image.iso_refl _))

lemma contact_congr (x : X.toData.Iso X'.toData) (y : Y.toData.Iso Y'.toData) :
    Contact f X Y ↔ Contact f X' Y' :=
  exists_congr fun _ => and_congr (eliminateEarly_congr x y (Image.iso_refl _))
    (Compound.reduce_congr x y (Image.iso_refl _))

/-- Isomorphic inputs get the same answer. -/
theorem e2_same_invariant (g : Input f) (x : X.toData.Iso X'.toData) (y : Y.toData.Iso Y'.toData) :
    Exact f X Y ↔ Exact f X' Y' :=
  (e2_same g).symm.trans ((agreement_congr x y).trans (e2_same g))

theorem e2_common_invariant (g : Input f) (x : X.toData.Iso X'.toData)
    (y : Y.toData.Iso Y'.toData) : Intersect f X Y ↔ Intersect f X' Y' :=
  (e2_common g).symm.trans ((contact_congr x y).trans (e2_common g))

/-! ## The decision -/

/-- A proof given by finite data: its roots, with i in front, and a row for each root. -/
structure Sheet (X : Annals Γ) (i : Addr) where
  roots : List Addr
  port : Slot
  rows : Rows
  enum : Enumerates Γ (i :: roots)
  view : View X (i :: roots) (port :: rows)
  sound : Sound (port :: rows)

/-- Every proof in the image over finitely many roots can be given in this way. -/
theorem has_sheet (t : Compound.Target Γ) (h : Γ i = some A) (hx : JoinOK X) :
    Nonempty (Sheet X i) := by
  obtain ⟨zs,e⟩ := enumerate_first t h
  obtain ⟨x,l,v,s⟩ := present_head t.inc e hx
  exact ⟨⟨zs,x,l,e,v,s⟩⟩

/-- The names of the links in a list. -/
def listed (l : Rows) : List (Name l) :=
  ((names l).sort (· ≤ ·)).attach.map fun n => ⟨n.1,(Finset.mem_sort _).mp n.2⟩

lemma mem_listed {l : Rows} (n : Name l) : n ∈ listed l :=
  List.mem_map.mpr ⟨⟨n.1,(Finset.mem_sort _).mpr n.2⟩,List.mem_attach _ _,rfl⟩

/-- The terms of a word as a table. -/
def wordTable {κ : Type} [DecidableEq κ] (T : Table κ) (w : Word κ) : Table (Language T w) :=
  (queries T).pick Subtype.val

section Data

variable (a : Sheet X i) (b : Sheet Y j)

abbrev Links := Name (a.port :: a.rows) ⊕ Name (b.port :: b.rows)

def links : List (Links a b) :=
  (listed (a.port :: a.rows)).map Sum.inl ++ (listed (b.port :: b.rows)).map Sum.inr

lemma links_all : ∀ k, k ∈ links a b := by
  rintro (k|k) <;> simp [links,mem_listed]

/-- The cut as a root beside the others. -/
def seatOf : Addr := aside (a.roots ++ b.roots)

lemma seat_clear (f : Compound.Frame Γ Δ Ω i j A) : Clear Ω (seatOf a b) :=
  aside_clear fun z h => ((f.enumerates a.enum b.enum).2 z).mpr h

/-- The table of both inputs with the cut. -/
def both : Table (Links a b) :=
  (tab (i :: a.roots) (a.port :: a.rows)).encode (tab (j :: b.roots) (b.port :: b.rows)) i j
    (seatOf a b)

variable {a b}

lemma both_shows (f : Compound.Frame Γ Δ Ω i j A) :
    ((ofAnnals X).encode (ofAnnals Y) f (seat_clear a b f)).Shows (both a b) :=
  (tab_shows a.view a.sound).encode (tab_shows b.view b.sound) f _

lemma sheet_types (f : Compound.Frame Γ Δ Ω i j A) : b.port.ty = a.port.ty.dual := by
  rw [(f.tail a.enum a.view.1).1,(f.swap.tail b.enum b.view.1).1]

variable (a b)

/-- All results of G8b. -/
def late (f : Compound.Frame Γ Δ Ω i j A) : Side.Listing (fun r : Rows × Rows =>
    Calculate forest a.port a.rows b.port b.rows r.1 r.2) :=
  Side.results a.port a.rows b.port b.rows (sheet_types f)

/-- The table of a result of G8b. -/
def lateTable (r : Rows × Rows) : Table (Name (r.1 ++ r.2)) := tab (a.roots ++ b.roots) (r.1 ++ r.2)

/-- All results of Hughes's procedure with early collection, as words over the links. -/
def early (Ω : ASeq) (A : Formula) : List (Word (Links a b)) :=
  rankings (both a b) (links a b) Ω (seatOf a b) A true

/-- Both procedures have this result. -/
def Hit (r : Rows × Rows) (w : Word (Links a b)) : Prop :=
  Same (lateTable a b r) (wordTable (both a b) w)

instance (r : Rows × Rows) (w : Word (Links a b)) : Decidable (Hit a b r w) :=
  letI := languageFinite (both a b) (links a b) (links_all a b) w
  inferInstanceAs (Decidable (Same (lateTable a b r) (wordTable (both a b) w)))

variable {a b}

lemma late_spec (g : Input f) : Compound.Reduce f X Y Z ↔
    ∃ r ∈ (late a b f).all,View Z (a.roots ++ b.roots) (r.1 ++ r.2) := by
  rw [reduce_rows f g.first.inc g.second.inc g.out a.enum b.enum a.view a.sound b.view b.sound]
  constructor
  · rintro ⟨p,q,h,v⟩; exact ⟨(p,q),((late a b f).spec _).mpr h,v⟩
  · rintro ⟨⟨p,q⟩,h,v⟩; exact ⟨p,q,((late a b f).spec _).mp h,v⟩

lemma late_sound {r : Rows × Rows} (h : r ∈ (late a b f).all) :
    ctx r.1 = ctx a.rows ∧ ctx r.2 = ctx b.rows ∧ Sound (r.1 ++ r.2) :=
  calculate_safe (((late a b f).spec _).mp h) (sheet_types f) a.sound b.sound

lemma late_shows {r : Rows × Rows} (h : r ∈ (late a b f).all)
    (v : View Z (a.roots ++ b.roots) (r.1 ++ r.2)) : (ofAnnals Z).Shows (lateTable a b r) :=
  tab_shows v (late_sound h).2.2

/-- Every row of results is a proof. -/
lemma late_real (g : Input f) {r : Rows × Rows} (h : r ∈ (late a b f).all) :
    ∃ Z : Annals Ω,View Z (a.roots ++ b.roots) (r.1 ++ r.2) := by
  obtain ⟨p,q,s⟩ := late_sound h
  obtain ⟨Z,v,_⟩ := realize g.out (f.enumerates a.enum b.enum)
    (((f.tail a.enum a.view.1).2.replace p).app ((f.swap.tail b.enum b.view.1).2.replace q)) s
  exact ⟨Z,v⟩

lemma early_spec (f : Compound.Frame Γ Δ Ω i j A) : EliminateEarly f X Y Z ↔
    ∃ w ∈ early a b Ω A,(ofAnnals Z).Shows (wordTable (both a b) w) := by
  have k := seat_clear a b f
  have s := both_shows (a:=a) (b:=b) f
  constructor
  · intro u
    obtain ⟨w,h,v⟩ := G12.Probes.early_terms k s u
    exact ⟨w,(mem_rankings (links_all a b) k).mpr h,v⟩
  · rintro ⟨w,h,v⟩
    obtain ⟨Z',u,v'⟩ := G12.Probes.terms_early k s ((mem_rankings (links_all a b) k).mp h)
    exact (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _)
      (ofAnnals_iso.mp (shows_iso v' v))).mp u

lemma early_real (f : Compound.Frame Γ Δ Ω i j A) {w : Word (Links a b)} (h : w ∈ early a b Ω A) :
    ∃ Z : Annals Ω,(ofAnnals Z).Shows (wordTable (both a b) w) :=
  have k := seat_clear a b f
  let ⟨Z,_,v⟩ := G12.Probes.terms_early k (both_shows f) ((mem_rankings (links_all a b) k).mp h)
  ⟨Z,v⟩

lemma hit_spec {r : Rows × Rows} {w : Word (Links a b)} (h : r ∈ (late a b f).all)
    (v : View Z (a.roots ++ b.roots) (r.1 ++ r.2)) :
    Hit a b r w ↔ (ofAnnals Z).Shows (wordTable (both a b) w) := by
  constructor
  · intro ⟨e,p,q⟩
    obtain ⟨g,s,t⟩ := late_shows h v
    refine ⟨e.symm.trans g,fun x y => ?_,fun x => ?_⟩
    · obtain ⟨x,o⟩ := x
      obtain ⟨y,o'⟩ := y
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [s (x,o) (y,o'),p]
    · obtain ⟨x,o⟩ := x
      obtain ⟨x,rfl⟩ := e.surjective x
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      exact (t (x,o)).trans (q x o).symm
  · exact fun s => (same_iff (late_shows h v) s).mpr (Iso.refl _)

theorem agreement_lists (g : Input f) : Agreement f X Y ↔
    (∀ r ∈ (late a b f).all,∃ w ∈ early a b Ω A,Hit a b r w) ∧
      ∀ w ∈ early a b Ω A,∃ r ∈ (late a b f).all,Hit a b r w := by
  constructor
  · intro h
    constructor
    · intro r m
      obtain ⟨Z,v⟩ := late_real g m
      obtain ⟨w,n,s⟩ := (early_spec f).mp ((h Z).mpr ((late_spec g).mpr ⟨r,m,v⟩))
      exact ⟨w,n,(hit_spec m v).mpr s⟩
    · intro w n
      obtain ⟨Z,s⟩ := early_real f n
      obtain ⟨r,m,v⟩ := (late_spec g).mp ((h Z).mp ((early_spec f).mpr ⟨w,n,s⟩))
      exact ⟨r,m,(hit_spec m v).mpr s⟩
  · rintro ⟨h,k⟩ Z
    constructor
    · intro u
      obtain ⟨w,n,s⟩ := (early_spec (a:=a) (b:=b) f).mp u
      obtain ⟨r,m,t⟩ := k w n
      obtain ⟨Z',v⟩ := late_real g m
      have e := shows_iso ((hit_spec m v).mp t) s
      exact (late_spec g).mpr ⟨r,m,v.map (ofAnnals_iso.mp e)⟩
    · intro u
      obtain ⟨r,m,v⟩ := (late_spec (a:=a) (b:=b) g).mp u
      obtain ⟨w,n,t⟩ := h r m
      exact (early_spec f).mpr ⟨w,n,(hit_spec m v).mp t⟩

theorem contact_lists (g : Input f) : Contact f X Y ↔
    ∃ r ∈ (late a b f).all,∃ w ∈ early a b Ω A,Hit a b r w := by
  constructor
  · rintro ⟨Z,u,h⟩
    obtain ⟨r,m,v⟩ := (late_spec (a:=a) (b:=b) g).mp h
    obtain ⟨w,n,s⟩ := (early_spec (a:=a) (b:=b) f).mp u
    exact ⟨r,m,w,n,(hit_spec m v).mpr s⟩
  · rintro ⟨r,m,w,n,t⟩
    obtain ⟨Z,v⟩ := late_real g m
    exact ⟨Z,(early_spec f).mpr ⟨w,n,(hit_spec m v).mp t⟩,(late_spec g).mpr ⟨r,m,v⟩⟩

variable (a b)

/-- **The first criterion is decided from finite data.** -/
def decideExact (g : Input f) : Decidable (Exact f X Y) :=
  haveI : ∀ w, Decidable (∃ r ∈ (late a b f).all,Hit a b r w) := fun w =>
    decidable_of_iff (¬ ∀ r ∈ (late a b f).all,¬ Hit a b r w) (by simp)
  decidable_of_iff _ ((agreement_lists (a:=a) (b:=b) g).symm.trans (e2_same g))

/-- **The second criterion is decided from finite data.** -/
def decideIntersect (g : Input f) : Decidable (Intersect f X Y) :=
  haveI : Decidable (∃ r ∈ (late a b f).all,∃ w ∈ early a b Ω A,Hit a b r w) :=
    decidable_of_iff (¬ ∀ r ∈ (late a b f).all,¬ ∃ w ∈ early a b Ω A,Hit a b r w) (by simp)
  decidable_of_iff _ ((contact_lists (a:=a) (b:=b) g).symm.trans (e2_common g))

end Data

end PWS.LKStar.G13
