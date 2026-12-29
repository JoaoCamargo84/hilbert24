import ProofsWithoutSyntax.LKStarUnitImageAddress
import ProofsWithoutSyntax.LKStarUnitImageSite

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)


variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → Option ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

variable {Δ : Seq} {zs : List Addr}

/-!
## The actual leaves of the ordered sequent

First forget the proof of occupancy of a site. This lets us compare
locations before and after adjoining a new head to the list.
-/

structure Loc where
  z : Addr
  A : Formula
  v : (FG A).V

def Loc.path (l : Loc) := fmPath l.A l.v
def Loc.label (l : Loc) := (FG l.A).label l.v
def forget (x : Site Γ) : Loc := ⟨x.z,x.A,x.v⟩

lemma forget_inj : Function.Injective (forget (Γ := Γ)) := by
  intro x y e
  exact Site.unique (congrArg Loc.z e) (congrArg Loc.path e)

inductive Near : Loc → Loc → Prop where
  | here {z : Addr} {A : Formula} {a b : (FG A).V} (e : (FG A).G.Adj a b) :
      Near ⟨z,A,a⟩ ⟨z,A,b⟩

lemma Near.eq {x y : Loc} (e : Near x y) : x.z = y.z := by cases e; rfl

lemma near_site {x y : Site Γ} :
    Near (forget x) (forget y) ↔ (target Γ).Adj x y := by
  constructor
  · obtain ⟨x,A,m,a⟩ := x
    obtain ⟨y,B,n,b⟩ := y
    intro e
    cases e with | here k => exact Neighbour.here m k
  · intro e
    cases e with | here _ k => exact .here k

def slots : Seq → List Addr → ASeq
  | [],_ => fun _ => none
  | A :: Δ,zs => fun z => if z = zs.headD [] then some A else slots Δ zs.tail z

def locate : (Δ : Seq) → List Addr → (seqGraph Δ).V → Loc
  | [],_ => Empty.elim
  | A :: Δ,zs => Sum.elim (fun a => ⟨zs.headD [],A,a⟩) (locate Δ zs.tail)

lemma slot_forest {T : Formula → Type} (n : Forest T Δ) (zs : List Addr) :
    Perm.forestAt (fun A _ => A) Δ zs n = slots Δ zs := by
  induction Δ generalizing zs with
  | nil => rfl
  | cons A Δ ih =>
    funext z
    simp only [Perm.forestAt,slots,ih n.2]

lemma locate_mem (l : zs.length = Δ.length) (x : (seqGraph Δ).V) :
    (locate Δ zs x).z ∈ zs := by
  induction Δ generalizing zs with
  | nil => exact Empty.elim x
  | cons A Δ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at l
    rcases x with u|u
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa using l) u)

lemma locate_label (x : (seqGraph Δ).V) :
    (locate Δ zs x).label = (seqGraph Δ).label x := by
  induction Δ generalizing zs with
  | nil => exact Empty.elim x
  | cons A Δ ih =>
    rcases x with u|u
    · rfl
    · exact ih u

lemma locate_iff (l : zs.length = Δ.length) (d : zs.Nodup) (a : Loc) :
    (∃ x, locate Δ zs x = a) ↔ slots Δ zs a.z = some a.A := by
  induction Δ generalizing zs with
  | nil =>
    exact ⟨fun ⟨x,_⟩ => Empty.elim x,by simp [slots]⟩
  | cons A Δ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at l
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have len : zs.length = Δ.length := by simpa using l
    simp only [slots,List.headD_cons,List.tail_cons]
    constructor
    · rintro ⟨x,rfl⟩
      rcases x with u|u
      · exact ite_eq_left rfl
      · have ne : (locate Δ zs u).z ≠ z := fun k => n (k ▸ locate_mem len u)
        erw [ite_eq_right ne]
        exact (ih len d).mp ⟨u,rfl⟩
    · intro e
      by_cases q : a.z = z
      · erw [ite_eq_left q] at e
        obtain ⟨y,B,b⟩ := a
        change y = z at q
        change some A = some B at e
        obtain rfl := Option.some.inj e
        subst y
        exact ⟨Sum.inl b,rfl⟩
      · erw [ite_eq_right q] at e
        obtain ⟨u,t⟩ := (ih len d).mpr e
        exact ⟨Sum.inr u,t⟩

lemma locate_faithful (l : zs.length = Δ.length) (d : zs.Nodup) :
    Function.Injective (locate Δ zs) ∧
    ∀ x y, (seqGraph Δ).G.Adj x y ↔ Near (locate Δ zs x) (locate Δ zs y) := by
  induction Δ generalizing zs with
  | nil => exact ⟨fun x => Empty.elim x,fun x => Empty.elim x⟩
  | cons A Δ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at l
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have len : zs.length = Δ.length := by simpa using l
    obtain ⟨i,a⟩ := ih len d
    have ne (x) : (locate Δ zs x).z ≠ z := fun k => n (k ▸ locate_mem len x)
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (fmPath_injective A (congrArg Loc.path h))
      · exact (ne y (congrArg Loc.z h.symm)).elim
      · exact (ne x (congrArg Loc.z h)).elim
      · exact congrArg Sum.inr (i h)
    · rintro (x|x) (y|y)
      · change (FG A).G.Adj x y ↔ Near ⟨z,A,x⟩ ⟨z,A,y⟩
        exact ⟨Near.here,fun e => by cases e; assumption⟩
      · exact ⟨False.elim,fun e => (ne y e.eq.symm).elim⟩
      · exact ⟨False.elim,fun e => (ne x e.eq).elim⟩
      · exact a x y

def listTarget (Δ : Seq) := slots Δ (Perm.roots Δ.length)

def atSlot (Δ : Seq) (x : (seqGraph Δ).V) : Site (listTarget Δ) :=
  let r := locate Δ (Perm.roots Δ.length) x
  ⟨r.z,r.A,(locate_iff (Perm.roots_length _) (Perm.nice_roots _).nodup r).mp ⟨x,rfl⟩,r.v⟩

/-- The bijection compares actual occurrences, even for repeated formulas. -/
noncomputable def slotsEquiv (Δ : Seq) : (seqGraph Δ).V ≃ Site (listTarget Δ) :=
  Equiv.ofBijective (atSlot Δ) (by
    have l := Perm.roots_length Δ.length
    have d := (Perm.nice_roots Δ.length).nodup
    constructor
    · exact fun _ _ e => (locate_faithful (Δ := Δ) l d).1 (congrArg forget e)
    · intro y
      obtain ⟨x,m⟩ := (locate_iff (Δ := Δ) l d (forget y)).mpr y.live
      exact ⟨x,forget_inj m⟩)

lemma slots_adj (x y : (seqGraph Δ).V) :
    (seqGraph Δ).G.Adj x y ↔
    (target (listTarget Δ)).Adj (slotsEquiv Δ x) (slotsEquiv Δ y) :=
  ((locate_faithful (Perm.roots_length _) (Perm.nice_roots _).nodup).2 x y).trans
    (near_site (x := slotsEquiv Δ x) (y := slotsEquiv Δ y))

lemma slots_label (x : (seqGraph Δ).V) : (slotsEquiv Δ x).label = (seqGraph Δ).label x :=
  locate_label (zs := Perm.roots Δ.length) x

abbrev Listed (Δ : Seq) := PWS.CombinatorialProof (seqGraph Δ).G (seqGraph Δ).label

noncomputable def address (X : Listed Δ) : Annals (listTarget Δ) where
  W := X.W
  C := X.C
  colouring := X.colouring
  h := slotsEquiv Δ ∘ X.h
  isCograph := X.isCograph
  isColouring := X.isColouring
  isNice := X.isNice
  isSkewFibration := by
    refine ⟨fun _ _ e => (slots_adj _ _).mp (X.isSkewFibration.1 e),?_⟩
    intro u y e
    obtain ⟨v,rfl⟩ := (slotsEquiv Δ).surjective y
    obtain ⟨w,m,n⟩ := X.isSkewFibration.2 u v ((slots_adj _ _).mpr e)
    exact ⟨w,m,fun k => n ((slots_adj _ _).mpr k)⟩
  axiomatic := by
    intro u
    simpa only [IsAxiomatic,Function.comp_apply,slots_label] using X.axiomatic u

theorem address_iso_iff (X Y : Listed Δ) :
    (address X).toData.Iso (address Y).toData ↔ X.toData.Iso Y.toData := by
  constructor
  · rintro ⟨e,a,b,c⟩
    exact ⟨e,a,b,fun u => (slotsEquiv Δ).injective (c u)⟩
  · rintro ⟨e,a,b,c⟩
    exact ⟨e,a,b,fun u => congrArg (slotsEquiv Δ) (c u)⟩

def ListJoinOK (X : Listed Δ) := JoinOK (address X)
def ListUnitOK (X : Listed Δ) := UnitOK (address X)
def ListCovers (X : Listed Δ) := Covers (address X)

def blanks : (Δ : Seq) → Forest (fun _ => Unit) Δ
  | [] => ()
  | _ :: Δ => ((),blanks Δ)

lemma list_incomp (Δ : Seq) : Perm.Incomp (listTarget Δ) := by
  rw [listTarget,← slot_forest (blanks Δ)]
  exact Perm.incomp_forestAt _ (Perm.roots_length _) (Perm.nice_roots _) _

lemma slots_enum (l : zs.length = Δ.length) (d : zs.Nodup) :
    Enumerates (slots Δ zs) zs := by
  rw [← slot_forest (blanks Δ)]
  exact ⟨d,fun _ => ⟨Perm.forestAt_ne_none _ l _,fun h => by
    by_contra k
    exact h (Perm.forestAt_none _ l _ k)⟩⟩

lemma slots_list (l : zs.length = Δ.length) (d : zs.Nodup) :
    zs.filterMap (slots Δ zs) = Δ := by
  induction Δ generalizing zs with
  | nil => rw [List.length_eq_zero_iff.mp l]; rfl
  | cons A Δ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at l
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have eq : zs.filterMap (slots (A :: Δ) (z :: zs)) = zs.filterMap (slots Δ zs) := by
      apply List.filterMap_congr
      intro a ma
      have ne : a ≠ z := fun e => n (e ▸ ma)
      simp only [slots,List.headD_cons,List.tail_cons,ne,↓reduceIte]
    rw [List.filterMap_cons,eq,ih (by simpa using l) d]
    simp [slots]

end PWS.LKStar.Units.Image
