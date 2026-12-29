import ProofsWithoutSyntax.LKStarUnitECutFree
import ProofsWithoutSyntax.LKStarUnitEReady

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Occurrence lists with explicit empty roots -/

inductive Cell (ι : Type) where
  | gap (A : Formula)
  | hit (v : Val ι)

open Cell
abbrev Row (ι : Type) := List (Cell ι)

variable {ι κ : Type} {x y : Cell ι} {l m : Row ι} {A B : Formula}

def Cell.ty : Cell ι → Formula
  | gap A => A
  | hit v => v.1

def Cell.val : Cell ι → Option (Val ι)
  | gap _ => none
  | hit v => some v

def Cell.draw : Cell ι → Graph ι
  | gap _ => Graph.empty
  | hit v => graph v

def Cell.rename (f : ι → κ) : Cell ι → Cell κ
  | gap A => gap A
  | hit v => hit (v.rename f)

def ctx (l : Row ι) := l.map Cell.ty
def live (l : Row ι) := l.filterMap Cell.val
def ends (l : Row ι) := bag (live l)
def blanks (Δ : Seq) : Row ι := Δ.map gap
def tag (f : ι → κ) (l : Row ι) := l.map (Cell.rename f)

@[simp] lemma ctx_nil : ctx ([] : Row ι) = [] := rfl
@[simp] lemma ctx_cons : ctx (x :: l) = x.ty :: ctx l := rfl
@[simp] lemma ctx_app : ctx (l ++ m) = ctx l ++ ctx m := List.map_append
@[simp] lemma ctx_blanks (Δ : Seq) : ctx (blanks (ι:=ι) Δ) = Δ := by
  induction Δ <;> simp_all [blanks,ctx,Cell.ty]
@[simp] lemma ctx_tag (f : ι → κ) : ctx (tag f l) = ctx l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change _ :: ctx (tag f l) = _ :: ctx l
    rw [ih]
    cases x <;> rfl

@[simp] lemma live_gap : live (gap A :: l) = live l := rfl
@[simp] lemma live_hit {a : Val ι} : live (hit a :: l) = a :: live l := rfl
@[simp] lemma live_app : live (l ++ m) = live l ++ live m := List.filterMap_append
@[simp] lemma live_blanks (Δ : Seq) : live (blanks (ι:=ι) Δ) = [] := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => exact ih

@[simp] lemma live_tag (f : ι → κ) : live (tag f l) = (live l).map (Val.rename f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | gap => exact ih
    | hit a => exact congrArg (List.cons _) ih

@[simp] lemma ends_cons : ends (x :: l) = x.draw.support + ends l := by
  cases x with
  | gap => simp [ends,Cell.draw]
  | hit => rfl

@[simp] lemma ends_app : ends (l ++ m) = ends l + ends m := by
  simp [ends,bag]

lemma rename_draw (x : Cell ι) (f : ι → κ) :
    (x.rename f).draw = x.draw.rename f := by
  cases x with
  | gap => simp [Cell.rename,Cell.draw,Graph.empty,Graph.rename]
  | hit a => exact (extract_rename f a.1 a.2).symm

@[simp] lemma ends_tag (f : ι → κ) : ends (tag f l) = (ends l).map (Prod.map f id) := by
  induction l with
  | nil => simp [ends,tag,bag,live]
  | cons x l ih =>
    change ends (x.rename f :: tag f l) = _
    rw [ends_cons,ends_cons,ih,Multiset.map_add,rename_draw]
    simp only [support,Graph.rename,Multiset.map_map]
    rfl

/-- A proof-independent condition, including nonemptiness. -/
structure Sound (l : Row ι) : Prop where
  raw : ∃ name, Raw name (live l)
  ne : live l ≠ []

lemma sound_live (e : live l = live m) : Sound l ↔ Sound m := by
  constructor <;> rintro ⟨r,k⟩ <;> constructor <;> first | rwa [e] | rwa [← e]

lemma Sound.nd (h : Sound l) : (ends l).Nodup := h.raw.choose_spec.distinct
lemma Sound.build (h : Sound l) : Build (live l) :=
  build_of_raw h.raw.choose_spec h.ne

theorem sound_of (b : Build (live l)) (d : (ends l).Nodup) : Sound l := by
  obtain ⟨p,f,e⟩ := b
  have eq : vals (annotate p f) = live l := (congrArg vals e).trans (vals_pack _)
  have i := injective_of_bag p f (by rw [eq]; exact d)
  obtain ⟨n,h,k⟩ := raw_of_annotate p i
  rw [eq] at h k
  exact ⟨⟨n,h⟩,k⟩

lemma Sound.perm (h : Sound l) (e : l.Perm m) : Sound m := by
  have p : (live l).Perm (live m) := e.filterMap Cell.val
  exact sound_of (h.build.perm p) (by unfold ends; rw [← bag_perm p]; exact h.nd)

lemma Sound.pad (h : Sound l) (Δ : Seq) : Sound (l ++ blanks Δ) :=
  (sound_live (m:=l) (by simp)).mpr h

lemma Sound.gap (h : Sound l) (A : Formula) : Sound (.gap A :: l) :=
  (sound_live (l:=.gap A :: l) (m:=l) rfl).mpr h

lemma vals_map {Γ : Seq} (f : ι → κ) (n : Net ι Γ) :
    vals (Forest.map (Tree.rename f) n) = (vals n).map (Val.rename f) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg (List.cons _) (ih n.2)

lemma Sound.tagged (h : Sound l) {f : ι → κ} (i : Function.Injective f) :
    Sound (tag f l) := by
  apply sound_of
  · obtain ⟨p,g,e⟩ := h.build
    rw [live_tag,← vals_pack (live l),← e,← vals_map,build_vals]
    exact ⟨p,f ∘ g,(annotate_rename p g f).symm⟩
  · rw [ends_tag]
    exact h.nd.map (i.prodMap Function.injective_id)

lemma Sound.mix (h : Sound l) (k : Sound m) (d : Disjoint (ends l) (ends m)) :
    Sound (l ++ m) := by
  apply sound_of
  · rw [live_app]; exact h.build.mix k.build
  rw [ends_app]
  exact Multiset.nodup_add.mpr ⟨h.nd,k.nd,d⟩

lemma Sound.ax (a : ℕ) (i : ι) :
    Sound [hit (atom a false i),hit (atom a true i)] := by
  refine sound_of (build_ax a i) ?_
  simp [ends,live,bag,Cell.val]

/-- A singleton is a proof by itself. -/
lemma Sound.one (i : ι) : Sound [hit (truth i)] := by
  refine sound_of (build_one i) ?_
  simp [ends,live,bag,Cell.val]

/-- Falsehood is never hit. -/
lemma bot_gap {x : Cell ι} (e : x.ty = bot) : x = gap bot := by
  rcases x with A|⟨A,t⟩
  · exact congrArg gap e
  · change A = bot at e
    subst A
    exact Empty.elim t

end PWS.LKStar.Units.Structural.Compound
