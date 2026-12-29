import ProofsWithoutSyntax.LKStarUnitECompoundCalculate

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## Graph operations on a chart of typed fragments

A slot names a signed fragment by its type and drawing. Decode the result
of an operation by these two fields alone. The extension on malformed
fragments with duplicate signed vertices keeps the operations total on
raw trees. On a simple signed drawing the extension is never needed. -/

open Cell
variable {x y z : Slot} {A : Formula} {g : Graph ℕ} {l m p : Rows} {K : Set ℕ}

def Chart (A : Formula) (g : Graph ℕ) (x : Slot) := x.ty = A ∧ x.draw = g

lemma Chart.unique (n : g.support.Nodup) (a : Chart A g x) (b : Chart A g y) : x = y := by
  obtain ⟨e,rfl⟩ := a
  obtain ⟨f,h⟩ := b
  subst A
  rcases x with A|⟨A,s⟩ <;> rcases y with B|⟨B,t⟩ <;> change B = A at f <;> subst B
  · rfl
  · exact (inactive_empty (h ▸ (show (hit ⟨A,t⟩).draw.Active from extract_nonempty _ _))).elim
  · exact (inactive_empty (h.symm ▸ (show (hit ⟨A,s⟩).draw.Active from extract_nonempty _ _))).elim
  · rw [extract_injective A (s:=s) (t:=t) n h.symm]

def read (A : Formula) (g : Graph ℕ) (ext : Slot) : Slot :=
  if h : g.support.Nodup ∧ ∃ x, Chart A g x then h.2.choose else ext

lemma read_chart (n : g.support.Nodup) (a : Chart A g x) (ext : Slot) : read A g ext = x := by
  rw [read,dite_eq_left ⟨n,x,a⟩]
  exact Chart.unique n (Exists.choose_spec _) a

lemma read_self (a : Chart A g x) : read A g x = x := by
  unfold read
  split
  · rename_i h; exact Chart.unique h.1 h.2.choose_spec a
  · rfl

def pointG (a : ℕ) (s : Bool) (i : ℕ) :=
  read (lit a s) (point i s) (hit (atom a s i))

def oneG (i : ℕ) := read top (point i false) (hit (truth i))

def parG (x y : Slot) :=
  read (disj x.ty y.ty) (fork false x.draw y.draw) (par x y)

def tensorG (a b : Val ℕ) :=
  read (conj a.1 b.1) (fork true (graph a) (graph b)) (hit (Perm.andVal a b))

def markG (f : ℕ → ℕ) (x : Slot) :=
  read x.ty (x.draw.rename f) (x.rename f)

def tagG (f : ℕ → ℕ) (l : Rows) := l.map (markG f)

lemma pointG_eq : pointG = fun a s i => hit (atom a s i) := by
  funext a s i; exact read_self ⟨rfl,by simp [Cell.draw,graph_atom]⟩

lemma oneG_eq : oneG = fun i => hit (truth i) := by
  funext i
  exact read_self ⟨rfl,by simp only [Cell.draw,graph,truth,extract,Expansion.one,collect_one]⟩

lemma parG_eq : parG = par := by funext x y; exact read_self ⟨par_ty x y,par_draw x y⟩
lemma tensorG_eq : tensorG = fun a b => hit (Perm.andVal a b) := by
  funext a b; exact read_self ⟨rfl,graph_and a b⟩

lemma tagG_eq : tagG = tag := by
  have e : markG = fun f x => x.rename f := by
    funext f x; exact read_self ⟨ty_rename f x,rename_draw x f⟩
  unfold tagG; rw [e]; rfl

def mergeG (x y z : Slot) := x.ty = y.ty ∧ Chart x.ty (merge x.draw y.draw) z ∧
  (¬ (merge x.draw y.draw).support.Nodup → AddCell x y z)

theorem mergeG_eq : mergeG = AddCell := by
  funext x y z; apply propext
  constructor
  · rintro ⟨e,t,k⟩
    by_cases n : (merge x.draw y.draw).support.Nodup
    · obtain ⟨v,h⟩ := AddCell.exists e
      have u : v = z := Chart.unique n ⟨h.types.2,h.draw⟩ t
      exact u ▸ h
    exact k n
  · intro h; exact ⟨h.types.1,⟨h.types.2,h.draw⟩,fun _ => h⟩

inductive FoldG : Rows → Rows → Rows → Prop
  | nil : FoldG [] [] []
  | cons {x y z : Slot} {l m p : Rows} : mergeG x y z → FoldG l m p → FoldG (x::l) (y::m) (z::p)

theorem foldG_eq : FoldG = Fold := by
  funext l m p; apply propext
  constructor <;> intro h <;> induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (by rw [mergeG_eq] at *; assumption) ih

def induced (K : Set ℕ) (x y : Slot) := Chart x.ty (keep K x.draw) y ∧
  (¬ (keep K x.draw).support.Nodup → Slice K x y)

def pruneG (x : Slot) (l m : Rows) := List.Forall₂ (induced (survivor x l)) l m

lemma from_induced (s : List.Forall₂ (induced K) l m) (a : ∀ v ∈ l, Balanced K v) :
    Slices K l m := by
  induction s with
  | nil => exact .nil
  | @cons x y l m h _ ih =>
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp a
    refine .cons ?_ (ih c)
    by_cases n : (keep K x.draw).support.Nodup
    · obtain ⟨_,t⟩ := slices_exist (l:=[x]) (K:=K) (by simpa using b)
      cases t with
      | cons g _ =>
        have e := Chart.unique n (x:=_) (y:=y) g.spec h.1
        exact e ▸ g
    exact h.2 n

lemma to_induced (s : Slices K l m) : List.Forall₂ (induced K) l m := by
  induction s with
  | nil => exact .nil
  | cons e _ ih => exact .cons ⟨e.spec,fun _ => e⟩ ih

theorem pruneG_eq : pruneG = Prune := by
  funext x l m; apply propext
  exact ⟨fun s => from_induced s (survivor_greatest x l).1.2,to_induced⟩

end PWS.LKStar.Units.Structural.Compound
