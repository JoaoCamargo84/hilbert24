import ProofsWithoutSyntax.LKStarMcKinleyFine

/-!
# Colours of wires in the calculation of G8b

A type says which colours the wires of a tree may have. A conjunction has two alternatives,
and each witness follows one of them. If a premise can be coloured for each alternative of the
other premise, then all roots of a result have the types that they had in every colouring.
So the wires of a result remember which witness of a contracted cut formula they met.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Colour

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Hughes (asked asked_app asked_true asked_quiet)
open Perm (Val Addr)
open Compound.Cell

/-- Types of coloured trees. -/
inductive Ty where
  | lit (C : Set ℕ)
  | tens (f g : Bool → Ty)
  | fork (s t : Ty)

/-- The type has the shape of the formula. -/
def Of : Formula → Ty → Prop
  | .lit _ _, .lit _ => True
  | .conj A B, .tens f g => ∀ b, Of A (f b) ∧ Of B (g b)
  | .disj A B, .fork s t => Of A s ∧ Of B t
  | _, _ => False

/-- The tree t has the given type for the colours χ of its wires. -/
def Has {ι : Type} (χ : ι → ℕ) : (A : Formula) → Ty → Tree ι A → Prop
  | .lit _ _, .lit C, t => ∀ i ∈ Expansion.terms t, χ i ∈ C
  | .conj A B, .tens f g, t => ∀ w ∈ Expansion.terms t, ∃ b, Has χ A (f b) w.1 ∧ Has χ B (g b) w.2
  | .disj A _, .fork s _, .left t => Has χ A s t
  | .disj _ B, .fork _ t, .right u => Has χ B t u
  | .disj A B, .fork s t, .both u v => Has χ A s u ∧ Has χ B t v
  | _, _, _ => False

variable {ι κ : Type} {A B : Formula} {τ σ s t : Ty} {f g : Bool → Ty} {χ : ι → ℕ}

/-! ## Trees -/

lemma has_rename {χ : κ → ℕ} (r : ι → κ) {t : Tree ι A} (h : Has (χ ∘ r) A τ t) :
    Has χ A τ (Tree.rename r A t) := by
  induction A generalizing τ with
  | lit =>
    cases τ <;> try exact h.elim
    intro i m
    obtain ⟨j,n,rfl⟩ := Multiset.mem_map.mp m
    exact h j n
  | conj A B i j =>
    cases τ <;> try exact h.elim
    intro w m
    obtain ⟨v,n,rfl⟩ := Multiset.mem_map.mp m
    obtain ⟨b,p,q⟩ := h v n
    exact ⟨b,i p,j q⟩
  | disj A B i j =>
    cases τ <;> cases t <;> try exact h.elim
    · exact i h
    · exact j h
    · exact ⟨i h.1,j h.2⟩

lemma has_glue {u v : Tree ι A} : Has χ A τ (Atomic.glue A u v) ↔ Has χ A τ u ∧ Has χ A τ v := by
  induction A generalizing τ with
  | lit =>
    cases τ <;> try exact ⟨fun h => h.elim,fun h => h.1.elim⟩
    exact ⟨fun h => ⟨fun i m => h i (Multiset.mem_add.mpr (.inl m)),
      fun i m => h i (Multiset.mem_add.mpr (.inr m))⟩,
      fun h i m => (Multiset.mem_add.mp m).elim (h.1 i) (h.2 i)⟩
  | conj A B i j =>
    cases τ <;> try exact ⟨fun h => h.elim,fun h => h.1.elim⟩
    exact ⟨fun h => ⟨fun i m => h i (Multiset.mem_add.mpr (.inl m)),
      fun i m => h i (Multiset.mem_add.mpr (.inr m))⟩,
      fun h i m => (Multiset.mem_add.mp m).elim (h.1 i) (h.2 i)⟩
  | disj A B i j =>
    cases τ with
    | lit | tens => cases u <;> cases v <;> exact ⟨fun h => False.elim h,fun h => False.elim h.1⟩
    | fork s t => cases u <;> cases v <;> simp only [Atomic.glue,Has,i,j] <;> tauto

/-! ## Slots -/

/-- The type of a slot. An empty slot only needs the right shape. -/
structure HasS (χ : ι → ℕ) (τ : Ty) (x : Cell ι) : Prop where
  shape : Of x.ty τ
  has : ∀ v, x = hit v → Has χ v.1 τ v.2

variable {x y z u v : Cell ι} {l m : Row ι}

lemma HasS.empty (h : Of A τ) : HasS χ τ (gap A : Cell ι) := ⟨h,fun _ e => by cases e⟩
lemma HasS.of_hit {v : Val ι} (o : Of v.1 τ) (h : Has χ v.1 τ v.2) : HasS χ τ (hit v) :=
  ⟨o,fun w e => by cases e; exact h⟩

lemma HasS.rename {χ : κ → ℕ} (r : ι → κ) (h : HasS (χ ∘ r) τ x) : HasS χ τ (x.rename r) := by
  cases x with
  | gap => exact .empty h.shape
  | hit v => exact .of_hit h.shape (has_rename r (h.has v rfl))

lemma HasS.par_iff : HasS χ τ (par x y) ↔ ∃ s t, τ = .fork s t ∧ HasS χ s x ∧ HasS χ t y := by
  constructor
  · intro h
    have o := h.shape
    rw [par_ty] at o
    cases τ with
    | lit | tens => exact o.elim
    | fork s t =>
      refine ⟨s,t,rfl,⟨o.1,?_⟩,⟨o.2,?_⟩⟩
      · rintro v rfl
        cases y with
        | gap => exact h.has _ rfl
        | hit w => exact (h.has _ rfl).1
      · rintro w rfl
        cases x with
        | gap => exact h.has _ rfl
        | hit v => exact (h.has _ rfl).2
  · rintro ⟨s,t,rfl,h,k⟩
    refine ⟨by rw [par_ty]; exact ⟨h.shape,k.shape⟩,?_⟩
    intro v e
    cases x <;> cases y <;> cases e
    · exact k.has _ rfl
    · exact h.has _ rfl
    · exact ⟨h.has _ rfl,k.has _ rfl⟩

lemma HasS.add_iff (g : AddCell x y z) : HasS χ τ z ↔ HasS χ τ x ∧ HasS χ τ y := by
  cases g with
  | left => exact ⟨fun h => ⟨.empty h.shape,h⟩,fun h => h.2⟩
  | right => exact ⟨fun h => ⟨h,.empty h.shape⟩,fun h => h.1⟩
  | plus A s t =>
    constructor
    · intro h
      obtain ⟨a,b⟩ := has_glue.mp (h.has _ rfl)
      exact ⟨.of_hit h.shape a,.of_hit h.shape b⟩
    · rintro ⟨h,k⟩
      exact .of_hit h.shape (has_glue.mpr ⟨h.has _ rfl,k.has _ rfl⟩)

lemma HasS.join {a b : Val ι} (h : HasS χ τ (hit (Perm.andVal a b))) :
    ∃ f g, τ = .tens f g ∧ ∃ c, HasS χ (f c) (hit a) ∧ HasS χ (g c) (hit b) := by
  have o := h.shape
  cases τ with
  | lit | fork => exact o.elim
  | tens f g =>
    obtain ⟨c,p,q⟩ := h.has _ rfl (a.2,b.2) (Multiset.mem_singleton_self _)
    exact ⟨f,g,rfl,c,.of_hit (o c).1 p,.of_hit (o c).2 q⟩

lemma HasS.meet {a b : Val ι} {c : Bool} (o : Of (conj a.1 b.1) (.tens f g))
    (h : HasS χ (f c) (hit a)) (k : HasS χ (g c) (hit b)) :
    HasS χ (.tens f g) (hit (Perm.andVal a b)) := by
  refine .of_hit o fun w m => ?_
  cases Multiset.mem_singleton.mp m
  exact ⟨c,h.has _ rfl,k.has _ rfl⟩

lemma HasS.slice {K : Set ι} (h : Slice K x y) : ∀ {τ}, HasS χ τ x → HasS χ τ y := by
  induction h with
  | gap => exact id
  | lit a b i => intro τ k; split_ifs <;> [exact k; exact .empty k.shape]
  | par _ _ i j =>
    intro τ k
    obtain ⟨s,t,rfl,p,q⟩ := HasS.par_iff.mp k
    exact HasS.par_iff.mpr ⟨s,t,rfl,i p,j q⟩
  | @tensor a b c' d h₁ h₂ i j =>
    intro τ k
    obtain ⟨f,g,rfl,c,p,q⟩ := k.join
    refine HasS.meet (c:=c) ?_ (i p) (j q)
    have e₁ : c'.1 = a.1 := h₁.spec.1
    have e₂ : d.1 = b.1 := h₂.spec.1
    rw [e₁,e₂]; exact k.shape
  | drop => exact fun k => .empty k.shape
  | plus a b _ _ i j =>
    intro τ k
    obtain ⟨p,q⟩ := (HasS.add_iff a).mp k
    exact (HasS.add_iff b).mpr ⟨i p,j q⟩

lemma HasS.widen {c : ℕ} {C : Set ℕ} (h : HasS χ (.lit {c}) x) (m : c ∈ C) : HasS χ (.lit C) x := by
  cases x with
  | gap A =>
    have o := h.shape
    cases A <;> [exact .empty trivial; exact o.elim; exact o.elim]
  | hit v =>
    obtain ⟨A,t⟩ := v
    have o := h.shape
    cases A with
    | lit =>
      refine .of_hit trivial fun i k => ?_
      rw [Set.mem_singleton_iff.mp (h.has _ rfl i k)]; exact m
    | conj | disj => exact o.elim

/-! ## Rows -/

/-- Every type that x has for all colourings in F, y has for χ. -/
def Keep (F : Set (ι → ℕ)) (χ : κ → ℕ) (x : Cell ι) (y : Cell κ) : Prop :=
  y.ty = x.ty ∧ ∀ τ, (∀ ψ ∈ F, HasS ψ τ x) → HasS χ τ y

abbrev Keeps (F : Set (ι → ℕ)) (χ : κ → ℕ) : Row ι → Row κ → Prop := List.Forall₂ (Keep F χ)

lemma keeps_self {F : Set (ι → ℕ)} (h : χ ∈ F) (l : Row ι) : Keeps F χ l l :=
  List.forall₂_same.mpr fun _ _ => ⟨rfl,fun _ k => k χ h⟩

lemma keeps_blanks {F : Set (ι → ℕ)} (n : F.Nonempty) (l : Row ι) (χ : κ → ℕ) :
    Keeps F χ l (blanks (ctx l)) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons ⟨rfl,fun τ k => .empty (k _ n.choose_spec).shape⟩ ih

lemma keeps_trans {μ : Type} {F : Set (ι → ℕ)} {G : Set (κ → ℕ)} {ψ : μ → ℕ} {l : Row ι} {m : Row κ}
    {k : Row μ} (h : ∀ χ ∈ G, Keeps F χ l m) (n : G.Nonempty) (g : Keeps G ψ m k) :
    Keeps F ψ l k := by
  induction g generalizing l with
  | nil => cases h _ n.choose_spec; exact .nil
  | @cons y z m k p _ ih =>
    cases l with
    | nil => cases h _ n.choose_spec
    | cons x l =>
      have h' (χ) (c : χ ∈ G) := List.forall₂_cons.mp (h χ c)
      exact .cons ⟨p.1.trans (h' _ n.choose_spec).1.1,fun τ q => p.2 τ fun χ c => (h' χ c).1.2 τ q⟩ (ih fun χ c => (h' χ c).2)

lemma keeps_step {μ : Type} {F : Set (ι → ℕ)} {χ : κ → ℕ} {ψ : μ → ℕ} {l : Row ι} {m : Row κ}
    {k : Row μ} (h : Keeps F χ l m) (g : Keeps {χ} ψ m k) : Keeps F ψ l k :=
  keeps_trans (G:={χ}) (fun _ c => c ▸ h) ⟨χ,rfl⟩ g

lemma keeps_tag {χ : κ → ℕ} {ψ : ι → ℕ} (r : ι → κ) (e : χ ∘ r = ψ) (l : Row ι) :
    Keeps {ψ} χ l (tag r l) := by
  subst e
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons ⟨ty_rename r x,fun τ k => (k _ rfl).rename r⟩ ih

lemma keeps_slices {K : Set ι} (h : Slices K l m) (χ : ι → ℕ) : Keeps {χ} χ l m :=
  List.Forall₂.imp (fun _ _ s => ⟨s.spec.1,fun _ k => (k χ rfl).slice s⟩) h

lemma keeps_fold {F : Set (ι → ℕ)} {χ : κ → ℕ} {l : Row ι} {d e k : Row κ} (h : Keeps F χ l d)
    (g : Keeps F χ l e) (a : Fold d e k) : Keeps F χ l k := by
  induction a generalizing l with
  | nil => exact h
  | cons a _ ih =>
    cases h with
    | cons p h =>
    cases g with
    | cons q g => exact .cons ⟨a.types.2.trans p.1,fun τ k => (HasS.add_iff a).mpr ⟨p.2 τ k,q.2 τ k⟩⟩ (ih h g)

lemma keeps_parts {F : Set (ι → ℕ)} {χ : κ → ℕ} {l m : Row ι} {p q : Row κ}
    (h : Keeps F χ (l ++ m) (p ++ q)) (e : p.length = l.length) : Keeps F χ l p ∧ Keeps F χ m q := by
  induction l generalizing p with
  | nil => cases p <;> [exact ⟨.nil,h⟩; cases e]
  | cons x l ih =>
    cases p with
    | nil => cases e
    | cons y p =>
      cases h with
      | cons a h =>
      obtain ⟨i,j⟩ := ih h (Nat.succ.inj e)
      exact ⟨.cons a i,j⟩

/-- The colours of a disjoint union of two nets. -/
def mixed (χ ψ : ℕ → ℕ) (i : ℕ) : ℕ := if i % 2 = 0 then χ (i / 2) else ψ (i / 2)

lemma mixed_even (χ ψ : ℕ → ℕ) : mixed χ ψ ∘ even = χ := by
  funext i; simp [mixed,even]
lemma mixed_odd (χ ψ : ℕ → ℕ) : mixed χ ψ ∘ odd = ψ := by
  funext i
  have a : (2 * i + 1) % 2 = 1 := by omega
  have b : (2 * i + 1) / 2 = i := by omega
  simp [mixed,odd,a,b]

/-! ## Cuts -/

/-- The two premises of a cut have colourings for all types in P and in Q. Then a result has a
colouring that keeps the types of both contexts. -/
def Cuts (R : Compound.Cut) (P Q : Set Ty) : Prop := ∀ ⦃x l y m p q⦄, R x l y m p q →
  y.ty = x.ty.dual → ∀ F G : Set (ℕ → ℕ), (∀ s ∈ P, ∃ χ ∈ F, HasS χ s x) → (∀ s ∈ Q, ∃ χ ∈ G, HasS χ s y) →
    ∃ χ, Keeps F χ l p ∧ Keeps G χ m q

variable {R : Compound.Cut} {P Q : Set Ty}

lemma run_swap {n : ℕ} {x y : Slot} {l m p q : Rows} (h : run forest n x l y m p q) :
    run forest n y m x l q p := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    cases h with
    | erase g => cases g <;> exact .erase (by constructor)
    | left a b g => exact .right b a g
    | right a b g => exact .left b a g

lemma cuts_swap (h : ∀ n, Cuts (run forest n) P Q) (n : ℕ) : Cuts (run forest n) Q P := by
  intro x l y m p q r e F G a b
  obtain ⟨χ,i,j⟩ := h n (run_swap r) (turn e) G F b a
  exact ⟨χ,j,i⟩

/-- Both cuts of a principal step, in one order. -/
lemma chain_keeps {x y u v : Slot} {l m f p q c : Rows} (h : Chain R x l y m u v f p q c)
    {s t : Ty} {E₁ E₂ : Set Ty} (n₂ : E₂.Nonempty) (h₁ : Cuts R {s} E₁) (h₂ : Cuts R {t} E₂)
    (ex : u.ty = x.ty.dual)
    (ey : v.ty = y.ty.dual) {χ ψ : ℕ → ℕ} (hx : HasS χ s x) (hy : HasS ψ t y) {G : Set (ℕ → ℕ)}
    (hz : ∀ a ∈ E₁, ∀ b ∈ E₂, ∃ φ ∈ G, HasS φ a u ∧ HasS φ b v) :
    ∃ φ, Keeps {χ} φ l p ∧ Keeps {ψ} φ m q ∧ Keeps G φ f c := by
  obtain ⟨a,w,b,r₁,r₂,hp⟩ := h
  let V : Set (ℕ → ℕ) := {φ | (w.ty = v.ty ∧ ∃ e ∈ E₂, HasS φ e w) ∧ Keeps {χ} φ l a ∧ Keeps G φ f b}
  have fam : ∀ e ∈ E₂, ∃ φ ∈ V, HasS φ e w := by
    intro e he
    obtain ⟨φ,i,j⟩ := h₁ r₁ ex {χ} {φ | φ ∈ G ∧ HasS φ e v}
      (fun _ m => ⟨χ,rfl,Set.mem_singleton_iff.mp m ▸ hx⟩) (fun c m => by
        obtain ⟨φ,mφ,p,q⟩ := hz c m e he
        exact ⟨φ,⟨mφ,q⟩,p⟩)
    obtain ⟨j₁,j₂⟩ := List.forall₂_cons.mp j
    have hw := j₁.2 e fun ψ m => m.2
    exact ⟨φ,⟨⟨j₁.1,e,he,hw⟩,i,j₂.imp fun _ _ k => ⟨k.1,fun τ t => k.2 τ fun ψ m => t ψ m.1⟩⟩,hw⟩
  have ne : V.Nonempty := let ⟨φ,m,_⟩ := fam _ n₂.choose_spec; ⟨φ,m⟩
  obtain ⟨φ,i,j⟩ := h₂ r₂ (ne.choose_spec.1.1.trans ey) {ψ} V (fun _ m => ⟨ψ,rfl,Set.mem_singleton_iff.mp m ▸ hy⟩) fam
  obtain ⟨j₁,j₂⟩ := keeps_parts j ((len_eq hp).trans ne.choose_spec.2.1.length_eq)
  exact ⟨φ,keeps_trans (G:=V) (fun _ m => m.2.1) ne j₁,i,keeps_trans (G:=V) (fun _ m => m.2.2) ne j₂⟩

variable {F : Set (ℕ → ℕ)}

/-- Colours along the traversal of the receiving net. The slots with a request have the type σ,
and F colours the other premise for every alternative of σ. -/
theorem sweep_keeps {z : Slot} {f l d : Rows} {w : Marks} (h : Sweep forest R A z f w l d)
    (ne : F.Nonempty) (zt : z.ty = A.dual)
    (plug : ∀ C, σ = .lit C → ∀ c ∈ C, ∃ φ ∈ F, HasS φ (.lit {c}) z)
    (main : ∀ f g, σ = .tens f g → ∀ b, ∃ E₁ E₂ : Set Ty, E₁.Nonempty ∧ E₂.Nonempty ∧
      Cuts R {f b} E₁ ∧ Cuts R {g b} E₂ ∧ ∀ a ∈ E₁, ∀ e ∈ E₂, ∃ φ ∈ F, HasS φ (.fork a e) z)
    {χ : ℕ → ℕ} (n : ∀ x ∈ asked w, HasS χ σ x) :
    ∃ φ, Keeps {χ} φ (stay w) l ∧ Keeps F φ f d := by
  have point {a i : ℕ} {s : Bool} (e : lit a s = A) (k : HasS χ σ (hit (atom a s i))) :
      ∃ φ, Keep {χ} φ (hit (atom a (!s) i)) z ∧ Keeps F φ f f := by
    have o := k.shape
    cases σ with
    | tens | fork => exact o.elim
    | lit C =>
      obtain ⟨φ,m,p⟩ := plug C rfl (χ i) (k.has _ rfl i (Multiset.mem_singleton_self i))
      refine ⟨φ,⟨by rw [zt,← e]; rfl,fun τ t => ?_⟩,keeps_self m f⟩
      have t := t χ rfl
      have o := t.shape
      cases τ with
      | tens | fork => exact o.elim
      | lit D => exact p.widen (t.has _ rfl i (Multiset.mem_singleton_self i))
  induction h with
  | ax a i => exact ⟨χ,keeps_self rfl _,keeps_blanks ne _ _⟩
  | @plugL a i e =>
    obtain ⟨φ,p,q⟩ := point e (n _ (List.mem_cons_self ..))
    exact ⟨φ,.cons p .nil,q⟩
  | @plugR a i e =>
    obtain ⟨φ,p,q⟩ := point e (n _ (List.mem_cons_self ..))
    exact ⟨φ,.cons p .nil,q⟩
  | perm r _ ih =>
    obtain ⟨φ,p,q⟩ := ih fun x m => n x ((route_marks r).mem_iff.mp m)
    exact ⟨φ,route_rel r p,q⟩
  | gap B _ ih =>
    obtain ⟨φ,p,q⟩ := ih n
    exact ⟨φ,.cons ⟨rfl,fun τ t => .empty (t χ rfl).shape⟩ p,q⟩
  | par _ ih =>
    obtain ⟨φ,p,q⟩ := ih n
    cases p with | cons i p =>
    cases p with | cons j p =>
    refine ⟨φ,.cons ⟨(par_ty _ _).trans ((congrArg₂ disj i.1 j.1).trans (par_ty _ _).symm),fun τ t => ?_⟩ p,q⟩
    obtain ⟨s,t',rfl,a,b⟩ := HasS.par_iff.mp (t χ rfl)
    exact HasS.par_iff.mpr ⟨s,t',rfl,i.2 s fun _ m => m ▸ a,j.2 t' fun _ m => m ▸ b⟩
  | sum g g' _ ih =>
    obtain ⟨φ,p,q⟩ := ih n
    cases p with | cons i p =>
    cases p with | cons j p =>
    refine ⟨φ,.cons ⟨g'.types.2.trans (i.1.trans g.types.2.symm),fun τ t => ?_⟩ p,q⟩
    obtain ⟨a,b⟩ := (HasS.add_iff g).mp (t χ rfl)
    exact (HasS.add_iff g').mpr ⟨i.2 τ fun _ m => m ▸ a,j.2 τ fun _ m => m ▸ b⟩
  | split g _ ih =>
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    obtain ⟨a,b⟩ := (HasS.add_iff g).mp n₀
    exact ih (List.forall_mem_cons.mpr ⟨a,List.forall_mem_cons.mpr ⟨b,n⟩⟩)
  | mix _ _ g i j =>
    rw [asked_app] at n
    obtain ⟨φ,p,q⟩ := i fun v m => n v (List.mem_append_left _ m)
    obtain ⟨ψ,p',q'⟩ := j fun v m => n v (List.mem_append_right _ m)
    obtain ⟨rfl,G⟩ := g
    have e (l) := keeps_tag even (mixed_even φ ψ) l
    have o (l) := keeps_tag odd (mixed_odd φ ψ) l
    refine ⟨mixed φ ψ,?_,keeps_fold (keeps_step q (e _)) (keeps_step q' (o _)) G⟩
    rw [stay_app]
    exact List.rel_append (keeps_step p (e _)) (keeps_step p' (o _))
  | @tensor a b x y u w t l m d e' p k _ _ g i j =>
    change ∀ v ∈ asked (w ++ t), _ at n
    rw [asked_app] at n
    obtain ⟨φ,p,q⟩ := i fun v m => n v (List.mem_append_left _ m)
    obtain ⟨ψ,p',q'⟩ := j fun v m => n v (List.mem_append_right _ m)
    cases p with | cons r p =>
    cases p' with | cons r' p' =>
    obtain ⟨c₁,c₂,c₃,c₄,s,h₁,h₂,h₃,h₄,rfl,G⟩ := g
    have e (l) := keeps_tag even (mixed_even φ ψ) l
    have o (l) := keeps_tag odd (mixed_odd φ ψ) l
    have cut {f : ℕ → ℕ} {l d a b : Rows} (h : ctx a = ctx l) :
        a.length = (tag f l).length := len_eq (h.trans (ctx_tag f).symm)
    have both : Keeps {mixed φ ψ} (mixed φ ψ) (tag even l ++ tag even d) (c₁ ++ c₂) ∧
        Keeps {mixed φ ψ} (mixed φ ψ) (tag odd m ++ tag odd e') (c₃ ++ c₄) ∧
        Keep {χ} (mixed φ ψ) (hit (Perm.andVal a b)) u := by
      have len : (c₁ ++ c₂).length = (tag even l ++ tag even d).length := by
        rw [List.length_append,List.length_append,cut (d:=[]) (b:=[]) h₁,cut (d:=[]) (b:=[]) h₂]
      have tx (τ) (t : HasS χ τ (hit a)) : HasS (mixed φ ψ) τ (x.rename even) :=
        ((r.2 τ fun _ m => m ▸ t : HasS φ τ x) |> fun k => HasS.rename even (by rwa [mixed_even]))
      have ty (τ) (t : HasS χ τ (hit b)) : HasS (mixed φ ψ) τ (y.rename odd) :=
        ((r'.2 τ fun _ m => m ▸ t : HasS ψ τ y) |> fun k => HasS.rename odd (by rwa [mixed_odd]))
      have ex : (x.rename even).ty = a.1 := (ty_rename _ _).trans r.1
      have ey : (y.rename odd).ty = b.1 := (ty_rename _ _).trans r'.1
      generalize x.rename even = x' at s tx ex
      generalize y.rename odd = y' at s ty ey
      generalize hr : c₁ ++ c₂ ++ (c₃ ++ c₄) = v at s
      cases s with
      | join a' b' =>
        obtain ⟨i,j⟩ := List.append_inj hr len
        refine ⟨i ▸ keeps_self rfl _,j ▸ keeps_self rfl _,congrArg₂ conj ex ey,fun τ t => ?_⟩
        have t := t χ rfl
        obtain ⟨f,g,rfl,c,h,k⟩ := t.join
        refine HasS.meet (c:=c) ?_ (tx _ h) (ty _ k)
        rw [show a'.1 = a.1 from ex,show b'.1 = b.1 from ey]; exact t.shape
      | left A' s =>
        obtain ⟨i,j⟩ := List.append_inj hr len
        refine ⟨i ▸ keeps_self rfl _,j ▸ keeps_slices s _,congrArg₂ conj ex ey,fun τ t => ?_⟩
        have o : Of (conj a.1 b.1) τ := (t χ rfl).shape
        exact .empty (by rw [← ex,← ey] at o; exact o)
      | right B' s =>
        obtain ⟨i,j⟩ := List.append_inj hr (len.trans (s.length_eq))
        refine ⟨i ▸ keeps_slices s _,j ▸ keeps_self rfl _,congrArg₂ conj ex ey,fun τ t => ?_⟩
        have o : Of (conj a.1 b.1) τ := (t χ rfl).shape
        exact .empty (by rw [← ex,← ey] at o; exact o)
    obtain ⟨b₁,b₂,b₃⟩ := both
    obtain ⟨k₁,k₂⟩ := keeps_parts b₁ (cut (d:=[]) (b:=[]) h₁)
    obtain ⟨k₃,k₄⟩ := keeps_parts b₂ (cut (d:=[]) (b:=[]) h₃)
    refine ⟨mixed φ ψ,.cons b₃ ?_,
      keeps_fold (keeps_step (keeps_step q (e _)) k₂) (keeps_step (keeps_step q' (o _)) k₄) G⟩
    change Keeps {χ} _ (stay (w ++ t)) _
    rw [stay_app]
    exact List.rel_append (keeps_step (keeps_step p (e _)) k₁) (keeps_step (keeps_step p' (o _)) k₃)
  | @fire a b x y w t l m d e p k eq _ _ g i j =>
    change ∀ v ∈ hit (Perm.andVal a b) :: asked (w ++ t), _ at n
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    rw [asked_app] at n
    obtain ⟨φ,p,q⟩ := i fun v m => n v (List.mem_append_left _ m)
    obtain ⟨ψ,p',q'⟩ := j fun v m => n v (List.mem_append_right _ m)
    cases p with | cons r p =>
    cases p' with | cons r' p' =>
    obtain ⟨f₁,g₁,rfl,c,ha,hb⟩ := n₀.join
    obtain ⟨E₁,E₂,n₁,n₂,C₁,C₂,fam⟩ := main f₁ g₁ rfl c
    have hx := r.2 _ fun _ m => m ▸ ha
    have hy := r'.2 _ fun _ m => m ▸ hb
    obtain ⟨u,v,p₁,q₁,a₁,b₁,c₁,g₂,rfl,O,hp,hq,rfl,G₁,G₂⟩ := g
    rw [par_ty,← eq] at zt
    obtain ⟨zu,zv⟩ := disj.inj zt
    have eu : u.ty = x.ty.dual := zu.trans (congrArg _ r.1.symm)
    have ev : v.ty = y.ty.dual := zv.trans (congrArg _ r'.1.symm)
    have fam' : ∀ a ∈ E₁, ∀ b ∈ E₂, ∃ φ ∈ F, HasS φ a u ∧ HasS φ b v := fun a ma b mb => by
      obtain ⟨φ,m,t⟩ := fam a ma b mb
      obtain ⟨_,_,e,s,t⟩ := HasS.par_iff.mp t
      cases e
      exact ⟨φ,m,s,t⟩
    obtain ⟨ω,k₁,k₂,k₃⟩ : ∃ ω, Keeps {φ} ω (l ++ d) (p₁ ++ a₁) ∧ Keeps {ψ} ω (m ++ e) (q₁ ++ b₁) ∧
        Keeps F ω _ c₁ := by
      rcases O with O|O
      · exact chain_keeps O n₂ C₁ C₂ eu ev hx hy fam'
      · obtain ⟨ω,i,j,k⟩ := chain_keeps O n₁ C₂ C₁ ev eu hy hx fun a ma b mb => by
          obtain ⟨φ,m,s,t⟩ := fam' b mb a ma
          exact ⟨φ,m,t,s⟩
        exact ⟨ω,j,i,k⟩
    obtain ⟨i₁,i₂⟩ := keeps_parts k₁ (len_eq hp)
    obtain ⟨j₁,j₂⟩ := keeps_parts k₂ (len_eq hq)
    refine ⟨ω,?_,keeps_fold (keeps_fold (keeps_step q i₂) (keeps_step q' j₂) G₁) k₃ G₂⟩
    change Keeps {χ} _ (stay (w ++ t)) _
    rw [stay_app]
    exact List.rel_append (keeps_step p i₁) (keeps_step p' j₁)

/-! ## The cuts of one premise with a conjunction -/

lemma keeps_mono {F G : Set (ℕ → ℕ)} {χ : ℕ → ℕ} {l m : Rows} (s : F ⊆ G) (h : Keeps F χ l m) :
    Keeps G χ l m := h.imp fun _ _ k => ⟨k.1,fun τ t => k.2 τ fun ψ m => t ψ (s m)⟩

lemma family {P : Set Ty} {F : Set (ℕ → ℕ)} {x : Slot} (n : P.Nonempty)
    (h : ∀ s ∈ P, ∃ χ ∈ F, HasS χ s x) : F.Nonempty :=
  let ⟨χ,m,_⟩ := h _ n.choose_spec; ⟨χ,m⟩

lemma erase_keeps {x y : Slot} {l m p q : Rows} (h : Erase x l y m p q) {F G : Set (ℕ → ℕ)}
    (n : F.Nonempty) (k : G.Nonempty) : ∃ χ, Keeps F χ l p ∧ Keeps G χ m q := by
  cases h with
  | left => exact ⟨n.choose,keeps_self n.choose_spec _,keeps_blanks k _ _⟩
  | right => exact ⟨k.choose,keeps_blanks n _ _,keeps_self k.choose_spec _⟩

/-- A cut on a conjunction. For each alternative both parts have families of types that can be
cut, and Q contains all their combinations. -/
theorem cuts_conj {f g : Bool → Ty} (hP : Ty.tens f g ∈ P) (H : ∀ b, ∃ E₁ E₂ : Set Ty,
    E₁.Nonempty ∧ E₂.Nonempty ∧ (∀ n, Cuts (run forest n) {f b} E₁) ∧
      (∀ n, Cuts (run forest n) {g b} E₂) ∧ ∀ a ∈ E₁, ∀ e ∈ E₂, Ty.fork a e ∈ Q) (n : ℕ) :
    Cuts (run forest n) P Q := by
  intro x l y m p q r e F G hx hy
  obtain ⟨a,b,hab⟩ : ∃ a b, Ty.fork a b ∈ Q := by
    obtain ⟨E₁,E₂,n₁,n₂,_,_,k⟩ := H true
    exact ⟨_,_,k _ n₁.choose_spec _ n₂.choose_spec⟩
  have ne := family ⟨_,hab⟩ hy
  cases n with
  | zero => exact r.elim
  | succ n =>
  cases r with
  | erase g => exact erase_keeps g (family ⟨_,hP⟩ hx) ne
  | right _ _ s =>
    exfalso
    obtain ⟨φ,_,t⟩ := hy _ hab
    have o := t.shape
    have p := s.1
    cases h : y.ty <;> rw [h] at o p <;> [exact o; exact o; exact p]
  | left _ _ s =>
    obtain ⟨χ,mχ,t⟩ := hx _ hP
    obtain ⟨φ,i,j⟩ := sweep_keeps (σ:=.tens f g) s.2 ne e (fun C h => by cases h) (fun f' g' h b => by
      cases h
      obtain ⟨E₁,E₂,n₁,n₂,c₁,c₂,k⟩ := H b
      exact ⟨E₁,E₂,n₁,n₂,c₁ n,c₂ n,fun a ha e he => hy _ (k a ha e he)⟩) (marks_start t)
    rw [stay_true,stay_quiet] at i
    exact ⟨φ,keeps_mono (Set.singleton_subset_iff.mpr mχ) i,j⟩

/-- A cut on a literal of one colour. -/
theorem cuts_lit (c n : ℕ) : Cuts (run forest n) {.lit {c}} {.lit {c}} := by
  have go {R : Compound.Cut} {x y : Slot} {l m p q : Rows} (s : Receive forest R x l y m p q)
      (e : y.ty = x.ty.dual) {F G : Set (ℕ → ℕ)} (hx : ∀ s ∈ ({.lit {c}} : Set Ty), ∃ χ ∈ F, HasS χ s x)
      (hy : ∀ s ∈ ({.lit {c}} : Set Ty), ∃ χ ∈ G, HasS χ s y) :
      ∃ χ, Keeps F χ l p ∧ Keeps G χ m q := by
    obtain ⟨χ,mχ,t⟩ := hx _ rfl
    obtain ⟨φ,i,j⟩ := sweep_keeps (σ:=.lit {c}) s.2 (family ⟨_,rfl⟩ hy) e (fun C h d hd => by
      cases h
      cases Set.mem_singleton_iff.mp hd
      exact hy _ rfl) (fun f' g' h => by cases h) (marks_start t)
    rw [stay_true,stay_quiet] at i
    exact ⟨φ,keeps_mono (Set.singleton_subset_iff.mpr mχ) i,j⟩
  intro x l y m p q r e F G hx hy
  cases n with
  | zero => exact r.elim
  | succ n =>
  cases r with
  | erase g => exact erase_keeps g (family ⟨_,rfl⟩ hx) (family ⟨_,rfl⟩ hy)
  | left _ _ s => exact go s e hx hy
  | right _ _ s =>
    obtain ⟨χ,i,j⟩ := go s (turn e) hy hx
    exact ⟨χ,j,i⟩

end PWS.LKStar.McKinley.Colour
