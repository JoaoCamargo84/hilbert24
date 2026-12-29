import ProofsWithoutSyntax.LKStarMcKinleySweep

/-!
# Colours of links under G8b

A kind says which colours the links at each leaf of a formula may have, and which combinations
the witnesses of a conjunction may use. The calculation of G8b respects kinds. If the port of X
has a kind and the port of Y has the dual kind for every combination that occurs in X, then the
context of the result has the kinds of the two contexts. So a copy of the context of Y cannot mix
links that belong to different witnesses of X.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Hughes (asked asked_app asked_true asked_quiet)
open Perm (Val Addr)
open Compound.Cell

/-- The allowed colours, and the allowed pairs of kinds for the witnesses of a conjunction. -/
inductive Kind : Formula → Type
  | lit {a : ℕ} {s : Bool} (C : Set ℕ) : Kind (lit a s)
  | conj {A B : Formula} {n : ℕ} (f : Fin n → Kind A) (g : Fin n → Kind B) : Kind (conj A B)
  | disj {A B : Formula} (a : Kind A) (b : Kind B) : Kind (disj A B)

/-- The tree has the kind when the links have the colours χ. -/
def Kind.On (χ : ℕ → ℕ) : {A : Formula} → Kind A → Tree ℕ A → Prop
  | _, .lit C, t => ∀ i ∈ Expansion.terms t, χ i ∈ C
  | _, .conj f g, t => ∀ w ∈ Expansion.terms t, ∃ j, (f j).On χ w.1 ∧ (g j).On χ w.2
  | _, .disj a _, .left t => a.On χ t
  | _, .disj _ b, .right t => b.On χ t
  | _, .disj a b, .both s t => a.On χ s ∧ b.On χ t

abbrev Kinds := Σ A, Kind A

variable {A B : Formula} {χ ξ : ℕ → ℕ} {x y z u v : Slot} {l m p q d e f k : Rows} {w t : Marks}
  {R : Compound.Cut} {τ σ : Kinds} {θ ψ φ : List Kinds}

inductive Sees (χ : ℕ → ℕ) : Kinds → Slot → Prop
  | gap {A : Formula} (a : Kind A) : Sees χ ⟨A,a⟩ (gap A)
  | hit {A : Formula} {a : Kind A} {t : Tree ℕ A} : a.On χ t → Sees χ ⟨A,a⟩ (hit ⟨A,t⟩)

lemma Sees.ty (h : Sees χ τ x) : x.ty = τ.1 := by cases h <;> rfl

lemma sees_gap : Sees χ τ (gap τ.1) := .gap _

lemma sees_hit {a : Kind A} {t : Tree ℕ A} : Sees χ ⟨A,a⟩ (hit ⟨A,t⟩) ↔ a.On χ t :=
  ⟨fun h => by cases h; assumption,.hit⟩

lemma on_glue (a : Kind A) (s t : Tree ℕ A) : a.On χ (Atomic.glue A s t) ↔ a.On χ s ∧ a.On χ t := by
  induction a with
  | lit C =>
    change (∀ i ∈ Expansion.terms s + Expansion.terms t, _) ↔ _
    simp only [Multiset.mem_add,or_imp,forall_and]; rfl
  | conj f g =>
    change (∀ i ∈ Expansion.terms s + Expansion.terms t, _) ↔ _
    simp only [Multiset.mem_add,or_imp,forall_and]; rfl
  | disj a b ih ik =>
    rcases s with s|s|⟨s,s'⟩ <;> rcases t with t|t|⟨t,t'⟩ <;>
      simp only [Atomic.glue,Kind.On,ih,ik] <;> tauto

lemma on_rename (g : ℕ → ℕ) (a : Kind A) (t : Tree ℕ A) :
    a.On χ (Tree.rename g A t) ↔ a.On (χ ∘ g) t := by
  induction a with
  | lit C =>
    change (∀ i ∈ (Expansion.terms t).map g, _) ↔ _
    simp only [Multiset.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]; rfl
  | conj a b ih ik =>
    change (∀ i ∈ (Expansion.terms t).map _, _) ↔ _
    simp only [Multiset.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun w _ => exists_congr fun j => and_congr (ih j _) (ik j _)
  | disj a b ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact ih t
    · exact ik t
    · exact and_congr (ih s) (ik t)

lemma sees_add (h : AddCell x y z) : Sees χ τ z ↔ Sees χ τ x ∧ Sees χ τ y := by
  cases h with
  | left y => exact ⟨fun h => ⟨h.ty ▸ sees_gap,h⟩,And.right⟩
  | right x => exact ⟨fun h => ⟨h,h.ty ▸ sees_gap⟩,And.left⟩
  | plus A s t =>
    constructor
    · intro h; cases h with | hit h => exact ((on_glue _ _ _).mp h).imp .hit .hit
    · rintro ⟨h,k⟩
      cases h with | hit h => cases k with | hit k => exact .hit ((on_glue _ _ _).mpr ⟨h,k⟩)

lemma sees_rename (g : ℕ → ℕ) : Sees χ τ (x.rename g) ↔ Sees (χ ∘ g) τ x := by
  cases x with
  | gap => constructor <;> (intro h; cases h; exact .gap _)
  | hit v =>
    obtain ⟨A,t⟩ := v
    constructor
    · intro h; cases h with | hit h => exact .hit ((on_rename g _ _).mp h)
    · intro h; cases h with | hit h => exact .hit ((on_rename g _ _).mpr h)

lemma sees_par {a : Kind A} {b : Kind B} : Sees χ ⟨disj A B,.disj a b⟩ (par x y) ↔
    Sees χ ⟨A,a⟩ x ∧ Sees χ ⟨B,b⟩ y := by
  constructor
  · rcases x with X|⟨X,s⟩ <;> rcases y with Y|⟨Y,t⟩ <;> intro h
    · cases h; exact ⟨.gap _,.gap _⟩
    · cases h with | hit h => exact ⟨.gap _,.hit h⟩
    · cases h with | hit h => exact ⟨.hit h,.gap _⟩
    · cases h with | hit h => exact ⟨.hit h.1,.hit h.2⟩
  · rintro ⟨h,k⟩
    cases h with
    | gap => cases k with
      | gap => exact .gap _
      | hit k => exact Sees.hit (A:=disj A B) (a:=.disj a b) (t:=OrTree.right _) k
    | hit h => cases k with
      | gap => exact Sees.hit (A:=disj A B) (a:=.disj a b) (t:=OrTree.left _) h
      | hit k => exact Sees.hit (A:=disj A B) (a:=.disj a b) (t:=OrTree.both _ _) ⟨h,k⟩

/-- Every kind of a disjunction has two parts. -/
lemma Sees.split (h : Sees χ τ (par x y)) : ∃ α β : Kinds, Sees χ α x ∧ Sees χ β y ∧
    ∀ ξ x' y', Sees ξ α x' → Sees ξ β y' → Sees ξ τ (par x' y') := by
  have e := h.ty
  rw [par_ty] at e
  obtain ⟨T,a⟩ := τ
  obtain rfl : disj x.ty y.ty = T := e
  cases a with
  | disj a b => exact ⟨_,_,(sees_par.mp h).1,(sees_par.mp h).2,fun _ _ _ i j => sees_par.mpr ⟨i,j⟩⟩

/-- One combination for the witnesses of a conjunction. -/
inductive Alt : Kinds → Kinds → Kinds → Prop
  | mk {A B : Formula} {n : ℕ} (f : Fin n → Kind A) (g : Fin n → Kind B) (j : Fin n) :
      Alt ⟨conj A B,.conj f g⟩ ⟨A,f j⟩ ⟨B,g j⟩

lemma Sees.alt {a b : Val ℕ} (h : Sees χ τ (Cell.hit (Perm.andVal a b))) :
    ∃ α β, Alt τ α β ∧ Sees χ α (Cell.hit a) ∧ Sees χ β (Cell.hit b) := by
  obtain ⟨T,k⟩ := τ
  obtain ⟨A,s⟩ := a
  obtain ⟨B,t⟩ := b
  obtain rfl : conj A B = T := h.ty
  cases k with
  | conj f g =>
    cases h with
    | hit h =>
      obtain ⟨j,i,k⟩ := h (s,t) (Multiset.mem_singleton_self _)
      exact ⟨_,_,.mk f g j,.hit i,.hit k⟩

lemma Alt.sees {α β : Kinds} (h : Alt τ α β) {a b : Val ℕ} (i : Sees χ α (Cell.hit a)) (j : Sees χ β (Cell.hit b)) :
    Sees χ τ (Cell.hit (Perm.andVal a b)) := by
  cases h with
  | mk f g n =>
    cases i with | hit i => cases j with | hit j =>
    refine .hit ?_
    intro w m
    obtain rfl := Multiset.mem_singleton.mp m
    exact ⟨n,i,j⟩

lemma Alt.ty {α β : Kinds} (h : Alt τ α β) : τ.1 = conj α.1 β.1 := by cases h; rfl

lemma sees_slice {K : Set ℕ} (h : Slice K x y) : ∀ {τ}, Sees χ τ x → Sees χ τ y := by
  induction h with
  | gap => exact id
  | lit a b i =>
    intro τ h
    split
    · exact h
    · exact (show lit a b = τ.1 from h.ty) ▸ sees_gap
  | par _ _ i j =>
    intro τ h
    obtain ⟨α,β,a,b,c⟩ := h.split
    exact c _ _ _ (i a) (j b)
  | tensor _ _ i j =>
    intro τ h
    obtain ⟨α,β,a,b,c⟩ := h.alt
    exact a.sees (i b) (j c)
  | @drop a b _ _ _ _ =>
    intro τ h
    exact (show conj a.1 b.1 = τ.1 from h.ty) ▸ sees_gap
  | plus a b _ _ i j =>
    intro τ h
    obtain ⟨h,k⟩ := (sees_add a).mp h
    exact (sees_add b).mpr ⟨i h,j k⟩

/-! ## Rows -/

def Has (χ : ℕ → ℕ) (θ : List Kinds) (l : Rows) : Prop := List.Forall₂ (Sees χ) θ l

lemma Has.ctx (h : Has χ θ l) : ctx l = θ.map Sigma.fst := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons a.ty ih

lemma Has.app (h : Has χ θ l) (k : Has χ ψ m) : Has χ (θ ++ ψ) (l ++ m) := List.rel_append h k

lemma Has.parts (h : Has χ (θ ++ ψ) (l ++ m)) (e : l.length = θ.length) : Has χ θ l ∧ Has χ ψ m := by
  induction θ generalizing l with
  | nil => rw [List.length_eq_zero_iff.mp e] at h ⊢; exact ⟨.nil,h⟩
  | cons a θ ih =>
    cases l with
    | nil => cases e
    | cons x l =>
      cases h with
      | cons i h =>
        obtain ⟨a,b⟩ := ih h (Nat.succ.inj e)
        exact ⟨.cons i a,b⟩

lemma has_blanks (h : ∃ χ, Has χ ψ f) (ξ : ℕ → ℕ) : Has ξ ψ (blanks (Compound.ctx f)) := by
  obtain ⟨χ,h⟩ := h
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.ty ▸ sees_gap) ih

lemma has_tag (g : ℕ → ℕ) : Has χ θ (tag g l) ↔ Has (χ ∘ g) θ l := by
  unfold Has tag
  rw [List.forall₂_map_right_iff]
  exact ⟨fun h => h.imp fun _ _ => (sees_rename g).mp,fun h => h.imp fun _ _ => (sees_rename g).mpr⟩

lemma has_fold (h : Fold l m k) : ∀ {ψ}, Has χ ψ l → Has χ ψ m → Has χ ψ k := by
  induction h with
  | nil => exact fun h _ => h
  | cons a _ ih =>
    intro ψ h k
    cases h with
    | cons h hs => cases k with
      | cons k ks => exact .cons ((sees_add a).mpr ⟨h,k⟩) (ih hs ks)

lemma has_prune (h : Prune x l m) (k : Has χ θ l) : Has χ θ m := by
  have h' : List.Forall₂ (Slice (survivor x l)) l m := h
  clear h
  generalize survivor x l = K at h'
  induction h' generalizing θ with
  | nil => exact k
  | cons a _ ih =>
    cases k with
    | cons k ks => exact .cons (sees_slice a k) (ih ks)

/-- Two colourings with disjoint links. -/
lemma colours (χ ξ : ℕ → ℕ) : ∃ ζ : ℕ → ℕ, ζ ∘ even = χ ∧ ζ ∘ odd = ξ := by
  refine ⟨fun n => if n % 2 = 0 then χ (n / 2) else ξ (n / 2),funext fun n => ?_,funext fun n => ?_⟩
  · have a : 2 * n % 2 = 0 := by omega
    have b : 2 * n / 2 = n := by omega
    simp [even,a,b]
  · have a : (2 * n + 1) % 2 = 1 := by omega
    have b : (2 * n + 1) / 2 = n := by omega
    simp [odd,a,b]

/-- Kinds move with the slots that stay. -/
lemma has_route (r : Route w t l m) (h : Has χ θ (stay t)) : ∃ φ, Has χ φ (stay w) ∧
    ∀ ξ, Has ξ φ l → Has ξ θ m := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := r
  have key : ∀ {a b : List Ticket}, a.Perm b → (∀ p ∈ a, Fits p) → ∀ {θ},
      Has χ θ (stay (b.map Prod.fst)) → ∃ φ, Has χ φ (stay (a.map Prod.fst)) ∧
        ∀ ξ, Has ξ φ (a.filterMap Prod.snd) → Has ξ θ (b.filterMap Prod.snd) := by
    intro a b p
    induction p with
    | nil => exact fun _ θ h => ⟨θ,h,fun _ => id⟩
    | @cons p a b _ ih =>
      intro f θ h
      obtain ⟨e,g⟩ := List.forall_mem_cons.mp f
      rcases p with ⟨⟨x,s⟩,_|y⟩
      · obtain rfl : s = true := e
        exact ih g h
      · obtain ⟨rfl,-⟩ : s = false ∧ y.ty = x.ty := e
        cases h with
        | @cons τ _ θ _ i h =>
          obtain ⟨φ,j,k⟩ := ih g h
          refine ⟨τ :: φ,.cons i j,fun ξ n => ?_⟩
          cases n with
          | cons n ns => exact .cons n (k ξ ns)
    | swap p q a =>
      intro f θ h
      obtain ⟨e,g⟩ := List.forall_mem_cons.mp f
      obtain ⟨e',-⟩ := List.forall_mem_cons.mp g
      rcases p with ⟨⟨x,s⟩,_|y⟩ <;> rcases q with ⟨⟨x',s'⟩,_|y'⟩
      · obtain rfl : s = true := e'
        obtain rfl : s' = true := e
        exact ⟨θ,h,fun _ => id⟩
      · obtain rfl : s = true := e'
        obtain ⟨rfl,-⟩ : s' = false ∧ y'.ty = x'.ty := e
        exact ⟨θ,h,fun _ => id⟩
      · obtain ⟨rfl,-⟩ : s = false ∧ y.ty = x.ty := e'
        obtain rfl : s' = true := e
        exact ⟨θ,h,fun _ => id⟩
      · obtain ⟨rfl,-⟩ : s = false ∧ y.ty = x.ty := e'
        obtain ⟨rfl,-⟩ : s' = false ∧ y'.ty = x'.ty := e
        cases h with
        | @cons τ _ _ _ i h => cases h with
          | @cons σ _ θ _ j h =>
            refine ⟨σ :: τ :: θ,.cons j (.cons i h),fun ξ n => ?_⟩
            cases n with
            | cons n ns => cases ns with
              | cons o ns => exact .cons o (.cons n ns)
    | trans p _ ih ik =>
      intro f θ h
      obtain ⟨φ,h,i⟩ := ik (fun x m => f x (p.mem_iff.mpr m)) h
      obtain ⟨ρ,h,j⟩ := ih f h
      exact ⟨ρ,h,fun ξ n => i ξ (j ξ n)⟩
  exact key p f h

/-! ## One sweep -/

/-- Two parts with their own links, after a pruning. -/
lemma has_rejoin {φ φ' : List Kinds} {τ α β : Kinds} {a b : Val ℕ} (h : Rejoin x l d y m e z p k)
    (n : Alt τ α β) (hx : Has χ (α :: φ) (x :: l)) (hd : Has χ ψ d) (hy : Has ξ (β :: φ') (y :: m))
    (he : Has ξ ψ e) : ∃ ζ, Has ζ (τ :: (φ ++ φ')) (z :: p) ∧ Has ζ ψ k := by
  obtain ⟨a,b,c,g,s,ha,hb,hc,hg,rfl,F⟩ := h
  obtain ⟨ζ,rfl,rfl⟩ := colours χ ξ
  cases hx with | cons hx hl => cases hy with | cons hy hm =>
  have hx := (sees_rename even).mpr hx
  have hy := (sees_rename odd).mpr hy
  have L : Has ζ (φ ++ ψ) (tag even l ++ tag even d) :=
    ((has_tag even).mpr hl).app ((has_tag even).mpr hd)
  have M : Has ζ (φ' ++ ψ) (tag odd m ++ tag odd e) :=
    ((has_tag odd).mpr hm).app ((has_tag odd).mpr he)
  have len {l a : Rows} {θ : List Kinds} {χ} (h : Has χ θ l) (e : ctx a = ctx l) : a.length = θ.length :=
    (len_eq e).trans h.length_eq.symm
  have ty (f : ℕ → ℕ) (x : Slot) : (x.rename f).ty = x.ty := by cases x <;> rfl
  suffices k : Sees ζ τ z ∧ Has ζ (φ ++ ψ) (a ++ b) ∧ Has ζ (φ' ++ ψ) (c ++ g) by
    obtain ⟨Z,P,Q⟩ := k
    obtain ⟨A₁,B₁⟩ := P.parts (len hl ha)
    obtain ⟨C₁,G₁⟩ := Q.parts (len hm hc)
    exact ⟨ζ,.cons Z (A₁.app C₁),has_fold F B₁ G₁⟩
  have whole : (a ++ b).length = (tag even l ++ tag even d).length := by
    have i := len_eq (ha.trans (ctx_tag even).symm)
    have j := len_eq (hb.trans (ctx_tag even).symm)
    rw [List.length_append,List.length_append,i,j]
  generalize x.rename even = x' at s hx
  generalize y.rename odd = y' at s hy
  generalize hr : a ++ b ++ (c ++ g) = r at s
  cases s with
  | join v w =>
    obtain ⟨i,j⟩ := List.append_inj hr whole
    exact ⟨n.sees hx hy,i ▸ L,j ▸ M⟩
  | left A h =>
    obtain ⟨i,j⟩ := List.append_inj hr whole
    refine ⟨?_,i ▸ L,j ▸ has_prune h M⟩
    rw [show conj A y'.ty = τ.1 by rw [n.ty,← hx.ty,← hy.ty]; rfl]
    exact sees_gap
  | @right _ _ _ p' B h =>
    have e : p'.length = (tag even l ++ tag even d).length := len_eq h.types
    obtain ⟨i,j⟩ := List.append_inj hr (whole.trans e.symm)
    refine ⟨?_,i ▸ has_prune h L,j ▸ M⟩
    rw [show conj x'.ty B = τ.1 by rw [n.ty,← hx.ty,← hy.ty]; rfl]
    exact sees_gap

/-- The sweep keeps the kinds of the roots that stay and of the copied context. -/
theorem sweep_kinds (h : Sweep forest R A z f w l d) {T : Kinds} (base : ∃ χ, Has χ ψ f)
    (plug : ∀ a s i, lit a (!s) = A → ∀ χ, Sees χ T (Cell.hit (atom a (!s) i)) → ∀ τ,
      Sees χ τ (Cell.hit (atom a s i)) → ∃ ξ, Has ξ (τ :: ψ) (z :: f))
    (main : ∀ {x y u v l m p q c α β θ φ}, conj x.ty y.ty = A → z = par u v → Alt T α β →
      (∃ χ, Has χ (α :: θ) (x :: l)) → (∃ χ, Has χ (β :: φ) (y :: m)) →
      Orders R x l y m u v f p q c → ∃ χ, Has χ θ p ∧ Has χ φ q ∧ Has χ ψ c) :
    ∀ {χ θ}, Has χ θ (stay w) → (∀ x ∈ asked w, Sees χ T x) → ∃ ξ, Has ξ θ l ∧ Has ξ ψ d := by
  have cons {χ : ℕ → ℕ} {ψ l d} {τ : Kinds} (h : Has χ (τ :: ψ) (l :: d)) :
      Has χ [τ] [l] ∧ Has χ ψ d := by cases h with | cons a b => exact ⟨.cons a .nil,b⟩
  induction h with
  | ax a i => exact fun {χ θ} h _ => ⟨χ,h,has_blanks base χ⟩
  | @plugL a i e =>
    intro χ θ h n
    change Has χ θ [Cell.hit (atom a true i)] at h
    cases h with | cons h r => cases r with | nil =>
    obtain ⟨ξ,k⟩ := plug a true i e χ (n _ List.mem_cons_self) _ h
    exact ⟨ξ,cons k⟩
  | @plugR a i e =>
    intro χ θ h n
    change Has χ θ [Cell.hit (atom a false i)] at h
    cases h with | cons h r => cases r with | nil =>
    obtain ⟨ξ,k⟩ := plug a false i e χ (n _ List.mem_cons_self) _ h
    exact ⟨ξ,cons k⟩
  | perm r _ ih =>
    intro χ θ h n
    obtain ⟨φ,h,k⟩ := has_route r h
    obtain ⟨ξ,i,j⟩ := ih h fun x m => n x ((route_marks r).mem_iff.mp m)
    exact ⟨ξ,k ξ i,j⟩
  | gap B _ ih =>
    intro χ θ h n
    cases h with | cons a h =>
    obtain ⟨ξ,i,j⟩ := ih h n
    exact ⟨ξ,.cons (by cases a; exact .gap _) i,j⟩
  | par _ ih =>
    intro χ θ h n
    cases h with | cons a h =>
    obtain ⟨α,β,a,b,c⟩ := Sees.split a
    obtain ⟨ξ,i,j⟩ := ih (.cons a (.cons b h)) n
    cases i with | cons i r => cases r with | cons i' r =>
    exact ⟨ξ,.cons (c _ _ _ i i') r,j⟩
  | sum g g' _ ih =>
    intro χ θ h n
    cases h with | cons a h =>
    obtain ⟨a,b⟩ := (sees_add g).mp a
    obtain ⟨ξ,i,j⟩ := ih (.cons a (.cons b h)) n
    cases i with | cons i r => cases r with | cons i' r =>
    exact ⟨ξ,.cons ((sees_add g').mpr ⟨i,i'⟩) r,j⟩
  | split g _ ih =>
    intro χ θ h n
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    obtain ⟨a,b⟩ := (sees_add g).mp n₀
    exact ih h (List.forall_mem_cons.mpr ⟨a,List.forall_mem_cons.mpr ⟨b,n⟩⟩)
  | @mix w t l m d e p k _ _ g i j =>
    intro χ θ h n
    rw [asked_app] at n
    rw [stay_app] at h
    obtain ⟨θ₁,θ₂,rfl,e₁⟩ : ∃ a b, θ = a ++ b ∧ (stay w).length = a.length :=
      ⟨θ.take (stay w).length,θ.drop (stay w).length,(List.take_append_drop _ _).symm,by
        have := h.length_eq
        rw [List.length_append] at this
        rw [List.length_take]; omega⟩
    obtain ⟨h₁,h₂⟩ := h.parts e₁
    obtain ⟨ξ₁,a,b⟩ := i h₁ fun x m => n x (List.mem_append_left _ m)
    obtain ⟨ξ₂,a',b'⟩ := j h₂ fun x m => n x (List.mem_append_right _ m)
    obtain ⟨rfl,F⟩ := g
    obtain ⟨ζ,rfl,rfl⟩ := colours ξ₁ ξ₂
    exact ⟨ζ,((has_tag even).mpr a).app ((has_tag odd).mpr a'),
      has_fold F ((has_tag even).mpr b) ((has_tag odd).mpr b')⟩
  | @tensor b c x y u w t l m d e p k _ _ g i j =>
    intro χ θ h n
    change ∀ v ∈ asked (w ++ t), _ at n
    change Has χ θ (Cell.hit (Perm.andVal b c) :: stay (w ++ t)) at h
    rw [asked_app] at n
    rw [stay_app] at h
    cases h with | @cons τ _ θ _ a h =>
    obtain ⟨α,β,al,sb,sc⟩ := a.alt
    obtain ⟨θ₁,θ₂,rfl,e₁⟩ : ∃ a b, θ = a ++ b ∧ (stay w).length = a.length :=
      ⟨θ.take (stay w).length,θ.drop (stay w).length,(List.take_append_drop _ _).symm,by
        have := List.Forall₂.length_eq h
        rw [List.length_append] at this
        rw [List.length_take]; omega⟩
    obtain ⟨h₁,h₂⟩ := Has.parts h e₁
    obtain ⟨ξ₁,a,b'⟩ := i (.cons sb h₁) fun x m => n x (List.mem_append_left _ m)
    obtain ⟨ξ₂,a',b''⟩ := j (.cons sc h₂) fun x m => n x (List.mem_append_right _ m)
    exact has_rejoin (a:=b) (b:=c) g al a b' a' b''
  | @fire b c x y w t l m d e p k eq _ _ g i j =>
    intro χ θ h n
    change ∀ v ∈ Cell.hit (Perm.andVal b c) :: asked (w ++ t), _ at n
    change Has χ θ (stay (w ++ t)) at h
    obtain ⟨n₀,n⟩ := List.forall_mem_cons.mp n
    rw [asked_app] at n
    rw [stay_app] at h
    obtain ⟨α,β,al,sb,sc⟩ := n₀.alt
    obtain ⟨θ₁,θ₂,rfl,e₁⟩ : ∃ a b, θ = a ++ b ∧ (stay w).length = a.length :=
      ⟨θ.take (stay w).length,θ.drop (stay w).length,(List.take_append_drop _ _).symm,by
        have := h.length_eq
        rw [List.length_append] at this
        rw [List.length_take]; omega⟩
    obtain ⟨h₁,h₂⟩ := h.parts e₁
    obtain ⟨ξ₁,a,b'⟩ := i (.cons sb h₁) fun x m => n x (List.mem_append_left _ m)
    obtain ⟨ξ₂,a',b''⟩ := j (.cons sc h₂) fun x m => n x (List.mem_append_right _ m)
    cases a with | cons hx hl => cases a' with | cons hy hm =>
    obtain ⟨u,v,p,q,r,s,r',g',rfl,O,hp,hq,rfl,F,G⟩ := g
    have ex : x.ty = b.1 := hx.ty.trans sb.ty.symm
    have ey : y.ty = c.1 := hy.ty.trans sc.ty.symm
    obtain ⟨ξ,P,Q,C⟩ := main (θ:=θ₁ ++ ψ) (φ:=θ₂ ++ ψ) ((congrArg₂ conj ex ey).trans eq) rfl al
      ⟨ξ₁,.cons hx (Has.app hl b')⟩ ⟨ξ₂,.cons hy (Has.app hm b'')⟩ O
    obtain ⟨P₁,P₂⟩ := P.parts ((len_eq hp).trans (List.Forall₂.length_eq hl).symm)
    obtain ⟨Q₁,Q₂⟩ := Q.parts ((len_eq hq).trans (List.Forall₂.length_eq hm).symm)
    exact ⟨ξ,P₁.app Q₁,has_fold G (has_fold F P₂ Q₂) C⟩

/-! ## The calculation -/

/-- A cut respects the kind T of the first port when the second port has all kinds of 𝒮. -/
def Obeys (R : Compound.Cut) (T : Kinds) (𝒮 : Set Kinds) : Prop :=
  ∀ {x l y m p q θ ψ}, R x l y m p q → (∃ χ, Has χ (T :: θ) (x :: l)) →
    (∀ σ ∈ 𝒮, ∃ χ, Has χ (σ :: ψ) (y :: m)) → ∃ χ, Has χ θ p ∧ Has χ ψ q

/-- Two smaller cuts one after the other. -/
lemma chain_kinds {α β : Kinds} {𝒜 ℬ : Set Kinds} (a : Obeys R α 𝒜) (b : Obeys R β ℬ)
    (h : Chain R x l y m u v f p q e) (hx : ∃ χ, Has χ (α :: θ) (x :: l))
    (hy : ∃ χ, Has χ (β :: φ) (y :: m))
    (hf : ∀ σ ∈ 𝒜, ∀ τ ∈ ℬ, ∃ χ, Has χ (σ :: τ :: ψ) (u :: v :: f)) :
    ∃ χ, Has χ θ p ∧ Has χ φ q ∧ Has χ ψ e := by
  obtain ⟨g,w,t,G,H,hp⟩ := h
  have len : p.length = θ.length := by
    obtain ⟨χ,k⟩ := hx
    cases k with | cons _ k => exact (len_eq hp).trans (List.Forall₂.length_eq k).symm
  obtain ⟨χ,hq,hr⟩ := b (ψ:=θ ++ ψ) H hy fun τ hτ => by
    obtain ⟨χ,i,j⟩ := a (ψ:=τ :: ψ) G hx fun σ hσ => hf σ hσ τ hτ
    cases j with | cons j k => exact ⟨χ,.cons j (i.app k)⟩
  obtain ⟨i,j⟩ := hr.parts len
  exact ⟨χ,i,hq,j⟩

lemma orders_kinds {α β : Kinds} {𝒜 ℬ : Set Kinds} (a : Obeys R α 𝒜) (b : Obeys R β ℬ)
    (h : Orders R x l y m u v f p q e) (hx : ∃ χ, Has χ (α :: θ) (x :: l))
    (hy : ∃ χ, Has χ (β :: φ) (y :: m))
    (hf : ∀ σ ∈ 𝒜, ∀ τ ∈ ℬ, ∃ χ, Has χ (σ :: τ :: ψ) (u :: v :: f)) :
    ∃ χ, Has χ θ p ∧ Has χ φ q ∧ Has χ ψ e := by
  rcases h with h|h
  · exact chain_kinds a b h hx hy hf
  · obtain ⟨χ,i,j,k⟩ := chain_kinds b a h hy hx fun τ hτ σ hσ => by
      obtain ⟨χ,k⟩ := hf σ hσ τ hτ
      cases k with | cons i k => cases k with | cons j k => exact ⟨χ,.cons j (.cons i k)⟩
    exact ⟨χ,j,i,k⟩

/-- A conjunction whose combinations are all covered by the second port. -/
lemma receive_and {T : Kinds} {𝒮 : Set Kinds} {A B : Formula} (e : T.1 = conj A B) (ne : 𝒮.Nonempty)
    (h : ∀ {α β}, Alt T α β → ∃ 𝒜 ℬ, Obeys R α 𝒜 ∧ Obeys R β ℬ ∧
      ∀ σ ∈ 𝒜, ∀ τ ∈ ℬ, ∃ ρ ∈ 𝒮, ∀ χ u v, Sees χ ρ (par u v) → Sees χ σ u ∧ Sees χ τ v) :
    Obeys (Receive forest R) T 𝒮 := by
  rintro x l y m p q θ ψ ⟨-,h'⟩ ⟨χ,hx⟩ hy
  cases hx with | cons hx hl =>
  have ex := hx.ty
  obtain ⟨ρ₀,h₀⟩ := ne
  obtain ⟨χ',hb⟩ := hy ρ₀ h₀
  cases hb with | cons _ hb =>
  refine sweep_kinds h' (T:=T) ⟨χ',hb⟩ (fun a s i g => ?_) ?_ (θ:=θ) (χ:=χ) (by rw [stay_true,stay_quiet]; exact hl)
    (by rw [asked_true,asked_quiet]; simpa using hx)
  · rw [ex,e] at g; cases g
  · rintro x' y' u v l' m' p' q' c α β θ' φ - rfl al hx hy' O
    obtain ⟨𝒜,ℬ,a,b,k⟩ := h al
    refine orders_kinds a b O hx hy' fun σ hσ τ hτ => ?_
    obtain ⟨ρ,hρ,s⟩ := k σ hσ τ hτ
    obtain ⟨ξ,n⟩ := hy ρ hρ
    cases n with | cons n ns =>
    obtain ⟨i,j⟩ := s _ _ _ n
    exact ⟨ξ,.cons i (.cons j ns)⟩

/-- A literal: every link of the port has the only colour at the other port. -/
lemma receive_lit {a : ℕ} {s : Bool} {C D : Set ℕ} (h : ∀ c ∈ C, ∀ d ∈ D, c = d) :
    Obeys (Receive forest R) ⟨lit a s,.lit C⟩ {⟨lit a (!s),.lit D⟩} := by
  rintro x l y m p q θ ψ ⟨-,h'⟩ ⟨χ,hx⟩ hy
  cases hx with | cons hx hl =>
  have ex := hx.ty
  obtain ⟨ξ,hb⟩ := hy _ rfl
  cases hb with | cons hz hb =>
  refine sweep_kinds h' (T:=⟨lit a s,.lit C⟩) ⟨ξ,hb⟩ ?_ ?_ (θ:=θ) (χ:=χ) (by rw [stay_true,stay_quiet]; exact hl)
    (by rw [asked_true,asked_quiet]; simpa using hx)
  · intro b r i g χ' n τ k
    rw [ex] at g
    obtain ⟨rfl,rfl⟩ := lit.inj g
    refine ⟨ξ,.cons ?_ hb⟩
    have c : χ' i ∈ C := by cases n with | hit n => exact n i (Multiset.mem_singleton_self _)
    obtain ⟨T,κ⟩ := τ
    obtain rfl : lit b r = T := k.ty
    cases κ with
    | lit E =>
      have m : χ' i ∈ E := by cases k with | hit k => exact k i (Multiset.mem_singleton_self _)
      have ty : y.ty = lit b r := hz.ty.trans (by simp)
      rcases y with Z|⟨Z,t⟩
      · obtain rfl : Z = lit b r := ty
        exact .gap _
      · obtain rfl : Z = lit b r := ty
        refine .hit fun j mj => ?_
        have : ∀ {s'}, s' = r → ∀ {t : Tree ℕ (lit b s')}, Sees ξ ⟨lit b s',.lit D⟩ (Cell.hit ⟨lit b s',t⟩) →
            ∀ j ∈ Expansion.terms t, ξ j ∈ D := by
          intro s' _ t h; cases h with | hit h => exact h
        have key : ∀ {s'} (e : s' = r) (t : Tree ℕ (lit b r)),
            Sees ξ ⟨lit b s',.lit D⟩ (Cell.hit ⟨lit b r,t⟩) → ∀ j ∈ Expansion.terms t, ξ j ∈ D := by
          rintro s' rfl t h; exact this rfl h
        rw [← h _ c _ (key (by simp) t hz j mj)]
        exact m
  · intro x' y' _ _ _ _ _ _ _ _ _ _ _ g
    rw [ex] at g; cases g

/-- Kinds that fit together, with one combination at every conjunction. -/
inductive Dual : Kinds → Kinds → Prop
  | lit {a : ℕ} {s : Bool} {C D : Set ℕ} : (∀ c ∈ C, ∀ d ∈ D, c = d) →
      Dual ⟨lit a s,.lit C⟩ ⟨lit a (!s),.lit D⟩
  | con {A B A' B' : Formula} {a : Kind A} {b : Kind B} {a' : Kind A'} {b' : Kind B'} :
      Dual ⟨A,a⟩ ⟨A',a'⟩ → Dual ⟨B,b⟩ ⟨B',b'⟩ →
      Dual ⟨conj A B,.conj (n:=1) (fun _ => a) fun _ => b⟩ ⟨disj A' B',.disj a' b'⟩
  | dis {A B A' B' : Formula} {a : Kind A} {b : Kind B} {a' : Kind A'} {b' : Kind B'} :
      Dual ⟨A,a⟩ ⟨A',a'⟩ → Dual ⟨B,b⟩ ⟨B',b'⟩ →
      Dual ⟨disj A B,.disj a b⟩ ⟨conj A' B',.conj (n:=1) (fun _ => a') fun _ => b'⟩

lemma Dual.symm (h : Dual τ σ) : Dual σ τ := by
  induction h with
  | @lit a s C D h =>
    have : (⟨Formula.lit a s,.lit C⟩ : Kinds) = ⟨Formula.lit a (!!s),.lit C⟩ := by cases s <;> rfl
    rw [this]
    exact .lit fun d hd c hc => (h c hc d hd).symm
  | con _ _ i j => exact .dis i j
  | dis _ _ i j => exact .con i j

lemma obeys_erase {T : Kinds} {𝒮 : Set Kinds} (ne : 𝒮.Nonempty) (h : Erase x l y m p q)
    (hx : ∃ χ, Has χ (T :: θ) (x :: l)) (hy : ∀ σ ∈ 𝒮, ∃ χ, Has χ (σ :: ψ) (y :: m)) :
    ∃ χ, Has χ θ p ∧ Has χ ψ q := by
  obtain ⟨σ,hσ⟩ := ne
  obtain ⟨χ,k⟩ := hy σ hσ
  obtain ⟨ξ,n⟩ := hx
  cases k with | cons _ k => cases n with | cons _ n =>
  cases h with
  | left => exact ⟨ξ,n,has_blanks ⟨χ,k⟩ ξ⟩
  | right => exact ⟨χ,has_blanks ⟨ξ,n⟩ χ,k⟩

lemma receive_dual (ih : ∀ {τ σ : Kinds}, Dual τ σ → Obeys R τ {σ}) (h : Dual τ σ) :
    Obeys (Receive forest R) τ {σ} := by
  cases h with
  | lit h => exact receive_lit h
  | @con A B A' B' a b a' b' i j =>
    refine receive_and rfl ⟨_,rfl⟩ fun al => ?_
    cases al with
    | mk f g n =>
      refine ⟨_,_,ih i,ih j,?_⟩
      rintro _ rfl _ rfl
      exact ⟨_,rfl,fun χ u v s => sees_par.mp s⟩
  | dis =>
    rintro x l y m p q θ ψ ⟨o,-⟩ ⟨χ,hx⟩
    cases hx with | cons hx _ => rw [hx.ty] at o; exact o.elim

/-- One combination at every conjunction, in both ports. -/
theorem run_dual (n : ℕ) : ∀ {τ σ : Kinds}, Dual τ σ → Obeys (run forest n) τ {σ} := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro τ σ d x l y m p q θ ψ h hx hy
    cases h with
    | erase h => exact obeys_erase ⟨_,rfl⟩ h hx hy
    | left _ _ h => exact receive_dual ih d h hx hy
    | right _ _ h =>
      obtain ⟨χ,i,j⟩ := receive_dual ih d.symm h (hy _ rfl) (by rintro _ rfl; exact hx)
      exact ⟨χ,j,i⟩

/-- Several combinations in the first port, a conjunction. -/
theorem run_and {T : Kinds} {𝒮 : Set Kinds} {A B : Formula} {n : ℕ} (e : T.1 = conj A B)
    (ne : 𝒮.Nonempty) (ty : ∀ σ ∈ 𝒮, σ.1 = (conj A B).dual)
    (h : ∀ {α β}, Alt T α β → ∃ 𝒜 ℬ, Obeys (run forest n) α 𝒜 ∧ Obeys (run forest n) β ℬ ∧
      ∀ σ ∈ 𝒜, ∀ τ ∈ ℬ, ∃ ρ ∈ 𝒮, ∀ χ u v, Sees χ ρ (par u v) → Sees χ σ u ∧ Sees χ τ v) :
    Obeys (run forest (n + 1)) T 𝒮 := by
  intro x l y m p q θ ψ g hx hy
  cases g with
  | erase g => exact obeys_erase ne g hx hy
  | left _ _ g => exact receive_and e ne h g hx hy
  | right _ _ g =>
    exfalso
    obtain ⟨σ,hσ⟩ := ne
    obtain ⟨χ,k⟩ := hy σ hσ
    cases k with | cons k _ =>
    have := g.1
    rw [k.ty,ty σ hσ] at this
    exact this

end PWS.LKStar.McKinley
