import ProofsWithoutSyntax.LKStarG12ChoiceGuard

/-!
# Families of extra witnesses meeting every clause
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {P : Addr → Prop} {X : Linking Γ} {Y : Linking Δ}
  {p : X.ι → Bool} {q : Y.ι → Bool} {S T : Set Loc} {c i j : Addr} {A B D E : Formula}
  {b : Bool}

/-- A set containing a clause. A conjunction requires one branch,
a disjunction requires both. -/
def Room : Formula → (Path → Prop) → Prop
  | lit _ _, W => W []
  | conj A B, W => Room A (fun p => W (false :: p)) ∨ Room B (fun p => W (true :: p))
  | disj A B, W => Room A (fun p => W (false :: p)) ∧ Room B (fun p => W (true :: p))

def Allows (P : Addr → Prop) (Γ : ASeq) (S : Set Loc) :=
  (∀ z, P z → ∀ t, (z,t) ∈ S) ∧
  ∀ z A, Γ z = some A → Room A (fun t => (z,t) ∈ S)

def Coloured (P : Addr → Prop) (X : Linking Γ) (p : X.ι → Bool) (S : Set Loc) :=
  ∃ M, Off P X M ∧ (∀ u, u.1 ∈ M → X.loc u ∈ S) ∧ ∃ i ∈ M, p i = true

/-- A late-only witness at every simultaneous choice of pending leaves. -/
def Everywhere (P : Addr → Prop) (X : Linking Γ) (p : X.ι → Bool) :=
  ∀ S, Allows P Γ S → Coloured P X p S

lemma Coloured.transfer (a : Coloured P X p S) {R : X.ι → Y.ι → Prop}
    (h : Transfer P X Y R) (all : ∀ i, (∀ b, X.loc (i,b) ∈ S) → ∃ j, R i j)
    (back : ∀ {i j}, R i j → ∀ b, P (Y.loc (j,b)).1 → P (X.loc (i,b)).1)
    (map : ∀ {i j}, R i j → ∀ b, X.loc (i,b) ∈ S → Y.loc (j,b) ∈ T)
    (col : ∀ {i j}, R i j → q j = p i) : Coloured P Y q T := by
  obtain ⟨M,g,v,i,m,k⟩ := a
  have t (i) (a : i ∈ M) := all i (fun b => v (i,b) a)
  obtain ⟨j,r⟩ := t i m
  refine ⟨{j | ∃ i ∈ M, R i j},?_,?_,j,⟨i,m,r⟩,(col r).trans k⟩
  · rintro ⟨j,b⟩ ⟨i,m,r⟩ y t' e
    have u := back r b (e.1.symm ▸ (show P y.1 from t'))
    rw [h.place r b u] at e
    obtain ⟨⟨k,s⟩,n,d,w⟩ := g m t' ((raw_congr (h.target _ u)).mp e)
    obtain ⟨l,z⟩ := t k n
    have v := (show P (X.loc (k,s)).1 from (X.hom d).1 ▸ u)
    refine ⟨(l,s),⟨k,n,z⟩,h.edge r z b s u d,?_⟩
    rw [h.place z s v]
    exact mt (raw_congr (h.target _ v)).mp w
  · rintro ⟨j,b⟩ ⟨i,m,r⟩
    exact map r b (v (i,b) m)

lemma Everywhere.project (a : Everywhere P X p) (h : Γ c = some (conj A B))
    (b : Bool) (n : ¬ P c) :
    Everywhere P (X.project h b) (fun j => p j.val) := by
  intro T t
  let S : Set Loc := {l | ¬ Under c (!b) l ∧ strip c l ∈ T}
  have ctx (l : Loc) (e : l.1 ≠ c) : l ∈ S ↔ l ∈ T :=
    ⟨fun v => strip_off e ▸ v.2,fun v => ⟨fun u => e u.1,(strip_off e).symm ▸ v⟩⟩
  have u (k : Path) : (c,b::k) ∈ S ↔ (c,k) ∈ T := by
    cases b <;> simp [S,Under,strip]
  have g : Allows P Γ S := by
    refine ⟨fun z m k => (ctx _ (fun r => n (r ▸ m))).mpr (t.1 z m k),?_⟩
    intro z F e
    by_cases r : z = c
    · subst z
      cases Option.some.inj (h.symm.trans e)
      have d := t.2 c _ (update_self_eq _)
      rw [Room]
      cases b
      · left; simp only [u]; exact d
      · right; simp only [u]; exact d
    simp only [ctx (l:=(z,_)) r]
    exact t.2 z F ((Function.update_of_ne r _ _).trans e)
  refine (a S g).transfer (transfer_project X h b n)
    (fun i v => ⟨⟨i,fun s => (v s).1⟩,rfl⟩) ?_ ?_ ?_
  · rintro i j rfl s
    change P (strip c (X.loc (j.val,s))).1 → _
    rw [strip_root]; exact id
  · rintro i j rfl s v
    exact v.2
  · rintro i j rfl; rfl

end PWS.LKStar.G12.Outer
