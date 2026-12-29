import ProofsWithoutSyntax.LKStarG12Incidence

/-!
# Finite quantification over paths in a word
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A : Formula}
  {T : Table κ} {w v : Word κ} {x y : Strand κ} {S : List κ}

open Strand

/-- The finitely many colours compatible with a given pair of ends. -/
def colours (T : Table κ) (c : Addr) (o : Bool) (x : Strand κ) : List (Option Bool) :=
  [none,some false,some true].filter fun t =>
    match t with
    | none => decide (∀ b, ¬ Below c [!o] (x.site T b))
    | some a => decide (∀ b, ¬ Below c [o] (x.site T b) ∧ ¬ Below c [!o,!a] (x.site T b))

/-- Enumerate only the terms of the requested word. No incidences are
constructed. In particular the product ranges over port fibres only. -/
def terms (T : Table κ) (S : List κ) : Word κ → List (Strand κ)
  | [] => S.map atom
  | .veto t :: l => (terms T S l).filter (fun x => decide (x ≠ t))
  | .fork c o :: l => (terms T S l).flatMap fun x =>
      (colours T c o x).map (fun a => colour c a x)
  | .point c b :: l =>
    let L := terms T S l
    let M := L.filter fun x => decide ((x.site T b).1 ≠ c ∧ (x.site T (!b)).1 ≠ c)
    let H := L.filter fun x => decide ((x.site T b).1 = c ∧ (x.site T (!b)).1 ≠ c)
    let G := L.filter fun y => decide ((y.site T b).1 ≠ c)
    M.map plain ++ H.flatMap (fun x => G.map (pair c x))

omit [DecidableEq κ] in
lemma mem_colours {o : Bool} {a : Option Bool} :
    a ∈ colours T c o x ↔
      match a with
      | none => ∀ b, ¬ Below c [!o] (x.site T b)
      | some d => ∀ b, ¬ Below c [o] (x.site T b) ∧ ¬ Below c [!o,!d] (x.site T b) := by
  unfold colours
  rw [List.mem_filter,and_iff_right (by rcases a with _|⟨⟩ <;> simp)]
  cases a <;> exact decide_eq_true_iff

lemma mem_terms (all : ∀ i, i ∈ S) : x ∈ terms T S w ↔ fits T w x := by
  induction w generalizing x with
  | nil => cases x <;> simp [terms,fits,all]
  | cons m l ih =>
    cases m with
    | veto t => simp [terms,ih,fits]
    | fork c o =>
      cases x with
      | colour z a x =>
        simp only [terms,List.mem_flatMap,List.mem_map,colour.injEq]
        constructor
        · rintro ⟨_,i,_,k,rfl,rfl,rfl⟩
          exact ⟨rfl,ih.mp i,mem_colours.mp k⟩
        · simp only [fits]
          rintro ⟨rfl,i,k⟩
          exact ⟨x,ih.mpr i,a,mem_colours.mpr k,rfl,rfl,rfl⟩
      | _ => simp [terms,fits]
    | point c b =>
      cases x with
      | pair z x y =>
        simp only [terms,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter,
          decide_eq_true_iff,pair.injEq,ih, fits]
        constructor
        · rintro (⟨_,_,a⟩|⟨_,⟨m,t,h⟩,_,⟨n,k⟩,rfl,rfl,rfl⟩)
          · cases a
          · exact ⟨rfl,m,n,t,h,k⟩
        · rintro ⟨rfl,m,n,t,h,k⟩
          exact .inr ⟨x,⟨m,t,h⟩,y,⟨n,k⟩,rfl,rfl,rfl⟩
      | _ => simp [terms,fits,ih]

end PWS.LKStar.G12.Fibres
