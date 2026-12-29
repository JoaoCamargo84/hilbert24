import ProofsWithoutSyntax.LKStarG12EverySplit
import ProofsWithoutSyntax.LKStarG12EveryLiteral

/-!
# A permanent discrepancy at all simultaneous choices
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {P : Addr → Prop} {X : Linking Γ} {Y : Linking Δ}
  {p : X.ι → Bool} {q : Y.ι → Bool} {S T : Set Loc} {c i j : Addr} {A B D E : Formula}
  {b : Bool}

variable {U V : Linking Γ} {x : ℕ} {s : Bool}

def Permanent (P : Addr → Prop) (U : Linking Γ) (V : Linking Δ) : Prop :=
  ∃ p, Tagged U V p false ∧ Everywhere P V p

lemma Permanent.keep (a : Permanent P U Y) (L : Set U.ι) : Permanent P (U.keep L) Y :=
  let ⟨p,g,h⟩ := a
  ⟨p,g.keep L,h⟩

lemma Permanent.pre {W : Linking Θ} (a : Permanent P U Y) (e : W.Iso U) : Permanent P W Y :=
  let ⟨p,g,h⟩ := a
  ⟨p,g.pre e,h⟩

theorem Permanent.literal (a : Permanent P U V) (n : ¬ P c)
    (h : Γ c = some (conj (lit x s) (lit x (!s)))) (b : Bool) :
    Permanent P (U.literal h b) (V.literal h b) := by
  obtain ⟨p,g,w⟩ := a
  have d := w.project h false n
  have e := w.project h true n
  cases b
  · exact ⟨_,(g.project h false).insert_with (· || ·) rfl (g.project h true) facing_first,
      d.insert e facing_first update_same update_same⟩
  · exact ⟨_,(g.project h true).insert_with (· || ·) rfl (g.project h false) facing_second,
      e.insert d facing_second update_same update_same⟩

theorem Permanent.reduceOr (a : Permanent P U V) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A B) (conj D E)))
    (away : ∀ z, P z → Elsewhere c z) :
    Permanent P (U.reduceOr f h) (V.reduceOr f h) := by
  have nc : ¬ P c := fun u => elsewhere_self c (away _ u)
  have nl : ¬ P (0::c) := fun u => elsewhere_low c (away _ u)
  have nh : ¬ P (1::c) := fun u => elsewhere_high c (away _ u)
  obtain ⟨p,g,w⟩ := a
  unfold Linking.reduceOr
  refine ⟨_,((g.opened f h false rfl).conjoin ((g.project h true).project _ false) _ _).conjoin
    ((g.project h true).project _ true) _ _,?_⟩
  have u := w.opened (D:=A) (E:=B) f h false rfl nc nl nh
  have z := w.project h true nc
  exact (u.conjoin (z.project (A:=D) (B:=E) (update_self_eq _) false nc) _ _ nl nc nl
    (fun i k => split_ctx _ (away i k)) (fun i k => split_project_ctx _ (away i k))).conjoin
      (z.project (A:=D) (B:=E) (update_self_eq _) true nc) _ _ nh nc nh
        (fun i k => split_ctx _ (away i k)) (fun i k => split_project_ctx _ (away i k))

theorem Permanent.reduceAnd (a : Permanent P U V) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A B) (disj D E)))
    (away : ∀ z, P z → Elsewhere c z) :
    Permanent P (U.reduceAnd f h) (V.reduceAnd f h) := by
  have nc : ¬ P c := fun u => elsewhere_self c (away _ u)
  have nl : ¬ P (0::c) := fun u => elsewhere_low c (away _ u)
  have nh : ¬ P (1::c) := fun u => elsewhere_high c (away _ u)
  obtain ⟨p,g,w⟩ := a
  unfold Linking.reduceAnd
  refine ⟨_,((g.project h false).project _ true).conjoin
    (((g.project h false).project _ false).conjoin (g.opened f h true rfl) _ _) _ _,?_⟩
  have u := w.opened (D:=D) (E:=E) f h true rfl nc nl nh
  have z := w.project h false nc
  exact (z.project (A:=A) (B:=B) (update_self_eq _) true nc).conjoin
    ((z.project (A:=A) (B:=B) (update_self_eq _) false nc).conjoin u _ _ nc nl nl
      (fun i k => split_project_ctx _ (away i k)) (fun i k => split_ctx _ (away i k))) _ _ nc nh nh
        (fun i k => split_project_ctx _ (away i k)) (fun i k => split_ctx _ (away i k))

lemma room_all (A : Formula) (W : Path → Prop) (h : ∀ t, W t) : Room A W := by
  induction A generalizing W with
  | lit => exact h []
  | conj A B i _ => exact Or.inl (i _ (fun _ => h _))
  | disj A B i j => exact And.intro (i _ (fun _ => h _)) (j _ (fun _ => h _))

theorem Permanent.finish (a : Permanent P U V) (p : ∀ z, Γ z ≠ none → P z)
    (l : U.Lifts Set.univ) : count U < count V.core := by
  obtain ⟨q,g,h⟩ := a
  obtain ⟨M,d,_,k⟩ := h Set.univ ⟨fun _ _ _ => trivial, fun _ A _ => room_all A _ (fun _ => trivial)⟩
  suffices Ahead P U V from this.finish p l
  refine ⟨q,g,M,⟨d,?_⟩,k⟩
  rintro _ ⟨u,⟨_,n⟩,rfl⟩
  exact (n (p _ (V.leaf u).live)).elim

end PWS.LKStar.G12.Outer
