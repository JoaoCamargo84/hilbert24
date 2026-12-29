import ProofsWithoutSyntax.LKStarHughesCounts
import ProofsWithoutSyntax.LKStarHughesListed

/-!
# Counting all results on a list of cuts

`survey` lists the results at one cut up to isomorphism, with their links and Mix rules.
Here the lists are added over many cuts.
-/

noncomputable section

namespace PWS.LKStar.Hughes

open Image (Annals)

/-- Results at the cuts of L: n classes in all, of which m need a Mix rule. -/
def Classes (Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop) (L : List Trial) (n m : ℕ) : Prop :=
  ∃ ls : List (List (ℕ × ℕ)), List.Forall₂ (fun k l => ∃ c : k.Cut, Lists (Rel k c) l) L ls ∧
    (ls.map List.length).sum = n ∧ (ls.map fun l => l.countP fun x => 0 < x.2).sum = m

lemma Classes.nil {Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop} : Classes Rel [] 0 0 :=
  ⟨[],.nil,rfl,rfl⟩

lemma Classes.append {Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop} {L M : List Trial}
    {n m n' m' : ℕ} (h : Classes Rel L n m) (k : Classes Rel M n' m') :
    Classes Rel (L ++ M) (n + n') (m + m') := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  exact ⟨a ++ c,List.rel_append b d,by simp,by simp⟩

namespace Eval

/-- Add the results at one cut. -/
def tot (l : List (ℕ × ℕ)) (s : ℕ × ℕ) : ℕ × ℕ :=
  List.rec s (fun x _ r => (Nat.succ r.1,cond (Nat.beq x.2 0) r.2 (Nat.succ r.2))) l

def headcount (g : (ℕ → Formula) → Tab → Tab) (L : List Trial) : Option (ℕ × ℕ) :=
  List.rec (some (0,0)) (fun k _ r => Option.rec none (fun s =>
    Option.rec none (fun l => some (tot l s)) (listing g k)) r) L

lemma tot_eq (l : List (ℕ × ℕ)) (s : ℕ × ℕ) :
    tot l s = (l.length + s.1,l.countP (fun x => 0 < x.2) + s.2) := by
  induction l with
  | nil => simp [tot]
  | cons x l ih =>
    change (Nat.succ (tot l s).1,cond (Nat.beq x.2 0) (tot l s).2 (Nat.succ (tot l s).2)) = _
    rw [ih]
    obtain ⟨a,b⟩ := x
    cases b <;> simp [List.countP_cons] <;> omega

theorem headcount_spec {Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop}
    {g : (ℕ → Formula) → Tab → Tab}
    (spec : ∀ k l, listing g k = some l → ∃ c : k.Cut, Lists (Rel k c) l) {L : List Trial}
    {n m : ℕ} (h : headcount g L = some (n,m)) : Classes Rel L n m := by
  induction L generalizing n m with
  | nil => cases h; exact .nil
  | cons k L ih =>
    have h : Option.rec (motive:=fun _ => Option (ℕ × ℕ)) none (fun s =>
        Option.rec (motive:=fun _ => Option (ℕ × ℕ)) none (fun l => some (tot l s))
          (listing g k)) (headcount g L) = some (n,m) := h
    cases a : headcount g L with
    | none => rw [a] at h; cases h
    | some s =>
      cases b : listing g k with
      | none => rw [a,b] at h; cases h
      | some l =>
        rw [a,b] at h
        have h := Option.some.inj h
        rw [tot_eq] at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        obtain ⟨ls,u,v,w⟩ := ih (n:=s.1) (m:=s.2) a
        exact ⟨l :: ls,.cons (spec k l b) u,by simp [v],by simp [w]⟩

theorem census_early {L : List Trial} {n m : ℕ} (h : headcount hub L = some (n,m)) :
    Classes (fun _ c => Trial.Early c) L n m := headcount_spec (fun _ _ => Trial.early_lists) h

theorem census_late {L : List Trial} {n m : ℕ} (h : headcount (fun _ T => T) L = some (n,m)) :
    Classes (fun _ c => Trial.Late c) L n m := headcount_spec (fun _ _ => Trial.late_lists) h

end Eval

end PWS.LKStar.Hughes
