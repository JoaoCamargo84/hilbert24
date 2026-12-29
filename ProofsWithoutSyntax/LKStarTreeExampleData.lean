import ProofsWithoutSyntax.LKStarTreeExample
import ProofsWithoutSyntax.LKStarTreeEffect

noncomputable section
open scoped Classical

namespace PWS.LKStar.CutTree.Example

open Image PWS.LKStar.Formula
open Perm (Addr)

/-! # Original and residual sites for the two-cut example -/

abbrev lp := tag L [0]
abbrev mn := tag M [0]
abbrev mp := tag M [1]
abbrev rn := tag R [0]
abbrev aPos := tag M [2]
abbrev bPos := tag R [2]

def boundary := [tag L [1],tag L [2],aPos,tag M [3],tag R [1],bPos,tag R [3]]
def labels := [lit 0 true,lit 0 true,lit 1 false,lit 1 true,lit 0 false,lit 2 false,lit 2 true]

theorem external_at {v : Place} {x : Addr} {A : Formula} :
    diagram.Ω (tag v x) = some A ↔
      ctx v x = some A ∧ ∀ i b, (ends i b,address i b) ≠ (v,x) := by
  rw [Diagram.external_spec]
  constructor
  · rintro ⟨w,y,k,g,h⟩
    obtain ⟨rfl,rfl⟩ := tag_eq.mp k
    exact ⟨g,h⟩
  · exact fun ⟨g,h⟩ => ⟨v,x,rfl,g,h⟩

theorem external_list : Enumerates diagram.Ω boundary ∧
    boundary.map diagram.Ω = labels.map some := by
  have data : boundary.map diagram.Ω = labels.map some := by
    simp only [boundary,labels,aPos,bPos,List.map_cons,List.map_nil,List.cons.injEq,
      external_at]
    decide
  refine ⟨⟨by simp [boundary,aPos,bPos,L,M,R],?_⟩,data⟩
  intro z
  constructor
  · intro m
    have k : diagram.Ω z ∈ labels.map some := data ▸ List.mem_map_of_mem m
    obtain ⟨A,_,a⟩ := List.mem_map.mp k
    exact Option.ne_none_iff_exists'.mpr ⟨A,a.symm⟩
  · intro m
    obtain ⟨A,g⟩ := Option.ne_none_iff_exists'.mp m
    obtain ⟨v,x,rfl,h,n⟩ := Diagram.external_spec.mp g
    have k := roots v x (Option.ne_none_iff_exists'.mpr ⟨_,h⟩)
    change ∀ i b, (ends i b,address i b) ≠ (v,x) at n
    simp only [List.mem_cons, List.not_mem_nil,or_false] at k
    rcases v with _|(_|_) <;> rcases k with rfl|rfl|rfl|rfl <;>
      first | exact (Option.some_ne_none A (Eq.symm h)).elim |
        exact (n false false rfl).elim | exact (n false true rfl).elim |
        exact (n true false rfl).elim | exact (n true true rfl).elim |
        simp [boundary,aPos,bPos,L,M,R]

lemma at_home (s : State diagram) {v : Place} {x : Addr} {A : Formula}
    (m : diagram.Ω (tag v x) = some A) : (s.node v).Γ (tag v x) = some A := by
  rw [s.owns]
  obtain ⟨g,n⟩ := external_at.mp m
  apply Diagram.scope_at.mpr
  refine ⟨.refl _,fun i b k => ?_,g⟩
  exact (n i b (Prod.ext (tag_eq.mp k).1 (tag_eq.mp k).2)).elim

lemma has_a (s : State diagram) : (s.node M).Γ aPos = some (lit 1 false) :=
  at_home s (external_at.mpr (by decide))

lemma has_b (s : State diagram) : (s.node R).Γ bPos = some (lit 2 false) :=
  at_home s (external_at.mpr (by decide))

abbrev left := initial.node L
abbrev middle := initial.node M
abbrev right := initial.node R

theorem sizes (v : Place) : (initial.node v).size = 4 := initial_size v

theorem left_p : left.mass lp = 2 := by
  rw [Node.mass,initial_hits]
  rw [Nat.card_eq_fintype_card]
  decide

theorem middle_n : middle.mass mn = 1 := by
  rw [Node.mass,initial_hits]
  rw [Nat.card_eq_fintype_card]
  decide

theorem middle_p : middle.mass mp = 1 := by
  rw [Node.mass,initial_hits]
  rw [Nat.card_eq_fintype_card]
  decide

theorem right_n : right.mass rn = 1 := by
  rw [Node.mass,initial_hits]
  rw [Nat.card_eq_fintype_card]
  decide

theorem middle_a : middle.mass aPos = 1 := by
  rw [Node.mass,initial_hits]
  rw [Nat.card_eq_fintype_card]
  decide

theorem right_b : right.mass bPos = 1 := by
  rw [Node.mass,initial_hits]
  rw [Nat.card_eq_fintype_card]
  decide

theorem middle_feeds : Feeds middle.X mp mn := by
  change ∀ x y : Bool × Bool, tag M (slot M x.1 x.2) = tag M [1] →
    x ≠ y → x.1 = y.1 → tag M (slot M y.1 y.2) = tag M [0]
  simp only [tag_eq,true_and]
  decide

lemma middle_n_live : middle.Γ mn ≠ none :=
  Option.ne_none_iff_exists'.mpr ⟨_, initial.port (e:=e) (Finset.mem_univ _) true⟩

lemma middle_p_live : middle.Γ mp ≠ none :=
  Option.ne_none_iff_exists'.mpr ⟨_, initial.port (e:=f) (Finset.mem_univ _) false⟩

lemma a_live (s : State diagram) : (s.node M).Γ aPos ≠ none := by simp [has_a]
lemma b_live (s : State diagram) : (s.node R).Γ bPos ≠ none := by simp [has_b]

end PWS.LKStar.CutTree.Example
