import ProofsWithoutSyntax.LKStarUnitEGentzenStrategy
import ProofsWithoutSyntax.LKStarUnitEGentzenBanks

/-! Fixed occurrence routing in either direction. The exchange on inputs
determines the exchange on the residual, even among identical formulas. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

variable {w t : Mask} {a b : Marks} {A B : Formula} {L M : Seq}
  {l m d : Rows} {s : Shuffle} {p : Code}

@[simp] lemma src_app : source (w ++ t) = source w ++ source t := List.map_append
@[simp] lemma src_len : (source w).length = w.length := List.length_map _
@[simp] lemma src_cons {j : Bool} : source ((A,j)::w) = A::source w := rfl
@[simp] lemma src_ex : source (s.act w) = s.act (source w) := s.map _ _
@[simp] lemma rest_app : rest (w ++ t) = rest w ++ rest t := List.filterMap_append
@[simp] lemma rest_false : rest ((A,false)::w) = A :: rest w := rfl
@[simp] lemma rest_true : rest ((A,true)::w) = rest w := rfl
@[simp] lemma src_port (A : Formula) (L : Seq) : source (port A L) = A::L := by
  simp [source,port,Function.comp_def]
@[simp] lemma rest_port (A : Formula) (L : Seq) : rest (port A L) = L := by
  induction L with
  | nil => rfl
  | cons x l i => exact congrArg (List.cons x) i

lemma rest_ex (s : Shuffle) (w : Mask) :
    (s.residual (flags w)).act (rest w) = rest (s.act w) := by
  have e : (fun x : Formula × Bool => (if x.2 then none else some x.1).isNone) = Prod.snd := by
    funext x; rcases x with ⟨_,_|_⟩ <;> rfl
  have k := s.filterMap (fun x : Formula × Bool => if x.2 then none else some x.1) w
  rw [e] at k
  exact k

lemma route_act (s : Shuffle) (w : Mask) (D : Seq) :
    (route s w).act (rest w ++ D) = rest (s.act w) ++ D := by
  rw [route,Shuffle.front_append,rest_ex]

def pattern (a : Marks) : Mask := a.map (fun x => (x.1.ty,x.2))

@[simp] lemma pattern_cons {x : Slot} {j : Bool} : pattern ((x,j)::a) = (x.ty,j)::pattern a := rfl
@[simp] lemma pattern_app : pattern (a ++ b) = pattern a ++ pattern b := List.map_append
@[simp] lemma pattern_len : (pattern a).length = a.length := List.length_map _
@[simp] lemma pattern_ex : pattern (s.act a) = s.act (pattern a) := s.map _ _
@[simp] lemma input_ex : input (s.act a) = s.act (input a) := s.map _ _
@[simp] lemma input_len : (input a).length = a.length := List.length_map _
@[simp] lemma source_pattern : source (pattern a) = ctx (input a) := by
  simp [source,pattern,ctx,input,Function.comp_def]
@[simp] lemma rest_pattern : rest (pattern a) = ctx (stay a) := by
  induction a with
  | nil => rfl
  | cons x a i =>
    rcases x with ⟨y,_|_⟩ <;> simp [i]

@[simp] lemma pattern_port (x : Slot) (l : Rows) :
    pattern ((x,true)::quiet l) = port x.ty (ctx l) := by
  simp [port,pattern,quiet,ctx,Function.comp_def]

lemma ticket_action {u : List Ticket} (i : ∀ x ∈ u, Fits x) (s : Shuffle) :
    (s.residual (flags (pattern (u.map Prod.fst)))).act (u.filterMap Prod.snd) =
      (s.act u).filterMap Prod.snd := by
  have e : flags (pattern (u.map Prod.fst)) = u.map (fun x => x.2.isNone) := by
    simp only [flags,pattern,List.map_map]
    apply List.map_congr_left
    rintro ⟨⟨x,b⟩,_|y⟩ m
    · exact i _ m
    · exact (show b = false ∧ _ from i _ m).1
  rw [e,Shuffle.filterMap]

lemma route_of_ex (s : Shuffle) (e : ctx l = ctx (stay a)) :
    Route a (s.act a) l ((s.residual (flags (pattern a))).act l) := by
  obtain ⟨u,i,rfl,rfl⟩ := get_tickets e
  exact ⟨u,s.act u,s.perm _,i,rfl,s.map _ _,rfl,(ticket_action i s).symm⟩

lemma route_word (h : Route a b l m) :
    ∃ s : Shuffle, s.act a = b ∧ (s.residual (flags (pattern a))).act l = m := by
  obtain ⟨u,v,k,i,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm k
  exact ⟨s,(s.map _ _).symm,ticket_action i s⟩

lemma Rep.route (h : Rep p (l ++ d)) (w : Mask) (a : (rest w).length = l.length)
    (s : Shuffle) : Rep (.ex (Gentzen.route s w) p)
      ((s.residual (flags w)).act l ++ d) := by
  have k := h.ex (Gentzen.route s w)
  unfold Gentzen.route at *
  rw [a,Shuffle.front_append] at k
  rw [a]
  exact k

end PWS.LKStar.Units.Structural.Gentzen
