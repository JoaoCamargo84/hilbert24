import ProofsWithoutSyntax.LKStarUnitEStepwiseLevel
import ProofsWithoutSyntax.LKStarUnitEStepwiseAround
import ProofsWithoutSyntax.LKStarUnitECompoundMeasure

/-! # Steps outside the strategy

The step relation of G8e can turn one cut of a packet and leave the
others as they are. The strategy never does this. A count of vertices
shows that the difference is real. For one literal cut of two four-vertex
proofs every phase has a result with eight vertices. A walk that turns
the inner cut alone ends in a proof with twelve. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Elementary (Panel Steps)

variable {A : Formula} {x y z : Slot} {f l m p q k d e : Rows} {w t : Marks} {R : Cut}
  {a b c r r' : Code} {L M N K : Seq} {u : List Label} {n : ℕ} {s : Bool}

/-! ## Counting the ends of a row -/

/-- The number of ends that are drawn at a socket. -/
def wires (x : Slot) : ℕ := x.draw.support.card
def total (l : Rows) : ℕ := (l.map wires).sum

/-- The number of ends below the marks. -/
def owed (w : Marks) : ℕ := (w.map fun t => if t.2 then wires t.1 else 0).sum

@[simp] lemma total_nil : total [] = 0 := rfl
@[simp] lemma total_cons : total (x::l) = wires x + total l := rfl
@[simp] lemma total_app : total (l ++ m) = total l + total m := by simp [total]
@[simp] lemma owed_nil : owed [] = 0 := rfl
@[simp] lemma owed_true : owed ((x,true)::w) = wires x + owed w := rfl
@[simp] lemma owed_false : owed ((x,false)::w) = owed w := by simp [owed]
@[simp] lemma owed_app : owed (w ++ t) = owed w + owed t := by simp [owed]
@[simp] lemma owed_quiet (l : Rows) : owed (quiet l) = 0 := by
  induction l with
  | nil => rfl
  | cons x l i => exact owed_false.trans i

@[simp] lemma wires_gap (A : Formula) : wires (gap A) = 0 := rfl

@[simp] lemma wires_atom (a : ℕ) (s : Bool) (i : ℕ) : wires (hit (atom a s i)) = 1 := by
  simp [wires,Graft.atom_support]

lemma wires_add (h : AddCell x y z) : wires z = wires x + wires y := by
  rw [wires,h.draw,support_merge,Multiset.card_add]; rfl

@[simp] lemma wires_rename (g : ℕ → ℕ) (x : Slot) : wires (x.rename g) = wires x := by
  rw [wires,rename_draw]
  simp [wires,support,Graph.rename]

@[simp] lemma tag_wires (g : ℕ → ℕ) (l : Rows) : (tag g l).map wires = l.map wires := by
  simp [tag,Function.comp_def]

@[simp] lemma total_tag (g : ℕ → ℕ) (l : Rows) : total (tag g l) = total l :=
  congrArg List.sum (tag_wires g l)

lemma ends_total (l : Rows) : (ends l).card = total l := by
  induction l with
  | nil => rfl
  | cons x l i => rw [ends_cons,Multiset.card_add,i]; rfl

lemma fold_wires {g : Rows} {i j : ℕ} (h : Fold d e k) (a : d.map wires = g.map (i * wires ·))
    (b : e.map wires = g.map (j * wires ·)) : k.map wires = g.map ((i+j) * wires ·) := by
  induction h generalizing g with
  | nil => cases g <;> [rfl; cases a]
  | cons c _ ih =>
    cases g with
    | nil => cases a
    | cons v g =>
      obtain ⟨a,a'⟩ := List.cons.inj a
      obtain ⟨b,b'⟩ := List.cons.inj b
      rw [List.map_cons,List.map_cons,ih a' b',wires_add c,a,b,Nat.add_mul]

lemma total_scaled {i : ℕ} (h : k.map wires = f.map (i * wires ·)) :
    total k = i * total f := by
  rw [total,h]
  clear h
  induction f with
  | nil => rfl
  | cons x f j => rw [List.map_cons,List.sum_cons,j,total_cons,Nat.mul_add]

/-! ## A literal phase -/

def Atoms (L : Seq) : Prop := ∀ B ∈ L, ∃ a s, B = lit a s

/-- The receiver keeps its ends, and each marked one is exchanged for the
ends at the opposite port. The template is copied once for each mark. -/
theorem Sweep.count (h : Sweep forest R (lit n s) z f w p k) (o : Atoms (ctx (input w))) :
    total p + 2 * owed w = total (input w) + owed w * wires z ∧
      k.map wires = f.map (owed w * wires ·) := by
  generalize eq : lit n s = B at h
  induction h with
  | one i =>
    refine ⟨by simp [forest,input],?_⟩
    simp only [owed_false,owed_nil,Nat.zero_mul]
    simp [blanks,ctx,Function.comp_def]
  | ax a i =>
    refine ⟨by simp [forest,input],?_⟩
    simp only [owed_false,owed_nil,Nat.zero_mul]
    simp [blanks,ctx,Function.comp_def]
  | plugL i e | plugR i e =>
    constructor
    · simp only [forest,input_cons,total_cons,total_nil,owed_true,owed_false,owed_nil,wires_atom]
      simp [input]; omega
    · simp [forest]
  | @perm w t l m d r _ i =>
    have g : w.Perm t := by
      obtain ⟨_,_,p,-,rfl,rfl,-⟩ := r
      exact p.map _
    have v : (input w).Perm (input t) := g.map _
    have i := i fun B m => o B ((v.map _).mem_iff.mp m)
    have a : owed w = owed t := (g.map _).sum_eq
    have b : total (input w) = total (input t) := (v.map _).sum_eq
    have c : total l = total m := (r.spec.1.map _).sum_eq
    rwa [a,b,c] at i
  | gap B _ i =>
    have i := i fun B m => o B (List.mem_cons_of_mem _ m)
    simpa using i
  | par =>
    obtain ⟨_,_,e⟩ := o _ (List.mem_cons_self ..)
    cases (par_ty ..).symm.trans e
  | sum e g _ i =>
    have h := wires_add e
    have h' := wires_add g
    have t := AddCell.types e
    have i := i fun B m => o B (by
      simp only [input_cons,ctx_cons,List.mem_cons] at m ⊢
      rcases m with rfl|rfl|m
      · exact .inl t.2.symm
      · exact .inl (t.1.symm.trans t.2.symm)
      · exact .inr m)
    simp only [input_cons,total_cons,owed_false] at i ⊢
    exact ⟨by omega,i.2⟩
  | split e _ i =>
    have h := wires_add e
    have t := AddCell.types e
    have i := i fun B m => o B (by
      simp only [input_cons,ctx_cons,List.mem_cons] at m ⊢
      rcases m with rfl|rfl|m
      · exact .inl t.2.symm
      · exact .inl (t.1.symm.trans t.2.symm)
      · exact .inr m)
    simp only [input_cons,total_cons,owed_true] at i ⊢
    rw [h]
    simpa only [Nat.add_assoc] using i
  | mix _ _ g i j =>
    obtain ⟨rfl,g⟩ := g
    obtain ⟨i,i'⟩ := i fun B m => o B (by simp [m])
    obtain ⟨j,j'⟩ := j fun B m => o B (by simp [m])
    constructor
    · simp only [total_app,total_tag,input_app,owed_app,Nat.add_mul]
      omega
    · rw [owed_app]
      exact fold_wires g (by simpa using i') (by simpa using j')
  | tensor =>
    obtain ⟨_,_,e⟩ := o _ (List.mem_cons_self ..)
    cases e
  | fire e => cases eq.trans e.symm

lemma receive_count (h : Receive forest R x l y m p q) (e : x.ty = lit n s)
    (o : Atoms (ctx l)) : total p + wires x = total l + wires x * wires y ∧
      q.map wires = m.map (wires x * wires ·) := by
  obtain ⟨-,h⟩ := h
  rw [e] at h
  have t := Sweep.count h (by
    intro B m
    simp only [input_cons,input_quiet,ctx_cons,List.mem_cons] at m
    rcases m with rfl|m
    · exact ⟨_,_,e⟩
    · exact o B m)
  simp only [owed_true,owed_quiet,input_cons,input_quiet,total_cons,Nat.add_zero] at t
  exact ⟨by omega,t.2⟩

/-- Two live literal ports. The two orientations have the same number of
ends when both sides have as many ends at the port as elsewhere. -/
theorem calculate_count (h : Calculate forest x l y m p q) (e : x.ty = lit n s)
    (g : y.ty = x.ty.dual) (o : Atoms (ctx l)) (o' : Atoms (ctx m)) (hx : wires x ≠ 0)
    (hy : wires y ≠ 0) :
    total p + total q + wires x = total l + wires x * (wires y + total m) ∨
    total p + total q + wires y = total m + wires y * (wires x + total l) := by
  unfold Calculate at h
  rw [e] at h
  change Round forest (run forest 0) x l y m p q at h
  cases h with
  | erase h => cases h <;> [exact (hx rfl).elim; exact (hy rfl).elim]
  | left _ _ h =>
    obtain ⟨a,b⟩ := receive_count h e o
    have b := total_scaled b
    left
    rw [b,Nat.mul_add]
    omega
  | right _ _ h =>
    obtain ⟨a,b⟩ := receive_count h (g.trans (congrArg dual e)) o'
    have b := total_scaled b
    right
    rw [b,Nat.mul_add]
    omega

/-! ## Counting the vertices of a code -/

/-- Two drawings of one proof have the same number of ends. -/
theorem rep_total (h : Rep r l) (g : Rep r m) (e : ctx l = ctx m) : total l = total m := by
  have key : ∀ {L : Seq} (i : ctx l = L) (j : ctx m = L), total l = total m := by
    rintro L rfl j
    have v := boundary (Perm.nice_roots (ctx l).length) (Perm.roots_length (ctx l).length)
    have a := (h.view v).card v.enum.1 h.sound
    have b := (write_paper v h.free j g).card v.enum.1 g.sound
    rw [← ends_total,← ends_total,← a,b]
  exact key rfl e.symm

/-! ## Results of the strategy -/

lemma calculate_run (ha : Rep a (x::l)) (hb : Rep b (y::m)) (e : y.ty = x.ty.dual)
    (t : Calculate forest x l y m p q) :
    ∃ u r, Run Go u (.cut x.ty (ctx l) (ctx m) a b) (.done r) ∧ Rep r (p ++ q) := by
  rw [← graph_forest] at t
  obtain ⟨_,g⟩ := run_of_steps (Elementary.calculate_steps t)
  obtain ⟨u,r,g,_,h⟩ := complete_right g (Match.entry ha hb e)
  exact ⟨u,r,g,h⟩

/-- The vertices of any result of a literal phase. -/
theorem run_count (ha : Rep a (x::l)) (hb : Rep b (y::m)) (g : y.ty = x.ty.dual)
    (e : x.ty = lit n s) (o : Atoms (ctx l)) (o' : Atoms (ctx m)) (hx : wires x ≠ 0)
    (hy : wires y ≠ 0) (j : Run Go u (.cut x.ty (ctx l) (ctx m) a b) (.done r))
    (h : Rep r k) (i : ctx k = ctx l ++ ctx m) :
    total k + wires x = total l + wires x * (wires y + total m) ∨
    total k + wires y = total m + wires y * (wires x + total l) := by
  obtain ⟨v,p,q,t,_,rr⟩ := complete_left j (Match.entry ha hb g)
  have t := Elementary.steps_iff.mp t.steps
  rw [graph_forest] at t
  obtain ⟨c,c',_⟩ := calculate_safe t g ha.sound hb.sound
  rw [rep_total h rr (by rw [i,ctx_app,c,c']),total_app]
  exact calculate_count t e g o o' hx hy

/-! ## The example -/

namespace Turned

open PWS.LKStar.Units.Structural.Compound.Examples (pn pp)

abbrev X := lit 0 false

/-- Two axioms on X, first with separate copies of X. -/
abbrev pair : Code := .ex (.seq .swap (.keep .swap)) (.ctr
  (.ex (.seq .swap (.seq (.keep (.keep .swap)) (.keep .swap))) (.mix 2 (.ax 0) (.ax 0))))
abbrev first : Code := .ctr pair
abbrev second : Code := .ex .swap first

def both (x y : Slot) (e : x.ty = y.ty) : Slot := (AddCell.exists e).choose

lemma both_add (e : x.ty = y.ty) : AddCell x y (both x y e) := (AddCell.exists e).choose_spec

abbrev neg : Slot := both (pn 0) (pn 1) rfl
abbrev pos : Slot := both (pp 0) (pp 1) rfl

lemma rep_mix : Rep (.mix 2 (.ax 0) (.ax 0)) [pp 0,pn 0,pp 1,pn 1] := by
  have a (i : ℕ) : Rep (.ax 0) [pp i,pn i] := (Paint.ax 0 i).rep (Sound.ax 0 i)
  refine (a 0).mix (a 1) ?_
  simp [Graft.atom_support,show ends ([] : Rows) = 0 from rfl]

lemma rep_pair : Rep pair [pp 0,pp 1,neg] :=
  ((rep_mix.ex (.seq .swap (.seq (.keep (.keep .swap)) (.keep .swap)))).ctr
    (both_add (x:=pn 0) (y:=pn 1) rfl)).ex (.seq .swap (.keep .swap))

lemma rep_first : Rep first [pos,neg] := rep_pair.ctr (both_add (x:=pp 0) (y:=pp 1) rfl)
lemma rep_second : Rep second [neg,pos] := rep_first.ex .swap

@[simp] lemma wires_pp (i : ℕ) : wires (pp i) = 1 := wires_atom 0 false i
@[simp] lemma wires_pn (i : ℕ) : wires (pn i) = 1 := wires_atom 0 true i
@[simp] lemma wires_neg : wires neg = 2 := (wires_add (both_add (x:=pn 0) (y:=pn 1) rfl)).trans (by simp)
@[simp] lemma wires_pos : wires pos = 2 := (wires_add (both_add (x:=pp 0) (y:=pp 1) rfl)).trans (by simp)

lemma ty_neg : neg.ty = X.dual := (both_add (x:=pn 0) (y:=pn 1) rfl).types.2
lemma ty_pos : pos.ty = X := (both_add (x:=pp 0) (y:=pp 1) rfl).types.2

lemma atoms_pos : Atoms [X] := by simp [Atoms]
lemma atoms_neg : Atoms [X.dual] := by simp [Atoms,dual]
lemma port_pair : neg.ty = pos.ty.dual := ty_neg.trans (congrArg dual ty_pos).symm

/-- Every result of the strategy has eight vertices. -/
theorem eight (g : Run Go u (.cut X [X.dual] [X] first second) (.done r)) (h : Rep r k)
    (i : ctx k = [X.dual,X]) : total k = 8 := by
  have e : ctx [neg] = [X.dual] := by rw [ctx_cons,ctx_nil,ty_neg]
  have e' : ctx [pos] = [X] := by rw [ctx_cons,ctx_nil,ty_pos]
  have t := run_count (u:=u) (r:=r) (k:=k) (n:=0) (s:=false) (x:=pos) (l:=[neg]) (y:=neg)
    (m:=[pos]) rep_first rep_second port_pair ty_pos (by rw [e]; exact atoms_neg)
    (by rw [e']; exact atoms_pos) (by simp) (by simp) (by rw [e,e',ty_pos]; exact g) h
    (by rw [e,e']; exact i)
  simp only [total_cons,total_nil,wires_neg,wires_pos] at t
  omega

/-- One phase in which the second operand receives. -/
lemma turned_phase (ha : Rep a (x::l)) (hb : Rep b (y::m)) (g : y.ty = x.ty.dual)
    (e : x.ty = lit n s) (o : Atoms (ctx m)) (hx : wires x ≠ 0) (hy : wires y ≠ 0) :
    ∃ u r p q, Run Go u (.cut x.ty (ctx l) (ctx m) a b) (.done r) ∧ Rep r (p ++ q) ∧
      ctx p = ctx l ∧ ctx q = ctx m ∧ p.map wires = l.map (wires y * wires ·) ∧
      total q + wires y = total m + wires y * wires x := by
  have e' : y.ty = lit n (!s) := g.trans (congrArg dual e)
  obtain ⟨q,p,h⟩ := Receive.total (run_correct 0).1 (run_correct 0).2
    (by rw [e']; exact Nat.lt_succ_self 1) (turn g) hb.sound ha.sound (by rw [e']; trivial)
    (fun k => hy (by cases y <;> [rfl; cases k])) (fun k => hx (by cases x <;> [rfl; cases k]))
  have t : Calculate forest x l y m p q := by
    unfold Calculate
    rw [e]
    exact .right (fun k => hx (by cases x <;> [rfl; cases k]))
      (fun k => hy (by cases y <;> [rfl; cases k])) h
  obtain ⟨u,r,j,i⟩ := calculate_run ha hb g t
  obtain ⟨c,c',_⟩ := calculate_safe t g ha.sound hb.sound
  obtain ⟨v,v'⟩ := receive_count h e' o
  exact ⟨u,r,p,q,j,i,c,c',v',v⟩

/-- One phase in which the first operand receives. -/
lemma straight_phase (ha : Rep a (x::l)) (hb : Rep b (y::m)) (g : y.ty = x.ty.dual)
    (e : x.ty = lit n s) (o : Atoms (ctx l)) (hx : wires x ≠ 0) (hy : wires y ≠ 0) :
    ∃ u r p q, Run Go u (.cut x.ty (ctx l) (ctx m) a b) (.done r) ∧ Rep r (p ++ q) ∧
      ctx p = ctx l ∧ ctx q = ctx m ∧ q.map wires = m.map (wires x * wires ·) ∧
      total p + wires x = total l + wires x * wires y := by
  obtain ⟨p,q,h⟩ := Receive.total (run_correct 0).1 (run_correct 0).2
    (by rw [e]; exact Nat.lt_succ_self 1) g ha.sound hb.sound (by rw [e]; trivial)
    (fun k => hx (by cases x <;> [rfl; cases k])) (fun k => hy (by cases y <;> [rfl; cases k]))
  have t : Calculate forest x l y m p q := by
    unfold Calculate
    rw [e]
    exact .left (fun k => hx (by cases x <;> [rfl; cases k]))
      (fun k => hy (by cases y <;> [rfl; cases k])) h
  obtain ⟨u,r,j,i⟩ := calculate_run ha hb g t
  obtain ⟨c,c',_⟩ := calculate_safe t g ha.sound hb.sound
  obtain ⟨v,v'⟩ := receive_count h e o
  exact ⟨u,r,p,q,j,i,c,c',v',v⟩

lemma free_second : Free second (X.dual::[X]) := by
  have h := rep_second.free
  rwa [ctx_cons,ctx_cons,ctx_nil,ty_neg,ty_pos] at h

lemma free_pair : Free pair (X::([X]++[X.dual])) := by
  have h := rep_pair.free
  rwa [ctx_cons,ctx_cons,ctx_cons,ctx_nil,ty_neg] at h

/-- The mark is copied to both occurrences. The packet consists of two
cuts, one inside the other. -/
lemma open_packet : Step true [X.dual,X] (.cut X first second)
    ((Code.cut X (.cut X pair second) second).collect 1 1) := by
  have h := Step.layer (w:=port X [X.dual]) (A:=X) (p:=first) (Q:=second) (D:=[X])
    (r:=packet X [X] second ((X,true)::(X,true)::[(X.dual,false)]) pair)
    (by simp [port,Charged]) (Judges.ctr free_pair) free_second (.split [(X.dual,false)] pair)
    (packet_typed (by simp [Charged]) free_pair free_second)
  rw [packet_port] at h
  exact h

/-- The place of the inner cut, and the place of the outer one. -/
lemma inner_place : Nest [X,X.dual,X] [X.dual,X]
    (fun p => (Code.cut X p second).collect 1 1) :=
  Nest.collect (L:=[X.dual]) (D:=[X]) (E:=[])
    ((Nest.nil (N:=X::[X.dual,X])).snoc (.cutL free_second.admitCuts))

lemma outer_place : Nest [X.dual,X,X] [X.dual,X] (fun p => p.collect 1 1) :=
  Nest.collect (L:=[X.dual]) (D:=[X]) (E:=[]) Nest.nil

/-- Turn the inner cut and not the outer one. The result has twelve
vertices. -/
theorem twelve : ∃ r k, Gentzen.Progress [X.dual,X] (.cut X first second) r ∧ Rep r k ∧
    ctx k = [X.dual,X] ∧ total k = 12 := by
  have e : ctx [neg] = [X.dual] := by rw [ctx_cons,ctx_nil,ty_neg]
  have e' : ctx [pos] = [X] := by rw [ctx_cons,ctx_nil,ty_pos]
  obtain ⟨u₁,c,p₁,q₁,g₁,h₁,i₁,j₁,w₁,t₁⟩ := turned_phase (n:=0) (s:=false) (x:=pp 0)
    (l:=[pp 1,neg]) (y:=neg) (m:=[pos]) rep_pair rep_second ty_neg rfl
    (by rw [e']; exact atoms_pos) (by simp) (by simp)
  have i₁ : ctx p₁ = [X,X.dual] := i₁.trans (by rw [ctx_cons,e]; rfl)
  obtain ⟨v,_,rfl,hv,i₁⟩ := ctx_head i₁
  obtain ⟨v',_,rfl,hv',i₁⟩ := ctx_head i₁
  obtain rfl : _ = [] := List.map_eq_nil_iff.mp i₁
  simp only [List.map_cons,List.map_nil,wires_pp,wires_neg,List.cons.injEq,and_true] at w₁
  obtain ⟨s₁,s₁'⟩ := w₁
  simp only [total_cons,total_nil,wires_neg,wires_pos,wires_pp] at t₁
  have eq : ctx (v'::q₁) = [X.dual,X] := by rw [ctx_cons,j₁,e',hv']
  obtain ⟨u₂,r,p₂,q₂,g₂,h₂,i₂,j₂,w₂,t₂⟩ := straight_phase (n:=0) (s:=false) (x:=v)
    (l:=v'::q₁) (y:=neg) (m:=[pos]) h₁ rep_second (ty_neg.trans (congrArg dual hv).symm) hv
    (by rw [eq]; simp [Atoms,dual]) (by omega) (by simp)
  obtain ⟨a₁,_,rfl,ha₁,i₂⟩ := ctx_head (i₂.trans eq)
  obtain ⟨a₂,_,rfl,ha₂,i₂⟩ := ctx_head i₂
  obtain rfl : _ = [] := List.map_eq_nil_iff.mp i₂
  obtain ⟨b₁,_,rfl,hb₁,j₂⟩ := ctx_head (j₂.trans e')
  obtain rfl : _ = [] := List.map_eq_nil_iff.mp j₂
  obtain ⟨z,hz⟩ := AddCell.exists (x:=a₂) (y:=b₁) (ha₂.trans hb₁.symm)
  have fin := Rep.collect (l:=[a₁]) (d:=[a₂]) (e:=[b₁]) (f:=[]) h₂ (.cons hz .nil)
  refine ⟨r.collect 1 1,[a₁,z],?_,fin,?_,?_⟩
  · obtain ⟨-,a⟩ := nest_phase (A:=X) (L:=[X,X.dual]) (M:=[X]) inner_place free_pair free_second
      (by rw [e',ctx_cons,e] at g₁; exact g₁)
    obtain ⟨-,b⟩ := nest_phase (A:=X) (L:=[X.dual,X]) (M:=[X]) outer_place
      (by have := h₁.free; simpa only [List.cons_append,List.nil_append,ctx_cons,hv,eq] using! this)
      free_second (by rw [eq,e',hv] at g₂; exact g₂)
    exact (b.before a.walk).before (.one open_packet)
  · rw [ctx_cons,ctx_cons,ctx_nil,ha₁,hz.types.2,ha₂]
  · simp only [total_cons,total_nil,wires_add hz] at t₂ ⊢
    simp only [List.map_cons,List.map_nil,wires_pos,List.cons.injEq,and_true] at w₂
    rw [s₁,wires_neg] at t₂
    omega

/-- The walk is made of typed steps of G8e and one of them is directed.
No completed run of the strategy has its result. -/
theorem outside : ∃ r, Free r [X.dual,X] ∧
    Gentzen.Progress [X.dual,X] (.cut X first second) r ∧
    ∀ u r', Run Go u (.cut X [X.dual] [X] first second) (.done r') →
      ¬ Convert [X.dual,X] r' r := by
  obtain ⟨r,k,w,h,i,t⟩ := twelve
  refine ⟨r,i ▸ h.free,w,fun u r' g c => ?_⟩
  have h := h.change (by rw [i]; exact c.symm)
  rw [eight g h i] at t
  cases t

/-- The same for the large relation of G8e, for all displays of the two
operands. -/
theorem no_solve : ∃ r, Free r [X.dual,X] ∧
    Gentzen.Progress [X.dual,X] (.cut X first second) r ∧
    ∀ {a b r'}, Convert (X::[X.dual]) first a → Convert (X.dual::[X]) second b →
      Solve X [X.dual] [X] a b r' → ¬ Convert [X.dual,X] r' r := by
  obtain ⟨r,f,w,h⟩ := outside
  refine ⟨r,f,w,fun {a b r'} ha hb s c => ?_⟩
  obtain ⟨u,r₁,g,e⟩ := run_of_solve ha.dst hb.dst s
  exact h _ r₁ (.cons (.exposeL ha) (.cons (.exposeR hb) g.unfair)) (e.trans c)

end Turned

/-- The least that a correspondence with all typed steps of G8e would
have to satisfy. A step is answered by moves of the box, and a returned
proof has the drawing to which the box returns. -/
structure Unrestricted (R : Code → Panel → Prop) : Prop where
  forward : ∀ {i L p q a}, R p a → Step i L p q → ∃ b, Steps a b ∧ R q b
  exit : ∀ {r a L}, R r a → Free r L → ∃ l m, Steps a (.val l m) ∧ Rep r (l ++ m)

lemma Unrestricted.walk {R : Code → Panel → Prop} (E : Unrestricted R) {p q : Code}
    {a : Panel} (w : Walk L p q) (h : R p a) : ∃ b, Steps a b ∧ R q b := by
  induction w generalizing a with
  | refl => exact ⟨a,.refl,h⟩
  | one s => exact E.forward h s
  | trans _ _ i j =>
    obtain ⟨b,s,h⟩ := i h
    obtain ⟨c,t,h⟩ := j h
    exact ⟨c,s.trans t,h⟩

open Turned in
/-- No relation satisfies the two clauses at this entry. So the moves of
the strategy have to be defined on their own. -/
theorem no_unrestricted {R : Code → Panel → Prop} (E : Unrestricted R) :
    ¬ R (.cut X Turned.first Turned.second) (.cut (rank X) pos [neg] neg [pos]) := by
  intro h
  obtain ⟨r,k,⟨_,_,w,s,w'⟩,g,i,t⟩ := twelve
  obtain ⟨a,s₁,h⟩ := E.walk w h
  obtain ⟨b,s₂,h⟩ := E.forward h s
  obtain ⟨c,s₃,h⟩ := E.walk w' h
  obtain ⟨p,q,s₄,h⟩ := E.exit h g.free
  have s₅ : Steps (.cut (rank pos.ty) pos [neg] neg [pos]) (.val p q) := by
    rw [ty_pos]
    exact ((s₁.trans s₂).trans s₃).trans s₄
  have t' := Elementary.steps_iff.mp s₅
  rw [graph_forest] at t'
  obtain ⟨e,e',_⟩ := calculate_safe t' port_pair rep_first.sound rep_second.sound
  have o := calculate_count t' ty_pos port_pair (by rw [ctx_cons,ctx_nil,ty_neg]; exact atoms_neg)
    (by rw [ctx_cons,ctx_nil,ty_pos]; exact atoms_pos) (by simp) (by simp)
  have z := rep_total g h (by rw [i,ctx_app,e,e',ctx_cons,ctx_cons,ctx_nil,ty_neg,ty_pos]; rfl)
  simp only [total_cons,total_nil,wires_neg,wires_pos] at o
  rw [total_app] at z
  omega

end PWS.LKStar.Units.Structural.Stepwise
