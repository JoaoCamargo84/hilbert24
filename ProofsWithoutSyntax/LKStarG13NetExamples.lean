import ProofsWithoutSyntax.LKStarG13NetSlim
import ProofsWithoutSyntax.LKStarG13ProcExamples

/-!
# G13 I4: examples with ⊤

* `Tests`: the criterion accepts a single ⊤ and ⊤ ∧ ⊤, and it rejects a witness of p ∧ ¬p with one link.
* `Copied.arbitrary_subnets`: if a contraction may copy any subnet, it can copy a root ⊤. The result
  is a proof only if ⊤ may be contracted. The kingdom does not contain this ⊤.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Net

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val andVal)
open PWS.LKStar.Units.Structural.Compound (Cell Rows live Sound View FitsAt Frame Target realize plain_rows
  panels)
open PWS.LKStar.Units.Structural.Compound.Cell (gap hit)
open PWS.LKStar.Units.Structural.Wide (bag Raw Enumerates truth atom Link)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Plain)
open PWS.LKStar.McKinley (Within copy twice number fresh put)
open PWS.LKStar.Hughes (terms_ext)
open PWS.LKStar.Units.Structural.G13.Whole (seqOf seqOf_target seqOf_enum)

/-! ## The criterion -/

namespace Tests

/-- A single ⊤ is correct. -/
theorem top : Correct [truth (0 : ℕ)] := by
  obtain ⟨name,r⟩ := (Sound.one (0 : ℕ)).raw
  exact (correct_iff r.distinct (fun v m => (labelled_iff v.1 v.2).mp (r.labels v m)) r.paired).mpr r.nice

/-- A witness of ⊤ ∧ ⊤ with two wires is correct. -/
theorem tops : Correct [andVal (truth (0 : ℕ)) (truth 1)] := by
  have s : Sound [hit (andVal (truth (0 : ℕ)) (truth 1))] :=
    (Sound.one (0 : ℕ)).tensor (Sound.one 1) (by
      simp [Multiset.disjoint_left,Compound.ends,Wide.bag,live,Compound.Cell.val])
  obtain ⟨name,r⟩ := s.raw
  exact (correct_iff r.distinct (fun v m => (labelled_iff v.1 v.2).mp (r.labels v m)) r.paired).mpr r.nice

/-- The links of a forest, read from its witnesses. -/
lemma link_iff {l : List (Val ℕ)} {u v : Token ℕ} : Link l u v ↔
    ∃ P, Tens l P ∧ (u ∈ P.1 ∧ v ∈ P.2 ∨ u ∈ P.2 ∧ v ∈ P.1) := by
  have e (v : Val ℕ) : LKStar.Image.graph (wearV v) = Wide.graph v := extract_wear v.1 v.2
  have : Link l u v ↔ LKStar.Image.Link (l.map wearV) u v := by
    constructor
    · rintro ⟨a,m,h⟩
      exact ⟨wearV a,List.mem_map_of_mem m,by rw [e]; exact h⟩
    · rintro ⟨a,m,h⟩
      obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
      exact ⟨b,k,by rw [← e]; exact h⟩
  rw [this,McKinley.link_iff_side]
  rfl

/-- The net of ⊢ p ∧ ¬p with one link and one witness. -/
abbrev bad : List (Val ℕ) := [andVal (atom 0 false 0) (atom 0 true 0)]

lemma bad_link {u v : Token ℕ} : Link bad u v ↔ u = (0,false) ∧ v = (0,true) ∨ u = (0,true) ∧ v = (0,false) := by
  have t {P : McKinley.Arm ℕ} : Tens bad P ↔ P = ({(0,false)},{(0,true)}) := by
    constructor
    · rintro ⟨v,m,h⟩
      obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
      obtain rfl := List.mem_singleton.mp k
      rcases arms_and.mp h with h|h|h
      · exact h
      · exact h.elim
      · exact h.elim
    · rintro rfl
      exact ⟨_,List.mem_map_of_mem (List.mem_singleton_self _),arms_and.mpr (.inl rfl)⟩
  rw [link_iff]
  constructor
  · rintro ⟨P,h,k⟩
    obtain rfl := t.mp h
    simpa using k
  · intro h
    exact ⟨_,t.mpr rfl,by simpa using h⟩

/-- A witness of p ∧ ¬p whose arms are joined by a link is not correct. -/
theorem loop : ¬ Correct bad := by
  have b : bag bad = {(0,false),(0,true)} := by
    change (andVal _ _).toks + 0 = _
    rw [add_zero,toks_and]; rfl
  have nm : ∀ v ∈ bad, Named (fun _ => some 0) v.1 v.2 := by
    intro v m
    obtain rfl := List.mem_singleton.mp m
    intro w k
    obtain rfl := Multiset.mem_singleton.mp k
    exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have pd : Wide.Paired (fun _ => some 0) bad := by
    intro u m _
    rw [b] at m ⊢
    rcases Multiset.mem_cons.mp m with rfl|m
    · simp [Ports.flip]
    · obtain rfl := Multiset.mem_singleton.mp m
      simp [Ports.flip]
  rw [correct_iff (by rw [b]; decide) nm pd]
  intro n
  refine n {(0,false),(0,true)} ⟨_,.inl rfl⟩ ?_ ?_
  · rintro u (rfl|rfl)
    · exact .inr rfl
    · exact .inl rfl
  · rintro u (rfl|rfl)
    · refine ⟨(0,true),⟨.inr rfl,bad_link.mpr (.inl ⟨rfl,rfl⟩)⟩,?_⟩
      rintro v ⟨-,h⟩
      simpa using bad_link.mp h
    · refine ⟨(0,false),⟨.inl rfl,bad_link.mpr (.inr ⟨rfl,rfl⟩)⟩,?_⟩
      rintro v ⟨-,h⟩
      simpa using bad_link.mp h

end Tests

/-! ## A root ⊤ in the copied subnet -/

namespace Copied

abbrev P : Formula := lit 0 false
abbrev P' : Formula := lit 0 true

/-- The frame of `Proc.Copied`: ⊢ p, ⊤, ¬p against ⊢ ¬p, p. -/
abbrev first : ASeq := Proc.Copied.first
abbrev second : ASeq := Proc.Copied.second
abbrev after : ASeq := Proc.Copied.after

/-- The wires i and j over one literal or one ⊤. -/
abbrev duo (i j : ℕ) : Expansion ℕ := (Expansion.one i).plus (Expansion.one j)

lemma supp_duo (s : Bool) (i j : ℕ) : supp (lit 0 s) (duo i j) = {(i,s),(j,s)} :=
  (supp_literal (a:=0) (s:=s) (duo i j : Expansion ℕ)).trans rfl

abbrev rowX : Rows := [hit (atom 0 false 1),hit (truth 0),hit (atom 0 true 1)]
abbrev rowY : Rows := [hit ⟨P',duo 2 3⟩,hit ⟨P,duo 2 3⟩]

lemma sound_x : Sound rowX := (((Sound.one 0).mix (Sound.ax 0 1) (by
  simp [Multiset.disjoint_left,Compound.ends,Wide.bag,live,Compound.Cell.val])).perm (.swap _ _ _))

/-- Two axioms joined by Mix and contracted on both sides. -/
lemma sound_y : Sound rowY := by
  have b : bag (live rowY) = {(2,true),(3,true),(2,false),(3,false)} := by
    exact (congrArg₂ (· + ·) (supp_duo true 2 3) (congrArg (· + 0) (supp_duo false 2 3))).trans rfl
  have no : ∀ u v, ¬ Link (live rowY) u v := by
    intro u v h
    obtain ⟨Q,⟨w,m,a⟩,-⟩ := Tests.link_iff.mp h
    obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
    change w ∈ [_,_] at k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> exact a
  refine ⟨⟨fun _ => some 0,by rw [b]; decide,?_,?_,fun u v h => (no u v h).elim,?_⟩,by simp⟩
  · intro v m
    refine (labelled_iff v.1 v.2).mpr ?_
    change v ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact fun _ _ => rfl
  · intro u m _
    rw [b] at m ⊢
    simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at m ⊢
    rcases m with rfl|rfl|rfl|rfl <;> simp [Ports.flip]
  · rintro U ⟨u,hu⟩ - m
    obtain ⟨v,⟨-,h⟩,-⟩ := m u hu
    exact no u v h

/-- The start net after a turn of its cut. -/
abbrev rest : State ℕ := ⟨[],[],[hit (truth 0),hit (atom 0 true 1),hit ⟨P,duo 2 3⟩]⟩

/-- The copied wires: the link of X and the wire of ⊤. -/
abbrev part : Set ℕ := {0,1}

lemma part_subnet : Subnet part (rest.cons ⟨⟨P',duo 2 3⟩,atom 0 false 1⟩).vals := by
  have t {Q : McKinley.Arm ℕ} (h : Tens (rest.cons ⟨⟨P',duo 2 3⟩,atom 0 false 1⟩).vals Q) :
      Q = ({(2,true),(3,true)},{(1,false)}) := by
    obtain ⟨v,m,a⟩ := h
    obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
    change w ∈ [_,_,_,_] at k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl
    · rcases arms_and.mp a with a|a|a
      · rw [a]
        exact Prod.ext (supp_duo true 2 3) rfl
      · exact a.elim
      · exact a.elim
    all_goals exact a.elim
  rintro r g c - ⟨e,he,ie⟩ ⟨f,hf,jf⟩
  -- a path uses the only witness once, and one of its ends is outside
  have one : ∀ e ∈ r, e.at_ = ({(2,true),(3,true)},{(1,false)}) := fun e m => t (g.1 e m).1
  have len : r = [e] := by
    cases r with
    | nil => cases he
    | cons x r =>
      cases he
      cases r with
      | nil => rfl
      | cons y r =>
        have := g.2
        rw [List.map_cons,List.map_cons,one e (by simp),one y (by simp)] at this
        exact ((List.nodup_cons.mp this).1 (by simp)).elim
  subst len
  cases hf
  obtain ⟨-,s⟩ := g.1 e (by simp)
  rw [one e (by simp)] at s
  change e.a.1 ∈ ({0,1} : Set ℕ) at ie
  change e.b.1 ∈ ({0,1} : Set ℕ) at jf
  rcases s with ⟨h,-⟩|⟨-,h⟩
  · simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at h
    rcases h with h|h <;> rw [h] at ie <;> simp at ie
  · simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at h
    rcases h with h|h <;> rw [h] at jf <;> simp at jf

/-! ### The run -/

lemma join_one {α β : Type} (a : α) (f : α → Expansion β) : McKinley.join (.one a) f = f a :=
  terms_ext (Multiset.singleton_bind _ _)

lemma join_two {α β : Type} (s t : Expansion α) (f : α → Expansion β) :
    McKinley.join (s.plus t) f = (McKinley.join s f).plus (McKinley.join t f) :=
  terms_ext (Multiset.add_bind _ _ _)

/-- Two cuts and the three roots of the result. -/
abbrev two (a b c d x y z : Expansion ℕ) : State ℕ :=
  ⟨[⟨⟨P',a⟩,⟨P,b⟩⟩,⟨⟨P',c⟩,⟨P,d⟩⟩],[],[hit ⟨.top,x⟩,hit ⟨P',y⟩,hit ⟨P,z⟩]⟩

abbrev one (c d x y z : Expansion ℕ) : State ℕ :=
  ⟨[⟨⟨P',c⟩,⟨P,d⟩⟩],[],[hit ⟨.top,x⟩,hit ⟨P',y⟩,hit ⟨P,z⟩]⟩

abbrev none (x y z : Expansion ℕ) : State ℕ :=
  ⟨[],[],[hit ⟨.top,x⟩,hit ⟨P',y⟩,hit ⟨P,z⟩]⟩

lemma split_eq : State.split rest part (C:=P') (Expansion.one 2 : Expansion ℕ) (Expansion.one 3 : Expansion ℕ)
    (atom 0 false 1) = two (.one 4) (.one 2) (.one 6) (.one 3) (duo 0 1) (duo 2 3) (duo 4 6) := by
  have inn {x : ℕ} {s : Bool} (h : x ∈ part) : twice part (x,s) = .plus (.one (x,false)) (.one (x,true)) :=
    ite_eq_left h
  have out {x : ℕ} {s : Bool} (h : x ∉ part) : twice part (x,s) = .one (x,false) := ite_eq_right h
  have e : State.split rest part (C:=P') (Expansion.one 2 : Expansion ℕ) (Expansion.one 3 : Expansion ℕ)
      (atom 0 false 1) = two
        (McKinley.join (McKinley.join (.one 2) fun x => copy false (x,true)) fun x => number (x,true))
        (McKinley.join (McKinley.join (.one 1) fun x => copy false (x,false)) fun x => number (x,false))
        (McKinley.join (McKinley.join (.one 3) fun x => copy false (x,true)) fun x => number (x,true))
        (McKinley.join (McKinley.join (.one 1) fun x => copy true (x,false)) fun x => number (x,false))
        (McKinley.join (McKinley.join (.one 0) fun x => twice part (x,false)) fun x => number (x,false))
        (McKinley.join (McKinley.join (.one 1) fun x => twice part (x,true)) fun x => number (x,true))
        (McKinley.join (McKinley.join (duo 2 3) fun x => twice part (x,false)) fun x => number (x,false)) := rfl
  rw [e]
  simp only [join_one,join_two,inn (x:=0) (by simp [part]),inn (x:=1) (by simp [part]),
    out (x:=2) (by simp [part]),out (x:=3) (by simp [part])]
  rfl

/-- The start net has a run to a net without cuts in which the root ⊤ has two wires. -/
theorem run : Steps (start (hit (atom 0 false 1)) (hit ⟨P',duo 2 3⟩) [hit (truth 0),hit (atom 0 true 1)]
    [hit ⟨P,duo 2 3⟩]) (none (duo 0 1) (duo 2 3) (duo 2 3)) := by
  have off {x y : ℕ} {s : Bool} {T : Expansion ℕ} (h : y ≠ x) : put x true T (y,s) = .one y :=
    ite_eq_right fun e => h (congrArg Prod.fst e)
  have same {x : ℕ} {T : Expansion ℕ} : put x true T (x,true) = .one x := ite_eq_right (by simp)
  have hit {x : ℕ} {T : Expansion ℕ} : put x true T (x,false) = T := ite_eq_left rfl
  have s₁ : Step (start (.hit (atom 0 false 1)) (.hit ⟨P',duo 2 3⟩) [.hit (truth 0),.hit (atom 0 true 1)]
      [.hit ⟨P,duo 2 3⟩]) (rest.cons ⟨⟨P',duo 2 3⟩,atom 0 false 1⟩) := .turn
  have s₂ : Step (rest.cons ⟨⟨P',duo 2 3⟩,atom 0 false 1⟩)
      (two (.one 4) (.one 2) (.one 6) (.one 3) (duo 0 1) (duo 2 3) (duo 4 6)) := by
    rw [← split_eq]
    refine .contraction .atom .atom (Expansion.one 2 : Expansion ℕ) (Expansion.one 3 : Expansion ℕ)
      (atom 0 false 1) part ?_ ?_ part_subnet
    · intro u m
      obtain rfl : u = (1,false) := Multiset.mem_singleton.mp m
      exact .inr rfl
    · intro u m
      rcases Multiset.mem_add.mp m with m|m
      · obtain rfl : u = (2,true) := Multiset.mem_singleton.mp m
        simp [part]
      · obtain rfl : u = (3,true) := Multiset.mem_singleton.mp m
        simp [part]
  have s₃ : Step (two (.one 4) (.one 2) (.one 6) (.one 3) (duo 0 1) (duo 2 3) (duo 4 6))
      (one (.one 6) (.one 3) (duo 0 1) (duo 2 3) (duo 2 6)) := by
    have y := Step.yank (a:=0) (x:=4) (T:=(Expansion.one 2 : Expansion ℕ))
      (cs:=[⟨⟨P',(Expansion.one 6 : Expansion ℕ)⟩,⟨P,(Expansion.one 3 : Expansion ℕ)⟩⟩]) (v:=[])
      (r:=[.hit ⟨.top,duo 0 1⟩,.hit ⟨P',duo 2 3⟩,.hit ⟨P,duo 4 6⟩])
    have e : State.sub (put 4 true (Expansion.one 2 : Expansion ℕ))
        ⟨[⟨⟨P',(Expansion.one 6 : Expansion ℕ)⟩,⟨P,(Expansion.one 3 : Expansion ℕ)⟩⟩],[],
          [.hit ⟨.top,duo 0 1⟩,.hit ⟨P',duo 2 3⟩,.hit ⟨P,duo 4 6⟩]⟩ =
        one (McKinley.join (.one 6) fun x => put 4 true (.one 2) (x,true))
          (McKinley.join (.one 3) fun x => put 4 true (.one 2) (x,false))
          (McKinley.join (duo 0 1) fun x => put 4 true (.one 2) (x,false))
          (McKinley.join (duo 2 3) fun x => put 4 true (.one 2) (x,true))
          (McKinley.join (duo 4 6) fun x => put 4 true (.one 2) (x,false)) := rfl
    rw [e] at y
    simp only [join_one,join_two,hit,off (x:=4) (y:=6) (by decide),off (x:=4) (y:=3) (by decide),
      off (x:=4) (y:=0) (by decide),off (x:=4) (y:=1) (by decide),off (x:=4) (y:=2) (by decide)] at y
    exact y
  have s₄ : Step (one (.one 6) (.one 3) (duo 0 1) (duo 2 3) (duo 2 6))
      (none (duo 0 1) (duo 2 3) (duo 2 3)) := by
    have y := Step.yank (a:=0) (x:=6) (T:=(Expansion.one 3 : Expansion ℕ)) (cs:=[]) (v:=[])
      (r:=[.hit ⟨.top,duo 0 1⟩,.hit ⟨P',duo 2 3⟩,.hit ⟨P,duo 2 6⟩])
    have e : State.sub (put 6 true (Expansion.one 3 : Expansion ℕ))
        ⟨[],[],[.hit ⟨.top,duo 0 1⟩,.hit ⟨P',duo 2 3⟩,.hit ⟨P,duo 2 6⟩]⟩ =
        none (McKinley.join (duo 0 1) fun x => put 6 true (.one 3) (x,false))
          (McKinley.join (duo 2 3) fun x => put 6 true (.one 3) (x,true))
          (McKinley.join (duo 2 6) fun x => put 6 true (.one 3) (x,false)) := rfl
    rw [e] at y
    simp only [join_two,join_one,hit,off (x:=6) (y:=3) (by decide),
      off (x:=6) (y:=0) (by decide),off (x:=6) (y:=1) (by decide),off (x:=6) (y:=2) (by decide)] at y
    exact y
  exact (((Relation.ReflTransGen.single s₁).tail s₂).tail s₃).tail s₄

/-- **The copied subnet must be chosen with care if ⊤ is not contracted.** Both inputs are proofs
without twins. Some contraction copies a subnet with a root ⊤, and the result has twins. -/
theorem arbitrary_subnets : ∃ (X : Annals first) (Y : Annals second), (JoinOK X ∧ UnitOK X) ∧
    (JoinOK Y ∧ UnitOK Y) ∧ ∃ Z : Annals after, Reaches [0] [0] X Y Z ∧ JoinOK Z ∧ ¬ UnitOK Z := by
  have ex : Enumerates first [[0],[1],[2]] := seqOf_enum (by decide)
  have ey : Enumerates second [[0],[3]] := seqOf_enum (by decide)
  have tx : Target first := Proc.Copied.first_target
  have ty : Target second := Proc.Copied.second_target
  obtain ⟨X,vx,jx⟩ := realize tx.inc ex (l:=rowX) (by unfold FitsAt; rfl) sound_x
  obtain ⟨Y,vy,jy⟩ := realize ty.inc ey (l:=rowY) (by unfold FitsAt; rfl) sound_y
  have px : Plain X := plain_rows tx.inc ex vx sound_x (by
    intro a ha p hp
    change a ∈ [atom 0 false 1,truth 0,atom 0 true 1] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact hp.elim
    · obtain rfl : p = {0} := hp
      simp
    · exact hp.elim)
  have py : Plain Y := plain_rows ty.inc ey vy sound_y (by
    intro a ha p hp
    change a ∈ [_,_] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> exact hp.elim)
  have st : Starts [0] [0] X Y [[1],[2]] [[3]] (start (hit (atom 0 false 1)) (hit ⟨P',duo 2 3⟩)
      [hit (truth 0),hit (atom 0 true 1)] [hit ⟨P,duo 2 3⟩]) := by
    refine ⟨_,_,_,_,ex,ey,vx,vy,sound_x,sound_y,?_,rfl⟩
    have a : Compound.ends rowX = {(1,false),(0,false),(1,true)} := rfl
    have b : Compound.ends rowY = {(2,true),(3,true),(2,false),(3,false)} := by
      exact (congrArg₂ (· + ·) (supp_duo true 2 3) (congrArg (· + 0) (supp_duo false 2 3))).trans rfl
    intro u hu v hv
    rw [a] at hu
    rw [b] at hv
    simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨g,-,en,t⟩ := st.facts Proc.Copied.frame
  have hz : Perm.Incomp after := (seqOf_target (by decide)).inc
  obtain ⟨Z,vz,jz⟩ := net_proof (run.good g) rfl rfl hz en (t.replace run.conclusion)
  refine ⟨X,Y,⟨jx,(Image.unitOK_plain jx).mpr px⟩,⟨jy,(Image.unitOK_plain jy).mpr py⟩,Z,
    ⟨_,_,_,_,st,run,rfl,rfl,vz⟩,jz,fun u => ?_⟩
  have g' := run.good g
  have th := thin_of_plain vz hz en ⟨g'.raw,g'.ne⟩ ((Image.unitOK_plain jz).mp u)
    ⟨.top,duo 0 1⟩ List.mem_cons_self _ rfl
  exact absurd th (by decide)

end Copied

end PWS.LKStar.Units.Structural.G13.Net
