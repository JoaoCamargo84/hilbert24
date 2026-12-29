import ProofsWithoutSyntax.LKStarG13WholeCut
import Mathlib.Tactic.FinCases

/-!
# G13 I2: where closure fails, and examples of the test

* `hollow_mix`: with Mix the hollow reading is not closed under cut. Two links are mixed in the
  premise with ⊤, and the result keeps only the premise with ⊥.
* `BotOnly`: weakening introduces only ⊥, as in a calculus with a rule for ⊥. This fragment is not
  closed under cut, even for inputs without Mix (`bottom_open`), because a conjunction of two
  unused ⊥ joins two proofs as Mix does.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Whole

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt PT URule)
open PWS.LKStar.Units.Structural.Weak (WPT WProves prune)
open PWS.LKStar.Units.Structural.Wide (Enumerates truth atom)
open PWS.LKStar.Units.Structural.Compound.Cell
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Covers)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)

/-! ## Finite sequents -/

/-- The sequent with these roots. -/
def seqOf (l : List (Addr × Formula)) : ASeq := fun z =>
  (l.find? fun w => w.1 = z).map Prod.snd

lemma seqOf_live {l : List (Addr × Formula)} {z : Addr} : seqOf l z ≠ none ↔ z ∈ l.map Prod.fst := by
  rw [seqOf,ne_eq,Option.map_eq_none_iff,List.find?_eq_none]
  simp only [decide_eq_true_eq,List.mem_map,not_forall,not_not]
  exact ⟨fun ⟨w,m,e⟩ => ⟨w,m,e⟩,fun ⟨w,m,e⟩ => ⟨w,m,e⟩⟩

lemma seqOf_target {l : List (Addr × Formula)}
    (h : ∀ y ∈ l.map Prod.fst, ∀ z ∈ l.map Prod.fst, y <:+ z → y = z) : Target (seqOf l) :=
  ⟨fun y z a b => h y (seqOf_live.mp a) z (seqOf_live.mp b),
    (List.finite_toSet (l.map Prod.fst)).subset fun _ => seqOf_live.mp⟩

lemma seqOf_enum {l : List (Addr × Formula)} (h : (l.map Prod.fst).Nodup) :
    Enumerates (seqOf l) (l.map Prod.fst) := ⟨h,fun _ => seqOf_live.symm⟩

section Roots
variable {Γ Δ Ω : ASeq} {i j z : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {H : Formula → Prop}

/-- An unused root has the property H. -/
lemma unused_root (u : Unused H X) (e : Γ z = some A) (n : ¬ H A) : ∃ x, (X.h x).z = z := by
  by_contra k
  refine n ((plain_none ?_).mp (u z A e))
  exact Set.eq_empty_iff_forall_notMem.mpr fun x m => k ⟨x,Units.Image.hit_row.mp m⟩

/-- When a premise is kept, a root that it does not have is unused. -/
lemma keeps_away (k : Keeps Y Z) (e : Δ z = none) : ¬ ∃ x, (Z.h x).z = z := by
  rintro ⟨x,m⟩
  obtain ⟨g,_,_,s⟩ := k
  obtain ⟨y,rfl⟩ := g.surjective x
  have l := (Y.h y).live
  rw [← (s y).1,m,e] at l
  cases l

/-- A collapse hits the same roots. -/
lemma collapse_away {U : Annals Ω} (c : Units.Image.Collapse U Z) (n : ¬ ∃ x, (U.h x).z = z) :
    ¬ ∃ x, (Z.h x).z = z := by
  rintro ⟨x,m⟩
  obtain ⟨⟨e,t⟩,_⟩ := c
  exact n ⟨e x,by rw [← t.site]; exact m⟩

/-- At a cut on ⊤ and ⊥ with a hit ⊤ the roots of that premise become unused. -/
lemma truth_away (f : Frame Γ Δ Ω i j .top) (live : ∃ x, (X.h x).z = i) (e : Δ z = none)
    (r : Reduce f X Y Z ∨ WeakReduce f X Y Z) : ¬ ∃ x, (Z.h x).z = z := by
  rcases r with r|⟨U,r,c⟩
  · exact keeps_away ((truth_live f live).mp r) e
  · exact collapse_away c (keeps_away ((truth_live f live).mp r) e)

end Roots

abbrev P : Formula := .lit 0 false
abbrev P' : Formula := .lit 0 true
abbrev Q : Formula := .lit 1 false
abbrev Q' : Formula := .lit 1 true

/-! ## The hollow reading with Mix -/

namespace Mixed

abbrev first : ASeq := seqOf [([0],.top),([1],P),([2],P')]
abbrev second : ASeq := seqOf [([0],.bot),([3],Q),([4],Q')]
abbrev after : ASeq := seqOf [([1],P),([2],P'),([3],Q),([4],Q')]

lemma frame : Frame first second after [0] [0] .top where
  first := by decide +kernel
  second := by decide +kernel
  left {z} n k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> first | exact (n rfl).elim | decide +kernel
  right {z} n k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> first | exact (n rfl).elim | decide +kernel
  apart {z} n k n' k' := by
    have m := seqOf_live.mp k
    have m' := seqOf_live.mp k'
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m m'
    rcases m with rfl|rfl|rfl <;> simp at m' n
  cover {z} k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact .inl ⟨by decide,by decide +kernel⟩
    · exact .inl ⟨by decide,by decide +kernel⟩
    · exact .inr ⟨by decide,by decide +kernel⟩
    · exact .inr ⟨by decide,by decide +kernel⟩

lemma first_target : Target first := seqOf_target (by decide)
lemma second_target : Target second := seqOf_target (by decide)
lemma after_target : Target after := seqOf_target (by decide)

/-- **The hollow reading with Mix is not closed under cut.** The first premise even has no unused
part, and only the second, ⊢ ⊥, q, ¬q, has one. In every result p is unused. -/
theorem not_closed : ∃ (X : Annals first) (Y : Annals second),
    (JoinOK X ∧ UnitOK X ∧ Unused Never X) ∧ (JoinOK Y ∧ UnitOK Y ∧ Unused Hollow Y ∧ Fair Y) ∧
    (∃ Z, Reduce frame X Y Z) ∧
    ∀ Z, Reduce frame X Y Z ∨ WeakReduce frame X Y Z → ¬ Unused Hollow Z := by
  let l : Rows := [hit (truth 0),hit (atom 0 false 1),hit (atom 0 true 1)]
  let m : Rows := [gap .bot,hit (atom 1 false 0),hit (atom 1 true 0)]
  have sl : Sound l := (Sound.one 0).mix (Sound.ax 0 1) (by
    simp [Multiset.disjoint_left,ends,Wide.bag,live,Cell.val])
  have sm : Sound m := (Sound.ax 1 0).gap .bot
  have ex : Enumerates first [[0],[1],[2]] := seqOf_enum (by decide)
  have ey : Enumerates second [[0],[3],[4]] := seqOf_enum (by decide)
  obtain ⟨X,vx,jx⟩ := realize first_target.inc ex (l:=l) (by unfold FitsAt; rfl) sl
  obtain ⟨Y,vy,jy⟩ := realize second_target.inc ey (l:=m) (by unfold FitsAt; rfl) sm
  have px : Units.Image.Plain X := plain_rows first_target.inc ex vx sl (by
    intro a ha p hp
    change a ∈ [truth 0,atom 0 false 1,atom 0 true 1] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · obtain rfl : p = {0} := hp
      simp
    · exact hp.elim
    · exact hp.elim)
  have py : Units.Image.Plain Y := plain_rows second_target.inc ey vy sm (by
    intro a ha p hp
    change a ∈ [atom 1 false 0,atom 1 true 0] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact hp.elim
    · exact hp.elim)
  have ux : Unused Never X := (view_unused vx first_target.inc ex sl).mpr (by
    simp only [l,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨trivial,trivial,trivial⟩)
  have uy : Unused Hollow Y := (view_unused vy second_target.inc ey sm).mpr (by
    simp only [m,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨trivial,trivial,trivial⟩)
  have fy : Fair Y := (fair_rows vy second_target.inc ey sm).mpr (by
    simp [m,worth_atom])
  refine ⟨X,Y,⟨jx,(Units.Image.unitOK_plain jx).mpr px,ux⟩,
    ⟨jy,(Units.Image.unitOK_plain jy).mpr py,uy,fy⟩,truth_total frame X Y,fun Z r u => ?_⟩
  have live := unused_root ux (z:=[0]) (A:=.top) (by decide +kernel) id
  exact truth_away frame live (z:=[1]) (by decide +kernel) r
    (unused_root u (A:=P) (by decide +kernel) id)

end Mixed

/-! ## A rule for ⊥ -/

/-- Weakening introduces only ⊥ and no default rule occurs. -/
def BotOnly : WPT → Prop
  | .one _ => True
  | .ax _ _ _ => True
  | .un (.or₀ _) _ _ => False
  | .un (.or₁ _) _ _ => False
  | .un .or₂ _ t => BotOnly t
  | .un .ctr _ t => BotOnly t
  | .and _ p q => BotOnly p ∧ BotOnly q
  | .mix p q => BotOnly p ∧ BotOnly q
  | .wk _ A t => A = .bot ∧ BotOnly t

/-- No ⊥ occurs. -/
def Clean : Formula → Prop
  | .lit .. | .top => True
  | .bot => False
  | .conj A B | .disj A B => Clean A ∧ Clean B

/-- Only ⊥ occurs. -/
def Dead : Formula → Prop
  | .lit .. | .top => False
  | .bot => True
  | .conj A B | .disj A B => Dead A ∧ Dead B

lemma clean_dead {A : Formula} (h : Clean A) (k : Dead A) : False := by
  induction A with
  | lit | top => exact k
  | bot => exact h
  | conj A B i _ | disj A B i _ => exact i h.1 k.1

section Bottom
variable [pol : Policy] {ι : Type}

/-- Every root is without ⊥ or consists of ⊥ only. -/
def Pure (Γ : ASeq) : Prop := ∀ z A, Γ z = some A → Clean A ∨ Dead A

/-- The pruned derivation has exactly the roots without ⊥. -/
def Keep (Γ : ASeq) (a : Weak.Part ι) : Prop := ∃ u j, a = .tree u j ∧
  ∀ z, (∀ A, Γ z = some A → (Clean A ∧ u.concl z = some A) ∨ (Dead A ∧ u.concl z = none)) ∧
    (Γ z = none → u.concl z = none)

lemma Keep.live {Γ : ASeq} {a : Weak.Part ι} (h : Keep Γ a) {z : Addr} {A : Formula}
    (e : Γ z = some A) (c : Clean A) : a.concl z = some A := by
  obtain ⟨u,j,rfl,k⟩ := h
  exact (((k z).1 A e).resolve_right fun d => clean_dead c d.1).2

lemma Keep.dead {Γ : ASeq} {a : Weak.Part ι} (h : Keep Γ a) {z : Addr} {A : Formula}
    (e : Γ z = some A) (c : Dead A) : a.concl z = none := by
  obtain ⟨u,j,rfl,k⟩ := h
  exact (((k z).1 A e).resolve_left fun d => clean_dead d.1 c).2

/-- One unary rule with two inputs. -/
lemma keep_un {t : WPT} {r : URule} {x : Addr} {a : Weak.Part ι} {d e : ℕ} {A B C : Formula}
    (dg : r.digits = [d,e]) (o : t.concl x = none) (ea : t.concl (d :: x) = some A)
    (eb : t.concl (e :: x) = some B)
    (seq : ∀ Θ : ASeq, Θ (d :: x) = some A → Θ (e :: x) = some B → r.seq x Θ = some C)
    (cc : (Clean C ∧ Clean A ∧ Clean B) ∨ (Dead C ∧ Dead A ∧ Dead B)) (h : Keep t.concl a)
    (r₁ : a.concl (d :: x) = none → a.concl (e :: x) = none → a.rebuild r x t.concl = a)
    (r₂ : a.concl (d :: x) ≠ none → a.concl (e :: x) ≠ none →
      a.rebuild r x t.concl = a.unary r x) :
    Keep (WPT.un r x t).concl (a.rebuild r x t.concl) := by
  have at_x : (WPT.un r x t).concl x = some C := by
    simp only [WPT.concl,Perm.unOp,↓reduceIte]
    exact seq _ ea eb
  have inp {z} (n : z ≠ x) (m : z = d :: x ∨ z = e :: x) : (WPT.un r x t).concl z = none := by
    simp only [WPT.concl,Perm.unOp,ite_eq_right n,dg]
    exact ite_eq_left (by simpa using m)
  have off {z} (n : z ≠ x) (m : ¬ (z = d :: x ∨ z = e :: x)) :
      (WPT.un r x t).concl z = t.concl z := by
    simp only [WPT.concl,Perm.unOp,ite_eq_right n,dg]
    exact ite_eq_right (by simpa using m)
  rcases cc with ⟨c,ca,cb⟩|⟨c,ca,cb⟩
  · have la := h.live ea ca
    have lb := h.live eb cb
    rw [r₂ (by rw [la]; simp) (by rw [lb]; simp)]
    obtain ⟨u,j,rfl,k⟩ := h
    refine ⟨.un r x u,j,rfl,fun z => ?_⟩
    by_cases n : z = x
    · subst n
      rw [at_x]
      refine ⟨fun D q => .inl ?_,nofun⟩
      obtain rfl := Option.some.inj q
      refine ⟨c,?_⟩
      simp only [PT.concl,Perm.unOp,↓reduceIte]
      exact seq _ la lb
    by_cases m : z = d :: x ∨ z = e :: x
    · rw [inp n m]
      refine ⟨nofun,fun _ => ?_⟩
      simp only [PT.concl,Perm.unOp,ite_eq_right n,dg]
      exact ite_eq_left (by simpa using m)
    · rw [off n m]
      have q : (PT.un r x u).concl z = u.concl z := by
        simp only [PT.concl,Perm.unOp,ite_eq_right n,dg]
        exact ite_eq_right (by simpa using m)
      rw [q]
      exact k z
  · have la := h.dead ea ca
    have lb := h.dead eb cb
    rw [r₁ la lb]
    obtain ⟨u,j,rfl,k⟩ := h
    refine ⟨u,j,rfl,fun z => ?_⟩
    by_cases n : z = x
    · subst n
      rw [at_x]
      refine ⟨fun D q => .inr ?_,nofun⟩
      obtain rfl := Option.some.inj q
      exact ⟨c,(k z).2 o⟩
    by_cases m : z = d :: x ∨ z = e :: x
    · rw [inp n m]
      refine ⟨nofun,fun _ => ?_⟩
      rcases m with rfl|rfl
      · exact la
      · exact lb
    · rw [off n m]
      exact k z

/-- **Nothing is garbage** in a derivation of this kind over a pure sequent. -/
theorem prune_bottom (t : WPT) (w : t.WF) (b : BotOnly t) (p : Pure t.concl) (f : t.Wire → ι)
    (S : Set Addr) (s : ∀ z ∈ S, ∀ A, t.concl z = some A → Dead A) :
    Keep t.concl (prune t f S) := by
  induction t generalizing S with
  | one x =>
    have n : x ∉ S := fun m => s x m .top (by simp [WPT.concl,Perm.oneOp])
    refine ⟨.one x,f,by simp [prune,n],fun z => ⟨fun A e => .inl ⟨?_,e⟩,id⟩⟩
    change Perm.oneOp x _ z = _ at e
    unfold Perm.oneOp at e
    split_ifs at e
    obtain rfl := Option.some.inj e
    trivial
  | ax x y a =>
    have n : ¬ (x ∈ S ∨ y ∈ S) := by
      rintro (m|m)
      · exact s x m (.lit a false) (by simp [WPT.concl,Perm.axOp])
      · exact s y m (.lit a true) (by
          have k : y ≠ x := fun e => w e.symm
          simp [WPT.concl,Perm.axOp,k])
    refine ⟨.ax x y a,f,by simp [prune,n],fun z => ⟨fun A e => .inl ⟨?_,e⟩,id⟩⟩
    change Perm.axOp x y _ _ z = _ at e
    unfold Perm.axOp at e
    split_ifs at e <;> obtain rfl := Option.some.inj e <;> trivial
  | wk x A t ih =>
    obtain ⟨rfl,b⟩ := b
    have off {z} (n : z ≠ x) : (WPT.wk x .bot t).concl z = t.concl z := by
      simp [WPT.concl,Weak.addRoot,n]
    have ne {z A} (e : t.concl z = some A) : z ≠ x := fun c => by
      rw [c,w.2] at e; cases e
    obtain ⟨u,j,e,k⟩ := ih w.1 b (fun z A e => p z A ((off (ne e)).trans e)) f S
      (fun z m A e => s z m A ((off (ne e)).trans e))
    refine ⟨u,j,e,fun z => ?_⟩
    by_cases c : z = x
    · subst c
      refine ⟨fun A e => .inr ?_,fun _ => (k z).2 w.2⟩
      have : (WPT.wk z .bot t).concl z = some .bot := by simp [WPT.concl,Weak.addRoot]
      obtain rfl := Option.some.inj (this.symm.trans e)
      exact ⟨trivial,(k z).2 w.2⟩
    · rw [off c]; exact k z
  | mix a c i j =>
    have dis := w.2.2
    have left {z A} (e : a.concl z = some A) : (WPT.mix a c).concl z = some A := by
      simp [WPT.concl,Perm.mixOp,e]
    have right {z A} (e : c.concl z = some A) : (WPT.mix a c).concl z = some A := by
      have n := (dis z).resolve_right (by rw [e]; simp)
      simp [WPT.concl,Perm.mixOp,e,n]
    obtain ⟨u,g,e,k⟩ := i w.1 b.1 (fun z A e => p z A (left e)) (f ∘ Sum.inl) S
      (fun z m A e => s z m A (left e))
    obtain ⟨v,h,e',k'⟩ := j w.2.1 b.2 (fun z A e => p z A (right e)) (f ∘ Sum.inr) S
      (fun z m A e => s z m A (right e))
    refine ⟨.mix u v,Sum.elim g h,by simp only [prune]; rw [e,e']; rfl,fun z => ?_⟩
    rcases dis z with n|n
    · have q : (WPT.mix a c).concl z = c.concl z := by simp [WPT.concl,Perm.mixOp,n]
      have r : (PT.mix u v).concl z = v.concl z := by
        simp [PT.concl,Perm.mixOp,(k z).2 n]
      rw [q,r]; exact k' z
    · have q : (WPT.mix a c).concl z = a.concl z := by simp [WPT.concl,Perm.mixOp,n]
      have r : (PT.mix u v).concl z = u.concl z := by
        simp [PT.concl,Perm.mixOp,(k' z).2 n]
      rw [q,r]; exact k z
  | un r x t ih =>
    obtain ⟨w,l,o⟩ := w
    change t.Wire → ι at f
    -- the two rules with two inputs
    have step {d e : ℕ} {A B C : Formula} (dg : r.digits = [d,e])
        (ea : t.concl (d :: x) = some A) (eb : t.concl (e :: x) = some B)
        (seq : ∀ Θ : ASeq, Θ (d :: x) = some A → Θ (e :: x) = some B → r.seq x Θ = some C)
        (c₁ : Clean C → Clean A ∧ Clean B) (c₂ : Dead C → Dead A ∧ Dead B) (bt : BotOnly t)
        (r₁ : ∀ a : Weak.Part ι, a.concl (d :: x) = none → a.concl (e :: x) = none →
          a.rebuild r x t.concl = a)
        (r₂ : ∀ a : Weak.Part ι, a.concl (d :: x) ≠ none → a.concl (e :: x) ≠ none →
          a.rebuild r x t.concl = a.unary r x) :
        Keep (WPT.un r x t).concl (prune (.un r x t) f S) := by
      have at_x : (WPT.un r x t).concl x = some C := by
        simp only [WPT.concl,Perm.unOp,↓reduceIte]
        exact seq _ ea eb
      have off {z} (n : z ≠ x) (m : ¬ (z = d :: x ∨ z = e :: x)) :
          (WPT.un r x t).concl z = t.concl z := by
        simp only [WPT.concl,Perm.unOp,ite_eq_right n,dg]
        exact ite_eq_right (by simpa using m)
      have cc := (p x C at_x).imp (fun c => And.intro c (c₁ c)) (fun c => And.intro c (c₂ c))
      have inputs {z} : z ∈ Perm.Inputs r x ↔ z = d :: x ∨ z = e :: x := by
        simp [Perm.Inputs,dg]
      refine keep_un dg o ea eb seq cc (ih w bt (fun z D q => ?_) f (Weak.pull S r x)
        (fun z m D q => ?_)) (r₁ _) (r₂ _)
      · by_cases n : z = d :: x ∨ z = e :: x
        · rcases n with rfl|rfl
          · obtain rfl := Option.some.inj (ea.symm.trans q)
            exact cc.imp (fun c => c.2.1) fun c => c.2.1
          · obtain rfl := Option.some.inj (eb.symm.trans q)
            exact cc.imp (fun c => c.2.2) fun c => c.2.2
        · have a : z ≠ x := fun c => by rw [c,o] at q; cases q
          exact p z D ((off a n).trans q)
      · by_cases n : z = d :: x ∨ z = e :: x
        · have g : x ∈ S := by
            change if z ∈ Perm.Inputs r x then x ∈ S else z ∈ S at m
            rwa [ite_eq_left (inputs.mpr n)] at m
          have dead := c₂ (s x g C at_x)
          rcases n with rfl|rfl
          · obtain rfl := Option.some.inj (ea.symm.trans q); exact dead.1
          · obtain rfl := Option.some.inj (eb.symm.trans q); exact dead.2
        · have g : z ∈ S := by
            change if z ∈ Perm.Inputs r x then x ∈ S else z ∈ S at m
            rwa [ite_eq_right (mt inputs.mp n)] at m
          have a : z ≠ x := fun c => by rw [c,o] at q; cases q
          exact s z g D ((off a n).trans q)
    cases r with
    | or₀ => exact b.elim
    | or₁ => exact b.elim
    | or₂ =>
      cases ea : t.concl (0 :: x) with
      | none => simp [URule.seq,ea] at l
      | some A =>
        cases eb : t.concl (1 :: x) with
        | none => simp [URule.seq,ea,eb] at l
        | some B =>
          exact step (C:=.disj A B) rfl ea eb (fun Θ q q' => by simp [URule.seq,q,q']) id id b
            (fun a q q' => by simp [Weak.Part.rebuild,q,q'])
            (fun a q q' => by simp [Weak.Part.rebuild,q,q'])
    | ctr =>
      obtain ⟨A,ea,eb,c⟩ := Perm.ctr_seq_ne_none l
      exact step (C:=A) rfl ea eb (fun Θ q q' => Perm.ctr_seq_eq q q' c) (fun h => ⟨h,h⟩)
        (fun h => ⟨h,h⟩) b (fun a q q' => by simp [Weak.Part.rebuild,q,q'])
        (fun a q q' => by simp [Weak.Part.rebuild,q,q'])
  | and x a c i j =>
    obtain ⟨wa,wc,la,lc,oa,oc,dis⟩ := w
    change a.Wire ⊕ c.Wire → ι at f
    obtain ⟨A,ea⟩ := Option.ne_none_iff_exists'.mp la
    obtain ⟨B,ec⟩ := Option.ne_none_iff_exists'.mp lc
    have a₁ : a.concl (1 :: x) = none := (dis _).resolve_right lc
    have c₀ : c.concl (0 :: x) = none := (dis _).resolve_left la
    have at_x : (WPT.and x a c).concl x = some (.conj A B) := by
      simp [WPT.concl,Perm.andOp,Perm.andSeq,Perm.andV,ea,ec]
    have at₀ : (WPT.and x a c).concl (0 :: x) = none := by simp [WPT.concl,Perm.andOp]
    have at₁ : (WPT.and x a c).concl (1 :: x) = none := by simp [WPT.concl,Perm.andOp]
    have off {z} (n : z ≠ x) (n₀ : z ≠ 0 :: x) (n₁ : z ≠ 1 :: x) :
        (WPT.and x a c).concl z = (a.concl z).or (c.concl z) := by
      simp [WPT.concl,Perm.andOp,n,n₀,n₁]
    have left {z D} (n₀ : z ≠ 0 :: x) (q : a.concl z = some D) :
        (WPT.and x a c).concl z = some D := by
      have n : z ≠ x := fun e => by rw [e,oa] at q; cases q
      have n₁ : z ≠ 1 :: x := fun e => by rw [e,a₁] at q; cases q
      rw [off n n₀ n₁,q]; rfl
    have right {z D} (n₁ : z ≠ 1 :: x) (q : c.concl z = some D) :
        (WPT.and x a c).concl z = some D := by
      have n : z ≠ x := fun e => by rw [e,oc] at q; cases q
      have n₀ : z ≠ 0 :: x := fun e => by rw [e,c₀] at q; cases q
      have m := (dis z).resolve_right (by rw [q]; simp)
      rw [off n n₀ n₁,q,m]; rfl
    have cc := p x _ at_x
    have pa : Pure a.concl := fun z D q => by
      by_cases n : z = 0 :: x
      · subst n
        obtain rfl := Option.some.inj (ea.symm.trans q)
        exact cc.imp And.left And.left
      · exact p z D (left n q)
    have pc : Pure c.concl := fun z D q => by
      by_cases n : z = 1 :: x
      · subst n
        obtain rfl := Option.some.inj (ec.symm.trans q)
        exact cc.imp And.right And.right
      · exact p z D (right n q)
    have ha (D : Prop) (dd : D → Dead A) := i wa b.1 pa (f ∘ Sum.inl) (Weak.force S (0 :: x) D)
      (fun z m E q => by
        by_cases n : z = 0 :: x
        · subst n
          obtain rfl := Option.some.inj (ea.symm.trans q)
          exact dd (by simpa [Weak.force] using m)
        · exact s z (by simpa [Weak.force,n] using m) E (left n q))
    have hc (D : Prop) (dd : D → Dead B) := j wc b.2 pc (f ∘ Sum.inr) (Weak.force S (1 :: x) D)
      (fun z m E q => by
        by_cases n : z = 1 :: x
        · subst n
          obtain rfl := Option.some.inj (ec.symm.trans q)
          exact dd (by simpa [Weak.force] using m)
        · exact s z (by simpa [Weak.force,n] using m) E (right n q))
    have dead (m : x ∈ S) := s x m _ at_x
    have unfold_prune : prune (.and x a c) f S =
        if (prune a (f ∘ Sum.inl) (Weak.force S (0 :: x) (x ∈ S))).concl (0 :: x) = none then
          (prune a (f ∘ Sum.inl) (Weak.force S (0 :: x) (x ∈ S))).join
            (prune c (f ∘ Sum.inr) (Weak.force S (1 :: x) True))
        else if (prune c (f ∘ Sum.inr) (Weak.force S (1 :: x) (x ∈ S))).concl (1 :: x) = none then
          (prune a (f ∘ Sum.inl) (Weak.force S (0 :: x) True)).join
            (prune c (f ∘ Sum.inr) (Weak.force S (1 :: x) (x ∈ S)))
        else (prune a (f ∘ Sum.inl) (Weak.force S (0 :: x) (x ∈ S))).pair x
          (prune c (f ∘ Sum.inr) (Weak.force S (1 :: x) (x ∈ S))) := rfl
    rw [unfold_prune]
    have h₁ := ha (x ∈ S) (fun m => (dead m).1)
    have h₂ := hc (x ∈ S) (fun m => (dead m).2)
    rcases cc with k|k
    · have l₁ := h₁.live ea k.1
      have l₂ := h₂.live ec k.2
      obtain ⟨u,g,e₁,s₁⟩ := h₁
      obtain ⟨v,h,e₂,s₂⟩ := h₂
      refine ⟨.and x u v,Sum.elim g h,?_,fun z => ?_⟩
      · rw [ite_eq_right (by rw [l₁]; simp),ite_eq_right (by rw [l₂]; simp),e₁,e₂]
        rfl
      rw [e₁] at l₁
      rw [e₂] at l₂
      change u.concl _ = _ at l₁
      change v.concl _ = _ at l₂
      by_cases n : z = x
      · subst n
        rw [at_x]
        refine ⟨fun D q => .inl ?_,nofun⟩
        obtain rfl := Option.some.inj q
        exact ⟨k,by simp [PT.concl,Perm.andOp,Perm.andSeq,Perm.andV,l₁,l₂]⟩
      by_cases n₀ : z = 0 :: x
      · subst n₀; rw [at₀]
        exact ⟨nofun,fun _ => by simp [PT.concl,Perm.andOp]⟩
      by_cases n₁ : z = 1 :: x
      · subst n₁; rw [at₁]
        exact ⟨nofun,fun _ => by simp [PT.concl,Perm.andOp]⟩
      have q : (PT.and x u v).concl z = (u.concl z).or (v.concl z) := by
        simp [PT.concl,Perm.andOp,n,n₀,n₁]
      rw [off n n₀ n₁,q]
      rcases dis z with m|m
      · rw [m,(s₁ z).2 m,Option.none_or,Option.none_or]; exact s₂ z
      · rw [m,(s₂ z).2 m,Option.or_none,Option.or_none]; exact s₁ z
    · have l₁ := h₁.dead ea k.1
      have h₃ := hc True (fun _ => k.2)
      have l₃ := h₃.dead ec k.2
      obtain ⟨u,g,e₁,s₁⟩ := h₁
      obtain ⟨v,h,e₂,s₂⟩ := h₃
      refine ⟨.mix u v,Sum.elim g h,?_,fun z => ?_⟩
      · rw [ite_eq_left l₁,e₁,e₂]
        rfl
      rw [e₁] at l₁
      rw [e₂] at l₃
      change u.concl _ = _ at l₁
      change v.concl _ = _ at l₃
      have q : (PT.mix u v).concl z = (u.concl z).or (v.concl z) := by
        simp [PT.concl,Perm.mixOp]
      by_cases n : z = x
      · subst n
        rw [at_x,q,(s₁ z).2 oa,(s₂ z).2 oc]
        refine ⟨fun D q => .inr ?_,nofun⟩
        obtain rfl := Option.some.inj q
        exact ⟨k,rfl⟩
      by_cases n₀ : z = 0 :: x
      · subst n₀; rw [at₀,q,l₁,(s₂ _).2 c₀]
        exact ⟨nofun,fun _ => rfl⟩
      by_cases n₁ : z = 1 :: x
      · subst n₁; rw [at₁,q,l₃,(s₁ _).2 a₁]
        exact ⟨nofun,fun _ => rfl⟩
      rw [off n n₀ n₁,q]
      rcases dis z with m|m
      · rw [m,(s₁ z).2 m,Option.none_or,Option.none_or]; exact s₂ z
      · rw [m,(s₂ z).2 m,Option.or_none,Option.or_none]; exact s₁ z

/-- **Every root without ⊥ is hit** in the Annals proof of such a derivation. -/
theorem bottom_hits {t : WPT} {Γ : ASeq} (h : WProves t Γ) (b : BotOnly t) (p : Pure Γ)
    {z : Addr} {A : Formula} (e : Γ z = some A) (c : Clean A) :
    ∃ x, ((Weak.toCombinatorialProof h).h x).z = z := by
  obtain ⟨w,rfl,i⟩ := h
  obtain ⟨u,j,k,s⟩ := prune_bottom t w b p id ∅ (fun z m => m.elim)
  have core : Weak.core t = u := by
    have q := Weak.ε_core t
    rw [Weak.ε,Weak.excise,k] at q
    exact (Option.some.inj q).symm
  have r := (Structural.Image.core_iso_iff ⟨w,rfl,i⟩ (Weak.toCombinatorialProof ⟨w,rfl,i⟩)).mp
    (iso_refl _)
  refine (Structural.Image.hit_iff (Weak.core_proves ⟨w,i⟩).1 r z).mpr ?_
  rw [core,((s z).1 A e).resolve_right (fun d => clean_dead c d.1) |>.2]
  simp

/-! ## A cut in this fragment -/

namespace Rule

abbrev first : ASeq := seqOf [([0],.top),([1],P),([2],P'),([5],.conj .bot .bot)]
abbrev second : ASeq := seqOf [([0],.bot),([3],Q),([4],Q')]
abbrev after : ASeq := seqOf [([1],P),([2],P'),([5],.conj .bot .bot),([3],Q),([4],Q')]

lemma frame : Frame first second after [0] [0] .top where
  first := by decide +kernel
  second := by decide +kernel
  left {z} n k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> first | exact (n rfl).elim | decide +kernel
  right {z} n k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> first | exact (n rfl).elim | decide +kernel
  apart {z} n k n' k' := by
    have m := seqOf_live.mp k
    have m' := seqOf_live.mp k'
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m m'
    rcases m with rfl|rfl|rfl|rfl <;> simp at m' n
  cover {z} k := by
    have m := seqOf_live.mp k
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨by decide,by decide +kernel⟩
    · exact .inl ⟨by decide,by decide +kernel⟩
    · exact .inl ⟨by decide,by decide +kernel⟩
    · exact .inr ⟨by decide,by decide +kernel⟩
    · exact .inr ⟨by decide,by decide +kernel⟩

/-- ⊢ ⊤, ⊥ and ⊢ p, ¬p, ⊥, joined by ⊥ ∧ ⊥ -/
def one : WPT := .and [5] (.wk [0,5] .bot (.one [0])) (.wk [1,5] .bot (.ax [1] [2] 0))
/-- ⊢ ⊥, q, ¬q -/
def two : WPT := .wk [0] .bot (.ax [3] [4] 1)

lemma one_concl : one.concl = first := by
  funext z
  simp only [one,WPT.concl,Perm.andOp,Perm.andSeq,Perm.andV,Weak.addRoot,Perm.oneOp,Perm.axOp,first,
    seqOf]
  by_cases a : z = [0]
  · subst a; rfl
  by_cases b : z = [1]
  · subst b; rfl
  by_cases c : z = [2]
  · subst c; rfl
  by_cases d : z = [5]
  · subst d; rfl
  by_cases e : z = [0,5]
  · subst e; rfl
  by_cases f : z = [1,5]
  · subst f; rfl
  simp [a,b,c,d,e,f,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

lemma two_concl : two.concl = second := by
  funext z
  simp only [two,WPT.concl,Weak.addRoot,Perm.axOp,second,seqOf]
  by_cases a : z = [0]
  · subst a; rfl
  by_cases b : z = [3]
  · subst b; rfl
  by_cases c : z = [4]
  · subst c; rfl
  simp [a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]

lemma first_target : Target first := seqOf_target (by decide)
lemma second_target : Target second := seqOf_target (by decide)
lemma after_target : Target after := seqOf_target (by decide)

lemma one_proves : WProves one first := by
  have n : ([1] : Addr) ≠ [2] := by decide
  refine ⟨⟨⟨trivial,rfl⟩,⟨n,rfl⟩,nofun,nofun,rfl,rfl,fun z => ?_⟩,one_concl,first_target.inc⟩
  by_cases a : z = [0,5]
  · subst a; exact .inr rfl
  by_cases b : z = [0]
  · subst b; exact .inr rfl
  · left
    change (if z = [0,5] then _ else if z = [0] then _ else none) = none
    rw [ite_eq_right a,ite_eq_right b]

lemma two_proves : WProves two second := by
  have n : ([3] : Addr) ≠ [4] := by decide
  exact ⟨⟨n,rfl⟩,two_concl,second_target.inc⟩

lemma pure_of {l : List (Addr × Formula)} (h : ∀ w ∈ l, Clean w.2 ∨ Dead w.2) : Pure (seqOf l) := by
  intro z A e
  obtain ⟨w,m,rfl⟩ := Option.map_eq_some_iff.mp e
  exact h w (List.mem_of_find?_eq_some m)

/-- **The fragment with a rule for ⊥ is not closed under cut**, with or without Mix. Both premises
are without Mix. In every result p and ¬p are unused, and no derivation of the fragment, with any
number of Mix rules, has such a proof. -/
theorem not_closed : BotOnly one ∧ BotOnly two ∧
    MixFree.wMixes one = 0 ∧ MixFree.wMixes two = 0 ∧
    (∃ Z, Reduce frame (Weak.toCombinatorialProof one_proves)
      (Weak.toCombinatorialProof two_proves) Z) ∧
    ∀ Z, Reduce frame (Weak.toCombinatorialProof one_proves)
        (Weak.toCombinatorialProof two_proves) Z ∨
      WeakReduce frame (Weak.toCombinatorialProof one_proves)
        (Weak.toCombinatorialProof two_proves) Z →
      ¬ ∃ (t : WPT) (h : WProves t after), BotOnly t ∧
        Z.toData.Iso (Weak.toCombinatorialProof h).toData := by
  refine ⟨⟨⟨rfl,trivial⟩,rfl,trivial⟩,⟨rfl,trivial⟩,rfl,rfl,truth_total frame _ _,?_⟩
  rintro Z r ⟨t,h,b,i⟩
  have live := bottom_hits one_proves ⟨⟨rfl,trivial⟩,rfl,trivial⟩ (pure_of (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inl trivial,.inl trivial,.inl trivial,.inr ⟨trivial,trivial⟩⟩)) (z:=[0]) (A:=.top)
    (by decide +kernel) trivial
  refine truth_away frame live (z:=[1]) (by decide +kernel) r ?_
  obtain ⟨x,m⟩ := bottom_hits h b (pure_of (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inl trivial,.inl trivial,.inr ⟨trivial,trivial⟩,.inl trivial,.inl trivial⟩)) (z:=[1])
    (A:=P) (by decide +kernel) trivial
  obtain ⟨e,_,_,s⟩ := i
  obtain ⟨y,rfl⟩ := e.surjective x
  exact ⟨y,(congrArg Units.Image.Site.z (s y)).symm.trans m⟩

end Rule

end Bottom

end PWS.LKStar.Units.Structural.G13.Whole
