import ProofsWithoutSyntax.LKStarUnitEStepwiseFaithful

/-! # Closure in typed contexts

There are three layers. Matching frames of a state and a panel are
composed around a related pair. The body of a phase can stand below any
logical rules of a proof. The active cut can stand in any term of
pending cuts. In each case the inner moves and their answers are used
unchanged. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Drop Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.CutTree (State Diagram Node)
open PWS.LKStar.CutTree (Touch Linked)
open PWS.LKStar.Units.Structural.Elementary (Readout Panel Link Branch Box Fresh Nonliteral joinOrder)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (Scene)

/-! ## Frames inside a phase -/

/-- A context with one hole on each side. The first two masks are the
interface of the hole and the last two that of the whole. At a binary
frame the other child is any related pair. -/
inductive Around : (Ctl → Ctl) → (Panel → Panel) → Mask → Mask → Mask → Mask → Prop
  | here {U V : Mask} : Around (fun c => c) (fun a => a) U V U V
  | ex {F : Ctl → Ctl} {G : Panel → Panel} {S T U V : Mask} {s : Shuffle} {w : Mask}
      {α β : Marks} : s.act α = β → pattern α = w → Fresh (input α) → Within (stay β) U →
      Around F G S T (look (stay α)) V →
      Around (fun c => .ex s w (F c)) (fun a => .one (.route α β) (G a)) S T U V
  | wk {F : Ctl → Ctl} {G : Panel → Panel} {S T U V : Mask} {B : Formula} {j : Bool} :
      Around F G S T U V → Around (fun c => .wk B (F c)) (fun a => .one (.pad B) (G a)) S T
        ((B,j)::U) V
  | par {F : Ctl → Ctl} {G : Panel → Panel} {S T U V : Mask} {A B : Formula} {i j : Bool} :
      Around F G S T ((A,i)::(B,j)::U) V →
      Around (fun c => .par (F c)) (fun a => .one .par (G a)) S T ((disj A B,i || j)::U) V
  | ctr {F : Ctl → Ctl} {G : Panel → Panel} {S T U V : Mask} {A : Formula} {i j : Bool} :
      Around F G S T ((A,i)::(A,j)::U) V →
      Around (fun c => .ctr (F c)) (fun a => .one .sum (G a)) S T ((A,i || j)::U) V
  | mixL {F : Ctl → Ctl} {G : Panel → Panel} {S T U W V : Mask} {d : Ctl} {b : Panel} :
      Around F G S T U V → Match d b W V →
      Around (fun c => .mix U.length W.length V.length (F c) d)
        (fun a => .two .mix (G a) b) S T (U ++ W) V
  | mixR {F : Ctl → Ctl} {G : Panel → Panel} {S T U W V : Mask} {d : Ctl} {b : Panel} :
      Match d b U V → Around F G S T W V →
      Around (fun c => .mix U.length W.length V.length d (F c))
        (fun a => .two .mix b (G a)) S T (U ++ W) V
  | tensorL {F : Ctl → Ctl} {G : Panel → Panel} {S T U W V : Mask} {A B : Formula} {d : Ctl}
      {b : Panel} : Around F G S T ((A,true)::U) V → Match d b ((B,true)::W) V →
      Around (fun c => .tensor U.length W.length V.length (F c) d)
        (fun a => .two .tensor (G a) b) S T ((conj A B,true)::(U ++ W)) V
  | tensorR {F : Ctl → Ctl} {G : Panel → Panel} {S T U W V : Mask} {A B : Formula} {d : Ctl}
      {b : Panel} : Match d b ((A,true)::U) V → Around F G S T ((B,true)::W) V →
      Around (fun c => .tensor U.length W.length V.length d (F c))
        (fun a => .two .tensor b (G a)) S T ((conj A B,true)::(U ++ W)) V
  /- The two premises of a principal cut that is still pending. -/
  | fireL {F : Ctl → Ctl} {G : Panel → Panel} {S T U W V : Mask} {X Y : Formula} {d : Ctl}
      {b : Panel} {Q : Code} {n : ℕ} {z : Slot} {f : Rows} : Rep Q (z::f) →
      z.ty = (conj X Y).dual → rank (conj X Y) ≤ n+1 → Within f V →
      Around F G S T ((X,true)::U) V → Match d b ((Y,true)::W) V →
      Around (fun c => .fire (conj X Y) (source U) (source W) (source V) Q (F c) d)
        (fun a => .two (.fire n z f) (G a) b) S T (U ++ W) V
  | fireR {F : Ctl → Ctl} {G : Panel → Panel} {S T U W V : Mask} {X Y : Formula} {d : Ctl}
      {b : Panel} {Q : Code} {n : ℕ} {z : Slot} {f : Rows} : Rep Q (z::f) →
      z.ty = (conj X Y).dual → rank (conj X Y) ≤ n+1 → Within f V →
      Match d b ((X,true)::U) V → Around F G S T ((Y,true)::W) V →
      Around (fun c => .fire (conj X Y) (source U) (source W) (source V) Q d (F c))
        (fun a => .two (.fire n z f) b (G a)) S T (U ++ W) V
  | turn {F : Ctl → Ctl} {G : Panel → Panel} {S T U V : Mask} : Around F G S T V U →
      Around (fun c => .turn V.length U.length (F c)) (fun a => .one .swap (G a)) S T U V
  | wait {F : Ctl → Ctl} {G : Panel → Panel} {S T K H V : Mask} {r j : Bool} {B : Formula}
      {q : Code} {n : ℕ} {y : Slot} {m : Rows} : Rep q (y::m) → y.ty = B → rank B ≤ n →
      Within m (H ++ V) → Around F G S T (K ++ V) ((B.dual,j)::V) →
      Around (fun c => .wait r B (source K) (source H) (source V) q (F c))
        (fun a => .one (.wait r n (source K) (source V) (source H) (source V) y m) (G a))
        S T (joinOrder r K H) V
  | «seal» {F : Ctl → Ctl} {G : Panel → Panel} {S T K H V : Mask} {r : Bool} :
      Around F G S T (H ++ V) (K ++ V ++ V) →
      Around (fun c => .seal r (source K) (source H) (source V) (F c))
        (fun a => .one (.seal r (source K) (source V) (source H) (source V)) (G a))
        S T (joinOrder r K H) V

variable {F F' : Ctl → Ctl} {G G' : Panel → Panel} {S T U V P Q W : Mask} {c c' : Ctl}
  {a b : Panel} {k : Label} {L M D K : Seq} {C : Code → Code} {u : List Label} {A : Formula}
  {p q r : Code}

/-- A related pair may be put into any matching context. -/
theorem Around.fill (Z : Around F G S T U V) (h : Match c a S T) : Match (F c) (G a) U V := by
  induction Z with
  | here => exact h
  | ex a b c d _ i => exact .ex a b c d (i h)
  | wk _ i => exact .wk rfl (i h)
  | par _ i => exact .par rfl (i h)
  | ctr _ i => exact .ctr rfl (i h)
  | mixL _ g i => exact .mix rfl rfl rfl rfl (i h) g
  | mixR g _ i => exact .mix rfl rfl rfl rfl g (i h)
  | tensorL _ g i => exact .tensor rfl rfl rfl rfl (i h) g
  | tensorR g _ i => exact .tensor rfl rfl rfl rfl g (i h)
  | fireL a b c d _ g i => exact .fire rfl rfl rfl rfl rfl a b c d (i h) g
  | fireR a b c d g _ i => exact .fire rfl rfl rfl rfl rfl a b c d g (i h)
  | turn _ i => exact .turn rfl rfl (i h)
  | wait a b c d _ i => exact .wait rfl rfl rfl rfl a b c d (i h)
  | «seal» _ i => exact .seal rfl rfl rfl rfl (i h)

theorem Around.go (Z : Around F G S T U V) (g : Go k c c') : Go k (F c) (F c') := by
  induction Z with
  | here => exact g
  | ex _ _ _ _ _ i => exact .underEx i
  | wk _ i => exact .underWk i
  | par _ i => exact .underPar i
  | ctr _ i => exact .underCtr i
  | mixL _ _ i => exact .mixL i
  | mixR _ _ i => exact .mixR i
  | tensorL _ _ i => exact .tensorL i
  | tensorR _ _ i => exact .tensorR i
  | fireL _ _ _ _ _ _ i => exact .fireL i
  | fireR _ _ _ _ _ _ i => exact .fireR i
  | turn _ i => exact .underTurn i
  | wait _ _ _ _ _ i => exact .underWait i
  | «seal» _ i => exact .underSeal i

theorem Around.beat (Z : Around F G S T U V) (g : Beat k a b) : Beat k (G a) (G b) := by
  induction Z with
  | here => exact g
  | mixL _ _ i | tensorL _ _ i | fireL _ _ _ _ _ _ i => exact .left i
  | mixR _ _ i | tensorR _ _ i | fireR _ _ _ _ _ _ i => exact .right i
  | ex _ _ _ _ _ i | wk _ i | par _ i | ctr _ i | turn _ i | wait _ _ _ _ _ i | «seal» _ i =>
    exact .one i

/-- Contexts compose. -/
theorem Around.comp (Z : Around F G S T U V) (Y : Around F' G' P Q S T) :
    Around (fun c => F (F' c)) (fun a => G (G' a)) P Q U V := by
  induction Z with
  | here => exact Y
  | ex a b c d _ i => exact .ex a b c d (i Y)
  | wk _ i => exact .wk (i Y)
  | par _ i => exact .par (i Y)
  | ctr _ i => exact .ctr (i Y)
  | mixL _ g i => exact .mixL (i Y) g
  | mixR g _ i => exact .mixR g (i Y)
  | tensorL _ g i => exact .tensorL (i Y) g
  | tensorR g _ i => exact .tensorR g (i Y)
  | fireL a b c d _ g i => exact .fireL a b c d (i Y) g
  | fireR a b c d g _ i => exact .fireR a b c d g (i Y)
  | turn _ i => exact .turn (i Y)
  | wait a b c d _ i => exact .wait a b c d (i Y)
  | «seal» _ i => exact .seal (i Y)

/-- A move at the hole is answered at the hole. The frames around it are
not used and not changed. -/
theorem Around.forward (Z : Around F G S T U V) (h : Match c a S T) (g : Go k c c') :
    ∃ i b, i ≤ debt a ∧ Answer Beat k i (G a) (G b) ∧ Match c' b S T ∧
      Match (F c') (G b) U V := by
  obtain ⟨i,b,n,t,h⟩ := forward_bounded g h
  exact ⟨i,b,n,t.map G Z.beat,h,Z.fill h⟩

theorem Around.reflect (Z : Around F G S T U V) (h : Match c a S T) (g : Kept k a b) :
    ∃ i c', i ≤ 2 ∧ Answer Go k i (F c) (F c') ∧ Match c' b S T ∧ Match (F c') (G b) U V := by
  obtain ⟨i,c',n,t,h⟩ := Stepwise.reflect g.1 h g.2
  exact ⟨i,c',n,t.map F Z.go,h,Z.fill h⟩

/-- The two premises of a pending binary cut. A related state has two
related children there, and each may be exchanged for another pair
with the same interface. -/
theorem fire_children {A : Formula} {R : Code} {c₁ c₂ : Ctl}
    (h : Match (.fire A L M D R c₁ c₂) a U V) :
    ∃ (X Y : Formula) (n : ℕ) (z : Slot) (f : Rows) (a₁ a₂ : Panel) (S T : Mask),
      a = .two (.fire n z f) a₁ a₂ ∧ A = conj X Y ∧ U = S ++ T ∧
      Match c₁ a₁ ((X,true)::S) V ∧ Match c₂ a₂ ((Y,true)::T) V ∧
      ∀ {d₁ d₂ b₁ b₂}, Match d₁ b₁ ((X,true)::S) V → Match d₂ b₂ ((Y,true)::T) V →
        Match (.fire A L M D R d₁ d₂) (.two (.fire n z f) b₁ b₂) U V := by
  cases h with
  | fire a b c d e g i j k l m =>
    exact ⟨_,_,_,_,_,_,_,_,_,rfl,a,e,l,m,fun l m => .fire a b c d e g i j k l m⟩

/-! ## Logical rules around a phase -/

/-- Any run of the strategy may be performed below any rules, with other
cuts allowed in the context. -/
theorem nest_run (n : Nest (L ++ D) K C) (h : Run Go u c c') (f : Fine c L D) :
    Walk K (C c.code) (C c'.code) := n.walk (run_walk h f).2

theorem Nest.progress {N : Seq} (n : Nest N K C) (h : Gentzen.Progress N p q) :
    Gentzen.Progress K (C p) (C q) := by
  obtain ⟨_,_,a,b,c⟩ := h
  exact ⟨_,_,n.walk a,n.step b,n.walk c⟩

/-- A completed phase below any rules. The start is the given expression
with its actual cut. The end has the same context around a cut-free
proof, and the path contains a directed step. -/
theorem nest_phase (n : Nest (L ++ M) K C) (hp : Free p (A::L)) (hq : Free q (A.dual::M))
    (h : Run Go u (.cut A L M p q) (.done r)) :
    Free r (L ++ M) ∧ Gentzen.Progress K (C (.cut A p q)) (C r) := by
  have f : Fine (.cut A L M p q) L M := .cut hp hq
  have e := genuine h id trivial
  refine ⟨?_,n.progress (run_progress h f e)⟩
  cases (run_walk h f).1 with | done h => exact h

/-! ## Pending cuts around a phase -/

section
variable {V E : Type} [Fintype V] {D : Diagram V E} {s s' : State D} {P' : V → Schedule.Book}
  {Γ Γ' Ξ : ASeq} {l : Sign E} {wl f : Bool} {x y : Desk E Ξ} {u : List (Sign E)}
  {κ : Core E} {C : Hole E κ.Ω Γ} {C' : Hole E κ.Ω Γ'} {c : Ctl} {h : Fine c κ.L κ.M} {b : Box}

/-- Put a term, stable or active, into the hole of another term. -/
def Desk.under (C : Hole E Ξ Γ) : Desk E Ξ → Desk E Γ
  | .rest t => .rest (C.fill t)
  | .busy κ F c h => .busy κ (C.comp F) c h
  | .settle κ F r => .settle κ (C.comp F) r

omit [Fintype V] in
@[simp] lemma under_term (C : Hole E Ξ Γ) (x : Desk E Ξ) :
    (x.under C).term = C.fill x.term := by
  cases x with
  | rest => rfl
  | busy κ F c h => exact C.fill_comp F _
  | settle κ F r => exact C.fill_comp F _

omit [Fintype V] in
/-- Every move of the strategy is closed under pending cuts, on either
side and at any depth. -/
theorem turn_under (C : Hole E Ξ Γ) (m : Turn wl f l x y) :
    Turn wl f l (x.under C) (y.under C) := by
  cases m with
  | eqn F h =>
    simp only [Desk.under,← Hole.fill_comp]
    exact .eqn _ h
  | enter κ F ha hb p q =>
    simp only [Desk.under,← Hole.fill_comp]
    exact .enter κ _ ha hb p q
  | work κ F h h' g => exact .work κ _ h h' g
  | read κ F h g => exact .read κ _ h g
  | tidy κ F h => exact .tidy κ _ h
  | merge κ F u a b g t => exact .merge κ _ u a b g t
  | leave κ F g =>
    simp only [Desk.under,← Hole.fill_comp]
    exact .leave κ _ g

omit [Fintype V] in
theorem admit_under (C : Hole E Ξ Γ) (m : Admit wl l x y) :
    Admit wl l (x.under C) (y.under C) := by
  obtain ⟨⟨f,m⟩,v⟩ := m
  refine ⟨⟨f,turn_under C m⟩,?_⟩
  cases y <;> exact v

omit [Fintype V] in
theorem trek_under (C : Hole E Ξ Γ) (m : Trek (Admit wl) u x y) :
    Trek (Admit wl) u (x.under C) (y.under C) := m.map _ (admit_under C)

/-- The relation at an active cut reads the two components at its edge
and nothing else of the tree. It holds in every surrounding term and
tree state that has a scene and the same two components. -/
theorem Meets.transfer (m : Meets (.busy κ C c h) (.busy s κ.edge b))
    (sc : Scene s' P' (C'.fill κ.term))
    (l : s'.side κ.edge false = s.side κ.edge false)
    (r : s'.side κ.edge true = s.side κ.edge true)
    (o : D.merged s'.todo κ.edge = D.merged s.todo κ.edge) :
    Meets (.busy κ C' c h) (.busy s' κ.edge b) := by
  cases m with
  | chart _ n m a b => exact .chart sc n m a b
  | copies _ g t => exact .copies sc (by rw [l,r,o]; exact g) t

/-- The same after the body has been read. -/
theorem Meets.transfer_settled {r : Paper κ.Ω} (m : Meets (.settle κ C r) (.busy s κ.edge b))
    (sc : Scene s' P' (C'.fill κ.term))
    (o : D.merged s'.todo κ.edge = D.merged s.todo κ.edge) :
    Meets (.settle κ C' r) (.busy s' κ.edge b) := by
  cases m with
  | @settle _ _ _ _ _ U _ sh =>
    have key : ∀ {Θ : ASeq} (U : Annals Θ), D.merged s'.todo κ.edge = Θ → Shows r U →
        Meets (.settle κ C' r) (.busy s' κ.edge (.graph U)) := by
      rintro _ U rfl sh; exact .settle sc sh
    exact key U o sh

/-- The graph move at that edge is the same move in the other tree. -/
theorem shift_transfer {b' : Box} (o : D.merged s'.todo κ.edge = D.merged s.todo κ.edge)
    (m : Shift wl l (.busy s κ.edge b) (.busy s κ.edge b')) :
    Shift wl l (.busy s' κ.edge b) (.busy s' κ.edge b') := by
  cases m with
  | copy m => exact .copy m
  | beat m => exact .beat m
  | @read _ _ _ U h =>
    have key : ∀ {Θ : ASeq} (U : Annals Θ), D.merged s'.todo κ.edge = Θ → Readout b U →
        Shift wl (.read κ.edge) (.busy s' κ.edge b) (.busy s' κ.edge (.graph U)) := by
      rintro _ U rfl h; exact .read h
    exact key U o h
  | @merge _ _ U Z g h =>
    have key : ∀ {Θ : ASeq} (U Z : Annals Θ), D.merged s'.todo κ.edge = Θ → Drop U Z →
        Shift wl .merge (.busy s' κ.edge (.graph U)) (.busy s' κ.edge (.graph Z)) := by
      rintro _ U Z rfl h; exact .merge g h
    exact key U Z o h

end

end PWS.LKStar.Units.Structural.Stepwise
