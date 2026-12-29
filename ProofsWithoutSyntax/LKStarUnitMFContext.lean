import ProofsWithoutSyntax.LKStarUnitMFRule

/-! # Lifting the simulation through arbitrary marked contexts -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

variable {l k j : List Addr}

/-- How a single layer of context inserts the assignments of its other
branch and possibly the address of its own simulated Mix. -/
structure Frame where
  fill : List Addr → List Addr
  perm : ∀ {l k : List Addr}, l.Perm k → (fill l).Perm (fill k)
  spare : ∀ (x : Addr) (l : List Addr), (fill (x::l)).Perm (x::fill l)

def Frame.plain : Frame := ⟨id, fun d => d, fun _ _ => .rfl⟩
def Frame.pre (l : List Addr) : Frame :=
  ⟨fun k => l++k, fun d => d.append_left _, fun _ _ => by slot_perm⟩
def Frame.post (l : List Addr) : Frame :=
  ⟨fun k => k++l, fun d => d.append_right _, fun _ _ => .rfl⟩
def Frame.top (f : Frame) (x : Addr) : Frame :=
  ⟨fun k => x::f.fill k,fun d => .cons x (f.perm d),
    fun y k => (List.Perm.cons x (f.spare y k)).trans (.swap _ _ _)⟩

def Pass (A B : Formula) (C : Context) (x : Addr) : Prop :=
  ∀ t, Route (.wk x (.conj A B) (C.plug t)) (C.plug (.wk x (.conj A B) t)) ∧
    Route (C.plug (.wk x (.conj A B) t)) (.wk x (.conj A B) (C.plug t))

lemma Result.wrap (a : Result A B z l u q) (C : Context) (f : Frame)
    (w : MGood (.wk z (.conj A B) (C.plug u)))
    (c : ∀ {k v}, Code A B q k v → Code A B p (f.fill k) (C.plug v))
    (d : ∀ x ∈ z::l, Pass A B C x) : Result A B z (f.fill l) (C.plug u) p := by
  obtain ⟨k,v,b,m⟩ := a
  refine ⟨_,_,c b,?_⟩
  cases m with
  | same e r => exact .same (f.perm e) (r.ctx C)
  | take e r =>
    exact .take ((f.spare z l).symm.trans (f.perm e))
      (((d z (by simp) u).1 w).trans (r.ctx C))
  | @give y e r =>
    have h := r.ctx C
    have b : y ∈ l := e.mem_iff.mpr (by simp)
    exact .give ((f.perm e).trans (f.spare y k))
      (h.trans ((d y (List.mem_cons_of_mem z b) v).2 (h.good w.wk)))

lemma Safe.zleft (s : Safe Γ (z::(l++k))) : Safe Γ (z::l) :=
  Safe.left (l:=z::l) (k:=k) s

lemma Safe.zright (s : Safe Γ (z::(l++k))) : Safe Γ (z::k) :=
  (s.perm (.cons z List.perm_append_comm)).zleft

lemma Safe.skip (s : Safe Γ (z::x::l)) : Safe Γ (z::l) :=
  (s.perm (.swap _ _ _)).tail

lemma Safe.beside (s : Safe Γ (z::x::l)) (a : y ∈ z::l) : Indep y x :=
  ((s.perm (.swap _ _ _)).sep y a).symm

def kLeft (x : Addr) (A B : Formula) (v : MPT) : Context :=
  .andL x (.wk (0::x) A .hole) (.wk (1::x) B v)
def kRight (x : Addr) (A B : Formula) (u : MPT) : Context :=
  .andR x (.wk (0::x) A u) (.wk (1::x) B .hole)

lemma Runs.ctx (C : Context) (a : Runs A B p q) (h : MGood (C.plug p)) :
    Runs A B (C.plug p) (C.plug q) := by
  induction C with
  | hole => exact a
  | wk x D C i =>
    intro l u z c s
    have w := c.spare h s
    cases c with
    | wk b =>
      exact (i h.wk b s.wk).wrap (.wk x D .hole) .plain w (fun f => .wk f)
        (fun _ _ _ => ⟨Route.rule .ww,Route.rule .ww⟩)
  | mark x C i =>
    intro l u z c s
    have w := c.spare h s
    cases c with
    | mark b =>
      refine (i h.mark b s).wrap (.mark x .hole) .plain w (fun f => .mark f) ?_
      intro y m t
      have d := s.apart y m x h.1.2
      exact ⟨Route.intoMark d.ne,Route.rule (.m2wk d.ne.symm)⟩
  | un r x C i =>
    intro l u z c s
    have w := c.spare h s
    cases c with
    | un b =>
      refine (i h.un b (s.un h)).wrap (.un r x .hole) .plain w (fun f => .un f) ?_
      intro y m t
      have d := s.apart y m x h.un_seq
      exact ⟨Route.intoUn d,Route.rule (.wun (d.not_mem_inputs r))⟩
  | andL x C t i =>
    intro l u z c s
    have w := c.spare h s
    cases c with
    | @and _ _ _ _ v _ k b e =>
      refine (i h.and.1 b (s.zleft.andL h)).wrap (.andL x .hole v) (.post k) w
        (fun f => .and f e) ?_
      intro y m t
      have d := s.zleft.apart y m x h.and_self
      exact ⟨Route.intoL d,Route.rule (.wandL (d.ne_cons 0))⟩
  | andR x t C i =>
    intro l u z c s
    have w := c.spare h s
    cases c with
    | @and _ _ _ v _ k _ e b =>
      refine (i h.and.2 b (s.zright.andR h)).wrap (.andR x v .hole) (.pre k) w
        (fun f => .and e f) ?_
      intro y m t
      have d := s.zright.apart y m x h.and_self
      exact ⟨Route.intoR d,Route.rule (.wandR (d.ne_cons 1))⟩
  | mixL C t i =>
    intro l u z c s
    have w := c.spare h s
    cases c with
    | @mix x _ _ _ v _ k b e =>
      refine (i h.mix.1 b s.skip.zleft.mixL).wrap (kLeft x A B v) ((Frame.post k).top x) w
        (fun f => .mix f e) ?_
      intro y m t
      have d := s.beside (y:=y) (by
        rcases List.mem_cons.mp m with rfl|m
        · exact .head ..
        exact List.mem_cons_of_mem _ (List.mem_append_left _ m))
      exact ⟨Route.pushKL d,Route.kwL d⟩
  | mixR t C i =>
    intro l u z c s
    have w := c.spare h s
    cases c with
    | @mix x _ _ v _ k _ e b =>
      refine (i h.mix.2 b s.skip.zright.mixR).wrap (kRight x A B v) ((Frame.pre k).top x) w
        (fun f => .mix e f) ?_
      intro y m t
      have d := s.beside (y:=y) (by
        rcases List.mem_cons.mp m with rfl|m
        · exact .head ..
        exact List.mem_cons_of_mem _ (List.mem_append_right _ m))
      exact ⟨Route.pushKR d,Route.kwR d⟩

theorem Step.sim {b : Bool} (a : Step b p q) (h : MGood p) : Sim A B p q := by
  induction a with
  | localRule d w => exact d.sim w
  | perm d => exact d.sim
  | ctx C e i =>
    have k := i (Context.good h)
    exact ⟨Runs.ctx C k.1 h,Runs.ctx C k.2 ((Steps.one (.ctx C e)).good h)⟩

end PWS.LKStar.Units.Structural.Weak.Marked
