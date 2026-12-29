import ProofsWithoutSyntax.LKStarUnitEStepwiseTrail

/-! # From a pending copy back to the syntax

Any copy that the box can make next is answered by walking down the
receiver to the axiom of that wire. One equation is enough. It puts a
hit above both premises of every contraction. When the box has made
all of its copies the remaining work of the syntax makes none. -/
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
open PWS.LKStar.Units.Structural.Gentzen PWS.LKStar.Units.Structural.Gentzen.Graft
open PWS.LKStar.Units.Structural.Perm (Val)

variable {ι κ μ : Type} {x y z : Cell ι} {l m : Row ι} {α β γ : Roster ι} {A B : Formula}
  {p q r Q : Code} {w t : Mask} {D : Seq} {P : Stock ι κ μ} {c c' : Ctl} {k : Label}
  {I J : Row ι} {S T S' T' U : Multiset ι} {i : ι} {u v : List Label} {n : ℕ}

/-! ## Moves that pass the check -/

/-- A move of the state after which every marked socket is hit. -/
def Fair (k : Label) (c c' : Ctl) : Prop := Go k c c' ∧ Vital c'

lemma Run.unfair (h : Run Fair u c c') : Run Go u c c' := h.map id fun g => g.1

lemma fair_ex {s : Shuffle} (h : Fair k c c') : Fair k (.ex s w c) (.ex s w c') :=
  ⟨.underEx h.1,h.2⟩
lemma fair_wk (h : Fair k c c') : Fair k (.wk B c) (.wk B c') := ⟨.underWk h.1,h.2⟩
lemma fair_par (h : Fair k c c') : Fair k (.par c) (.par c') := ⟨.underPar h.1,h.2⟩
lemma fair_ctr (h : Fair k c c') : Fair k (.ctr c) (.ctr c') := ⟨.underCtr h.1,h.2⟩
lemma fair_turn {n m : ℕ} (h : Fair k c c') : Fair k (.turn n m c) (.turn n m c') :=
  ⟨.underTurn h.1,h.2⟩

section
variable {n m d : ℕ} {a b : Ctl}
lemma fair_mixL (g : Vital b) (h : Fair k c c') : Fair k (.mix n m d c b) (.mix n m d c' b) :=
  ⟨.mixL h.1,h.2,g⟩
lemma fair_mixR (g : Vital a) (h : Fair k c c') : Fair k (.mix n m d a c) (.mix n m d a c') :=
  ⟨.mixR h.1,g,h.2⟩
lemma fair_tensorL (g : Vital b) (h : Fair k c c') :
    Fair k (.tensor n m d c b) (.tensor n m d c' b) := ⟨.tensorL h.1,h.2,g⟩
lemma fair_tensorR (g : Vital a) (h : Fair k c c') :
    Fair k (.tensor n m d a c) (.tensor n m d a c') := ⟨.tensorR h.1,g,h.2⟩
end

lemma run_frame (f : Ctl → Ctl) (e : ∀ {k a b}, Fair k a b → Fair k (f a) (f b))
    (o : Run Fair u c c') : Run Fair u (f c) (f c') := o.map f e

lemma run_last {a : Ctl} (o : Run Fair u c c') (g : Fair k c' a) : Run Fair (u ++ [k]) c a :=
  o.trans (.cons g (.nil _))

/-! ## A measure on the state -/

def weigh : Code → ℕ
  | .one | .ax _ => 1
  | .ex _ p | .wk _ p | .par p | .ctr p => weigh p + 1
  | .mix _ p q | .tensor _ p q | .cut _ p q => weigh p + weigh q + 1

/-- The rules that packets still have to cross and the frames that are
still open. -/
def Ctl.load : Ctl → ℕ
  | .done _ => 0
  | .cut _ _ _ p q => 3 * (weigh p + weigh q) + 3
  | .send _ _ _ _ p => 3 * weigh p + 1
  | .ex _ _ c | .wk _ c | .par c | .ctr c | .turn _ _ c | .wait _ _ _ _ _ _ c
  | .seal _ _ _ _ c => c.load + 1
  | .mix _ _ _ a b | .tensor _ _ _ a b | .fire _ _ _ _ _ a b => a.load + b.load + 1

/-- Labels whose moves only take syntax apart or close frames. The
others are the equations and the two moves that create new cuts. -/
def Label.steady : Label → Bool
  | .silent | .main _ | .resume => false
  | _ => true

theorem Go.load (h : Go k c c') (e : k.steady = true) : c'.load < c.load := by
  induction h with
  | exposeL | exposeR | receive | reveal | first | second | resume => cases e
  | underEx _ i | underWk _ i | underPar _ i | underCtr _ i | mixL _ i | mixR _ i
  | tensorL _ i | tensorR _ i | fireL _ i | fireR _ i | underTurn _ i | underWait _ i
  | underSeal _ i => have := i e; simp only [Ctl.load]; omega
  | _ => simp only [Ctl.load,weigh]; omega

/-- A run without equations and without new cuts is bounded by the
present load. -/
theorem Run.load (h : Run Go u c c') (e : ∀ k ∈ u, k.steady = true) :
    u.length + c'.load ≤ c.load := by
  induction h with
  | nil => simp
  | cons g _ i =>
    have a := g.load (e _ (List.mem_cons_self ..))
    have b := i fun k m => e k (List.mem_cons_of_mem _ m)
    simp only [List.length_cons]
    omega

/-- The packets that are present. -/
def Ctl.packets : Ctl → ℕ
  | .send .. => 1
  | .ex _ _ c | .wk _ c | .par c | .ctr c | .turn _ _ c | .wait _ _ _ _ _ _ c
  | .seal _ _ _ _ c => c.packets
  | .mix _ _ _ a b | .tensor _ _ _ a b | .fire _ _ _ _ _ a b => a.packets + b.packets
  | _ => 0

variable [Fintype ι]

/-! ## A run and its copies -/

/-- Every plug along a run makes one copy, and no other move does. -/
theorem Trail.run [Nonempty ι] (g : Run Fair u c c') (h : Trail P c I S T) :
    ∃ V, V ≤ T ∧ V.card + u.count .plug = T.card ∧ Trail P c' I S V := by
  induction g generalizing T with
  | nil => exact ⟨T,le_rfl,by simp,h⟩
  | cons e _ i =>
    rcases h.forward e.1 e.2 with ⟨n,h⟩|⟨rfl,j,m,h⟩
    · obtain ⟨V,a,b,h⟩ := i h
      exact ⟨V,a,by rw [List.count_cons_of_ne n]; exact b,h⟩
    · obtain ⟨V,a,b,h⟩ := i h
      refine ⟨V,a.trans (Multiset.erase_le ..),?_,h⟩
      have e := Multiset.card_erase_of_mem m
      have := Multiset.card_pos_iff_exists_mem.mpr ⟨j,m⟩
      rw [Nat.pred_eq_sub_one] at e
      simp only [List.count_cons_self]
      omega

lemma Trail.clear (h : Trail P (.done r) I S T) : T = 0 := by cases h with | done e => exact e

/-- A returned literal phase has plugged each hit exactly once. -/
theorem Trail.once [Nonempty ι] (g : Run Fair u c (.done r)) (h : Trail P c I S T) :
    u.count .plug = T.card ∧ Trail P (.done r) I S 0 := by
  obtain ⟨V,_,e,h⟩ := h.run g
  obtain rfl := h.clear
  exact ⟨by simpa using e,h⟩

/-! ## Reaching one chosen hit -/

/-- The state can come to the axiom of wire i without making another
copy, using at most n equations. Then it plugs that axiom. -/
def Reaches (P : Stock ι κ μ) (n : ℕ) (c : Ctl) (I : Row ι) (S T : Multiset ι) (i : ι) : Prop :=
  ∃ u a b, Run Fair u c a ∧ .plug ∉ u ∧ u.count .silent ≤ n ∧ Fair .plug a b ∧
    Trail P b I S (T.erase i)

lemma Reaches.under (h : Reaches P n c I S T i) (f : Ctl → Ctl)
    (e : ∀ {k a b}, Fair k a b → Fair k (f a) (f b))
    (g : ∀ {c V}, Trail P c I S V → Trail P (f c) J S V) : Reaches P n (f c) J S T i := by
  obtain ⟨u,a,b,r,m,s,j,t⟩ := h
  exact ⟨u,f a,f b,r.map f e,m,s,e j,g t⟩

lemma Reaches.left (h : Reaches P n c I S T i) (m : i ∈ T) (f : Ctl → Ctl)
    (e : ∀ {k a b}, Fair k a b → Fair k (f a) (f b))
    (g : ∀ {c V}, Trail P c I S V → Trail P (f c) J U (V + T')) :
    Reaches P n (f c) J U (T + T') i := by
  obtain ⟨u,a,b,r,m',s,j,t⟩ := h
  exact ⟨u,f a,f b,r.map f e,m',s,e j,by rw [Multiset.erase_add_left_pos _ m]; exact g t⟩

lemma Reaches.right (h : Reaches P n c I S T i) (m : i ∈ T) (f : Ctl → Ctl)
    (e : ∀ {k a b}, Fair k a b → Fair k (f a) (f b))
    (g : ∀ {c V}, Trail P c I S V → Trail P (f c) J U (T' + V)) :
    Reaches P n (f c) J U (T' + T) i := by
  obtain ⟨u,a,b,r,m',s,j,t⟩ := h
  exact ⟨u,f a,f b,r.map f e,m',s,e j,by rw [Multiset.erase_add_right_pos _ m]; exact g t⟩

omit [Fintype ι] in
lemma Reaches.before [Fintype ι] (g : Fair k c c') (e : k ≠ .plug) (e' : k ≠ .silent)
    (h : Reaches P n c' I S T i) : Reaches P n c I S T i := by
  obtain ⟨u,a,b,r,m,s,j,t⟩ := h
  exact ⟨k::u,a,b,.cons g r,by simp [m,Ne.symm e],by rwa [List.count_cons_of_ne e'],j,t⟩

section
variable [Nonempty ι]

lemma send_vital (h : Path p α) (g : Good P α) :
    Vital (.send P.face (ctx P.row) P.code (stamp α) p) :=
  (vital_iff (holds_of h.paint g.nd) rfl).mpr g.vital

omit [Nonempty ι] in
lemma send_trail (h : Path p α) (g : Good P α) :
    Trail P (.send P.face (ctx P.row) P.code (stamp α) p) (kept α) (lots α) (lots α) :=
  .send rfl rfl rfl rfl (holds_of h.paint g.nd) g rfl rfl rfl

omit [Fintype ι] [Nonempty ι] in
lemma path_clean (h : Path p α) : Clean p (source (stamp α)) := by
  rw [← ctx_whole]; exact h.paint.clean

omit [Fintype ι] [Nonempty ι] in
lemma one_mark {a : ℕ} (g : Good P [(hit (atom a false i),true),(hit (atom a true i),true)]) :
    False := by
  have h := g.charged
  simp only [stamp_cons,charged_true] at h
  have := h.1.trans h.2.1.symm
  cases this

theorem Path.reach (h : Path p α) (g : Good P α) (m : i ∈ lots α) :
    Reaches P 0 (.send P.face (ctx P.row) P.code (stamp α) p) (kept α) (lots α) (lots α) i := by
  induction h with
  | one j => simp at m
  | ax a j b b' =>
    rcases b with _|_ <;> rcases b' with _|_
    · simp at m
    · have n : lots [(hit (atom a false j),false),(hit (atom a true j),true)] = {j} := by
        simp [atom_support]
      have e : lit a true = P.face := (charged_true.mp (charged_false.mp g.charged)).1
      rw [n,Multiset.mem_singleton] at m
      subst m
      refine ⟨[],_,_,.nil _,by simp,by simp,⟨.plugR e,trivial⟩,.done (by simp [n]) ?_⟩
      rw [n]
      exact ax_right e g
    · have n : lots [(hit (atom a false j),true),(hit (atom a true j),false)] = {j} := by
        simp [atom_support]
      have e : lit a false = P.face := (charged_true.mp g.charged).1
      rw [n,Multiset.mem_singleton] at m
      subst m
      refine ⟨[],_,_,.nil _,by simp,by simp,⟨.plugL e,trivial⟩,.done (by simp [n]) ?_⟩
      rw [n]
      exact ax_left e g
    · exact (one_mark g).elim
  | @ex s p α h j =>
    have g' := (good_ex s).mp g
    have t := path_clean (Path.ex s h)
    rw [stamp_ex] at t ⊢
    rw [lots_ex] at m ⊢
    refine .before ⟨.ex t,send_vital h g'⟩ (by simp) (by simp) ?_
    exact (j g' m).under _ fair_ex fun h => .ex rfl rfl h
  | wk A h j =>
    have t := path_clean (Path.wk A h)
    rw [lots_false] at m ⊢
    refine .before ⟨.wk t,send_vital h g.wk⟩ (by simp) (by simp) ?_
    exact (j g.wk m).under _ fair_wk fun h => .wk rfl h
  | @par p x y α h j =>
    have t := path_clean (Path.par h)
    rw [stamp_cons,par_ty] at t ⊢
    rw [lots_false] at m ⊢
    refine .before ⟨.par t,send_vital h g.par⟩ (by simp) (by simp) ?_
    have := j g.par (by simpa using m)
    simp only [lots_false,kept_false] at this ⊢
    exact this.under _ fair_par fun h => .par rfl h
  | @ctr p x y z α b a hx hy h j =>
    have t := path_clean (Path.ctr a hx hy h)
    have e : stamp ((x,b)::(y,b)::α) = (z.ty,b)::(z.ty,b)::stamp α := by
      rw [stamp_cons,stamp_cons,← a.types.1,a.types.2]
    cases b with
    | false =>
      have v := send_vital h (g.ctr a)
      have := j (g.ctr a) (by simpa using m)
      rw [e] at this v
      simp only [lots_false,kept_false] at this ⊢
      refine .before ⟨.ctr t,v⟩ (by simp) (by simp) ?_
      exact this.under _ fair_ctr fun h => .ctr rfl a h
    | true =>
      have g' := g.split a hx hy
      have v := send_vital h g'
      have := j g' (by rwa [← lots_sum a])
      have w := (charged_true.mp g.charged).1
      rw [e,← lots_sum a] at this
      rw [e] at v
      rw [stamp_cons,w] at t ⊢
      rw [w] at this v
      exact this.before ⟨.split t,v⟩ (by simp) (by simp)
  | @tensor p q a b α β h h' j j' =>
    have t := path_clean (Path.tensor h h')
    obtain ⟨g₁,g₂⟩ := g.tensor
    have v := send_vital h g₁
    have v' := send_vital h' g₂
    rw [stamp_cons,stamp_app,← stamp_len (α:=α)] at t ⊢
    rw [lots_false,lots_app] at m ⊢
    refine .before ⟨.tensor t,v,v'⟩ (by simp) (by simp) ?_
    have n₁ : (rest (stamp α)).length = (kept α).length := by rw [stamp_rest,ctx_len]
    have n₂ : (rest (stamp β)).length = (kept β).length := by rw [stamp_rest,ctx_len]
    rcases Multiset.mem_add.mp m with m|m
    · have := j g₁ (by simpa using m)
      simp only [lots_false,kept_false] at this
      refine this.left m (fun c => .tensor _ _ _ c _) (fair_tensorL v') fun h =>
        .tensor n₁ n₂ (ctx_len _) (by rw [kept_false,kept_app]) rfl rfl h ?_
      have := send_trail h' g₂
      rwa [lots_false,kept_false] at this
    · have := j' g₂ (by simpa using m)
      simp only [lots_false,kept_false] at this
      refine this.right m (fun c => .tensor _ _ _ _ c) (fair_tensorR v) fun h' =>
        .tensor n₁ n₂ (ctx_len _) (by rw [kept_false,kept_app]) rfl rfl ?_ h'
      have := send_trail h g₁
      rwa [lots_false,kept_false] at this
  | @mix p q α β h h' j j' =>
    have t := path_clean (Path.mix h h')
    obtain ⟨g₁,g₂⟩ := g.mix
    have v := send_vital h g₁
    have v' := send_vital h' g₂
    rw [stamp_app,← stamp_len (α:=α)] at t ⊢
    rw [lots_app] at m ⊢
    refine .before ⟨.mix t,v,v'⟩ (by simp) (by simp) ?_
    have n₁ : (rest (stamp α)).length = (kept α).length := by rw [stamp_rest,ctx_len]
    have n₂ : (rest (stamp β)).length = (kept β).length := by rw [stamp_rest,ctx_len]
    rcases Multiset.mem_add.mp m with m|m
    · exact (j g₁ m).left m (fun c => .mix _ _ _ c _) (fair_mixL v') fun h =>
        .mix n₁ n₂ (ctx_len _) kept_app rfl rfl h (send_trail h' g₂)
    · exact (j' g₂ m).right m (fun c => .mix _ _ _ _ c) (fair_mixR v) fun h' =>
        .mix n₁ n₂ (ctx_len _) kept_app rfl rfl (send_trail h g₁) h'

/-- Any pending copy can be the next one. -/
theorem Trail.reach (h : Trail P c I S T) (m : i ∈ T) : Reaches P 1 c I S T i := by
  induction h with
  | done e => rw [e] at m; cases m
  | @send A D Q p w α I S T a b e d h g j s t =>
    obtain ⟨q,u,f⟩ := h.firm
    have k := path_of f rfl g
    subst a b e d j s t
    obtain ⟨v,a,b,r,n,z,e,t⟩ := k.reach g m
    rw [ctx_whole] at u
    exact ⟨.silent::v,a,b,.cons ⟨.receive u,send_vital k g⟩ r,by simp [n],
      by rw [List.count_cons_self]; omega,e,t⟩
  | ex e e' _ j => exact (j m).under _ fair_ex fun h => .ex e e' h
  | wk e _ j => exact (j m).under _ fair_wk fun h => .wk e h
  | par e _ j => exact (j m).under _ fair_par fun h => .par e h
  | ctr e a _ j => exact (j m).under _ fair_ctr fun h => .ctr e a h
  | mix a b d e f f' h g j j' =>
    subst f'
    rcases Multiset.mem_add.mp m with m|m
    · exact (j m).left m (fun c => .mix _ _ _ c _) (fair_mixL g.vital) fun h =>
        .mix a b d e f rfl h g
    · exact (j' m).right m (fun c => .mix _ _ _ _ c) (fair_mixR h.vital) fun g =>
        .mix a b d e f rfl h g
  | tensor a b d e f f' h g j j' =>
    subst f'
    rcases Multiset.mem_add.mp m with m|m
    · exact (j m).left m (fun c => .tensor _ _ _ c _) (fair_tensorL g.vital) fun h =>
        .tensor a b d e f rfl h g
    · exact (j' m).right m (fun c => .tensor _ _ _ _ c) (fair_tensorR h.vital) fun g =>
        .tensor a b d e f rfl h g

/-! ## Finishing -/

theorem Path.finish (h : Path p α) (g : Good P α) : ∃ u r, .silent ∉ u ∧
    Run Fair u (.send P.face (ctx P.row) P.code (stamp α) p) (.done r) := by
  induction h with
  | one j => exact ⟨[.cross .one false],_,by simp,.cons ⟨.one,trivial⟩ (.nil _)⟩
  | ax a j b b' =>
    rcases b with _|_ <;> rcases b' with _|_
    · exact ⟨[.cross .ax false],_,by simp,.cons ⟨.ax a,trivial⟩ (.nil _)⟩
    · have e : lit a true = P.face := (charged_true.mp (charged_false.mp g.charged)).1
      exact ⟨[.plug],_,by simp,.cons ⟨.plugR e,trivial⟩ (.nil _)⟩
    · have e : lit a false = P.face := (charged_true.mp g.charged).1
      exact ⟨[.plug],_,by simp,.cons ⟨.plugL e,trivial⟩ (.nil _)⟩
    · exact (one_mark g).elim
  | ex s h j =>
    have g' := (good_ex s).mp g
    have t := path_clean (Path.ex s h)
    rw [stamp_ex] at t ⊢
    obtain ⟨u,r,n,o⟩ := j g'
    exact ⟨_::(u ++ [_]),_,by simp [n],.cons ⟨.ex t,send_vital h g'⟩
      (run_last (run_frame (Ctl.ex _ _) fair_ex o) ⟨.closeEx,trivial⟩)⟩
  | wk A h j =>
    obtain ⟨u,r,n,o⟩ := j g.wk
    exact ⟨_::(u ++ [_]),_,by simp [n],.cons ⟨.wk (path_clean (Path.wk A h)),send_vital h g.wk⟩
      (run_last (run_frame (Ctl.wk _) fair_wk o) ⟨.closeWk,trivial⟩)⟩
  | @par p x y α h j =>
    have t := path_clean (Path.par h)
    rw [stamp_cons,par_ty] at t ⊢
    obtain ⟨u,r,n,o⟩ := j g.par
    exact ⟨_::(u ++ [_]),_,by simp [n],.cons ⟨.par t,send_vital h g.par⟩
      (run_last (run_frame Ctl.par fair_par o) ⟨.closePar,trivial⟩)⟩
  | @ctr p x y z α b a hx hy h j =>
    have t := path_clean (Path.ctr a hx hy h)
    have e : stamp ((x,b)::(y,b)::α) = (z.ty,b)::(z.ty,b)::stamp α := by
      rw [stamp_cons,stamp_cons,← a.types.1,a.types.2]
    cases b with
    | false =>
      have v := send_vital h (g.ctr a)
      obtain ⟨u,r,n,o⟩ := j (g.ctr a)
      rw [e] at o v
      exact ⟨_::(u ++ [_]),_,by simp [n],.cons ⟨.ctr t,v⟩
        (run_last (run_frame Ctl.ctr fair_ctr o) ⟨.closeCtr,trivial⟩)⟩
    | true =>
      have g' := g.split a hx hy
      have v := send_vital h g'
      obtain ⟨u,r,n,o⟩ := j g'
      have w := (charged_true.mp g.charged).1
      rw [e] at o v
      rw [stamp_cons,w] at t ⊢
      rw [w] at o v
      exact ⟨_::u,_,by simp [n],.cons ⟨.split t,v⟩ o⟩
  | @tensor p q a b α β h h' j j' =>
    have t := path_clean (Path.tensor h h')
    obtain ⟨g₁,g₂⟩ := g.tensor
    have v := send_vital h g₁
    have v' := send_vital h' g₂
    rw [stamp_cons,stamp_app,← stamp_len (α:=α)] at t ⊢
    obtain ⟨u,r,n,o⟩ := j g₁
    obtain ⟨u',r',n',o'⟩ := j' g₂
    exact ⟨_::(u ++ (u' ++ [_])),_,by simp [n,n'],.cons ⟨.tensor t,v,v'⟩
      ((run_frame (Ctl.tensor _ _ _ · _) (fair_tensorL v') o).trans
        (run_last (run_frame (Ctl.tensor _ _ _ _) (fair_tensorR trivial) o') ⟨.closeTensor,trivial⟩))⟩
  | @mix p q α β h h' j j' =>
    have t := path_clean (Path.mix h h')
    obtain ⟨g₁,g₂⟩ := g.mix
    have v := send_vital h g₁
    have v' := send_vital h' g₂
    rw [stamp_app,← stamp_len (α:=α)] at t ⊢
    obtain ⟨u,r,n,o⟩ := j g₁
    obtain ⟨u',r',n',o'⟩ := j' g₂
    exact ⟨_::(u ++ (u' ++ [_])),_,by simp [n,n'],.cons ⟨.mix t,v,v'⟩
      ((run_frame (Ctl.mix _ _ _ · _) (fair_mixL v') o).trans
        (run_last (run_frame (Ctl.mix _ _ _ _) (fair_mixR trivial) o') ⟨.closeMix,trivial⟩))⟩

/-- Every related state returns, with at most one equation for each
packet that is present now. -/
theorem Trail.finish (h : Trail P c I S T) :
    ∃ u r, u.count .silent ≤ c.packets ∧ Run Fair u c (.done r) := by
  induction h with
  | done => exact ⟨[],_,by simp,.nil _⟩
  | @send A D Q p w α I S T a b e d h g j s t =>
    obtain ⟨q,u,f⟩ := h.firm
    have k := path_of f rfl g
    subst a b e d j s t
    obtain ⟨v,r,n,o⟩ := k.finish g
    rw [ctx_whole] at u
    exact ⟨.silent::v,r,by simp [Ctl.packets,List.count_eq_zero.mpr n],
      .cons ⟨.receive u,send_vital k g⟩ o⟩
  | ex _ _ _ j =>
    obtain ⟨u,r,n,o⟩ := j
    exact ⟨u ++ [_],_,by simpa [Ctl.packets] using n,
      (run_last (run_frame (Ctl.ex _ _) fair_ex o) ⟨.closeEx,trivial⟩)⟩
  | wk _ _ j =>
    obtain ⟨u,r,n,o⟩ := j
    exact ⟨u ++ [_],_,by simpa [Ctl.packets] using n,
      (run_last (run_frame (Ctl.wk _) fair_wk o) ⟨.closeWk,trivial⟩)⟩
  | par _ _ j =>
    obtain ⟨u,r,n,o⟩ := j
    exact ⟨u ++ [_],_,by simpa [Ctl.packets] using n,
      (run_last (run_frame Ctl.par fair_par o) ⟨.closePar,trivial⟩)⟩
  | ctr _ _ _ j =>
    obtain ⟨u,r,n,o⟩ := j
    exact ⟨u ++ [_],_,by simpa [Ctl.packets] using n,
      (run_last (run_frame Ctl.ctr fair_ctr o) ⟨.closeCtr,trivial⟩)⟩
  | mix _ _ _ _ _ _ h g j j' =>
    obtain ⟨u,r,n,o⟩ := j
    obtain ⟨u',r',n',o'⟩ := j'
    refine ⟨u ++ (u' ++ [_]),_,?_,(run_frame (Ctl.mix _ _ _ · _) (fair_mixL g.vital) o).trans
      (run_last (run_frame (Ctl.mix _ _ _ _) (fair_mixR trivial) o') ⟨.closeMix,trivial⟩)⟩
    simp only [List.count_append,Ctl.packets,List.count_singleton]
    simpa using add_le_add n n'
  | tensor _ _ _ _ _ _ h g j j' =>
    obtain ⟨u,r,n,o⟩ := j
    obtain ⟨u',r',n',o'⟩ := j'
    refine ⟨u ++ (u' ++ [_]),_,?_,(run_frame (Ctl.tensor _ _ _ · _) (fair_tensorL g.vital) o).trans
      (run_last (run_frame (Ctl.tensor _ _ _ _) (fair_tensorR trivial) o') ⟨.closeTensor,trivial⟩)⟩
    simp only [List.count_append,Ctl.packets,List.count_singleton]
    simpa using add_le_add n n'

/-- The box has made its last copy. The state still has rules to cross
and frames to close, and this work makes no further copy. -/
theorem Trail.settle (h : Trail P c I S 0) :
    ∃ u r, .plug ∉ u ∧ Run Fair u c (.done r) ∧ Trail P (.done r) I S 0 := by
  obtain ⟨u,r,_,g⟩ := h.finish
  obtain ⟨e,t⟩ := h.once g
  exact ⟨u,r,List.count_eq_zero.mp (by simpa using e),g,t⟩

end

end PWS.LKStar.Units.Structural.Stepwise
