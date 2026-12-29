import ProofsWithoutSyntax.LKStarG11TopMFSim

/-! # Mix-free paths without `∗`: contexts, finite paths and the reserve, with units -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Weak.Marked.FreeMF

-- Contraction of constants is a local choice of calculus.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.MixFree (PathIn)
open PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural.Perm PWS.LKStar.Units.Structural.MixFree
open PWS.LKStar.Units.Structural.Weak.Marked.Free

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}
  {l k j : List Addr} {σ : Addr → Addr} {n m : ℕ}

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

theorem fstep_sim (a : FStep p q) (h : MGood p) : Sim A B p q := by
  induction a with
  | rule d w => exact rule_sim d w
  | perm d => exact rotation_sim d
  | ctx C e i =>
    have k := i (Context.good h)
    exact ⟨Runs.ctx C k.1 h,Runs.ctx C k.2 ((FEq.one (.ctx C e)).good h)⟩

lemma feq_of_iso (wid : pol.wide = true) {a b : WPT} (h : MGood (embed a)) (w : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b)) :
    FEq (embed a) (embed b) := by
  have hp := embed_good a |>.mp h
  have hq := embed_good b |>.mp w
  rw [embed_concl,embed_concl] at d
  exact (hubIso_iff_fEq wid (Γ:=a.concl) ⟨hp.1,rfl,hp.2⟩ ⟨hq.1,d.symm,hp.2⟩).mp
    (e.ordinary hp hq)

def Continue (A B : Formula) (p q : MPT) (n : ℕ) : Prop :=
  ∀ {l u j}, Code A B p l u → Safe p.concl (j++l) → n ≤ (j++l).length →
    ∃ k v r, Code A B q k v ∧ (j++l).Perm (r++k) ∧ Walk (pad A B j u) (pad A B r v)

lemma Runs.continue (a : Runs A B p q) (h : MGood p) : Continue A B p q (mMixes p + 1) := by
  intro l u j c s n
  cases j with
  | nil => simp [c.length] at n
  | cons z j =>
    have sf : Safe p.concl (z::(j++l)) := s
    obtain ⟨k,v,b,d⟩ := a c sf.zright
    cases d with
    | same e r =>
      exact ⟨_,_,_,b,e.append_left (z::j),r.pad _ _ _⟩
    | take e r =>
      have w : MGood (pad A B (z::j) u) :=
        (c.interpret (s.right.good h A B)).pad A B (z::j) |>.good
          (by rw [← pad_append]; exact s.good h A B)
      have t : (z::j).Perm (j++[z]) := by slot_perm
      have g := perm_pad t w
      rw [pad_append] at g
      exact ⟨_,_,j,b,(show ((z::j)++l).Perm (j++(z::l)) from by slot_perm).trans
        (e.append_left j),g.trans (r.pad A B j)⟩
    | @give x e r =>
      refine ⟨_,_,(z::j)++[x],b,(e.append_left _).trans (by slot_perm),?_⟩
      rw [pad_append]
      exact r.pad A B (z::j)

lemma Continue.trans (a : Continue A B p q n) (b : Continue A B q t m)
    (eq : p.concl = q.concl) : Continue A B p t (max n m) := by
  intro l u j c s hn
  obtain ⟨k,v,r,d,e,f⟩ := a c s (le_trans (le_max_left _ _) hn)
  have s' := s.perm e
  rw [eq] at s'
  obtain ⟨k',v',r',d',e',f'⟩ := b d s' (by rw [← e.length_eq]; exact le_trans (le_max_right _ _) hn)
  exact ⟨_,_,_,d',e.trans e',f.trans f'⟩

lemma Continue.mono (a : Continue A B p q n) (d : n ≤ m) : Continue A B p q m :=
  fun c s h => a c s (d.trans h)

theorem reserve (a : FEq p q) (h : MGood p) (A B : Formula) :
    ∃ n, Continue A B p q n ∧ Continue A B q p n := by
  induction a with
  | rel p q e =>
    have r : Sim A B p q := fstep_sim e h
    exact ⟨_,Continue.mono (Runs.continue r.1 h) (le_max_left _ _),
      Continue.mono (Runs.continue r.2 ((FEq.one e).good h)) (le_max_right _ _)⟩
  | refl =>
    exact ⟨0,fun c _ _ => ⟨_,_,_,c,.rfl,Walk.refl _⟩,fun c _ _ => ⟨_,_,_,c,.rfl,Walk.refl _⟩⟩
  | symm _ _ e i =>
    obtain ⟨n,l,r⟩ := i ((FEq.symm e).good h)
    exact ⟨_,r,l⟩
  | trans _ _ _ e f i j =>
    obtain ⟨n,l,r⟩ := i h
    obtain ⟨m,u,v⟩ := j (FEq.good e h)
    exact ⟨_, Continue.trans l u (FEq.structural e).2,
      by rw [max_comm]; exact Continue.trans v r (FEq.structural f).2.symm⟩

theorem simulate (a : FEq p q) (h : MGood p)
    (mp : mMixes p = 0) (mq : mMixes q = 0) (A B : Formula) :
    ∃ n, ∀ l : List Addr, Safe p.concl l → n ≤ l.length → Walk (Marked.pad A B l p) (Marked.pad A B l q) := by
  obtain ⟨n,f,_⟩ := reserve a h A B
  refine ⟨n,fun l s hn => ?_⟩
  obtain ⟨k,v,r,d,e,g⟩ := f (j:=l) (Code.base A B mp) (by simpa) (by simpa)
  obtain ⟨rfl,rfl⟩ := d.empty mq
  simp only [List.append_nil] at e
  exact g.trans (perm_pad e.symm (g.good (s.good h A B)))

lemma double_wk :
    Route (.un .ctr x (.wk (2::x) (.conj A B) (.wk (3::x) (.conj A B) p)))
      (.wk x (.conj A B) p) := by
  intro h
  have a := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) h).1
  have e := Walk.rule (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) h (by simp [mMixes])
  have d : Apart x p.concl := by
    intro y m
    have n : y ≠ 3::x := by rintro rfl; exact m h.un.wk.1.2
    have b : (MPT.wk (3::x) (.conj A B) p).concl y ≠ none := by simp [MPT.concl,addRoot,n,m]
    exact ⟨fun f => n (a.only _ b f),fun f => n (h.un.wk.2 _ _ b a.main
      (f.trans (List.suffix_cons _ _)))⟩
  simp only [MPT.readdress,show dropCopy x 3 (3::x) = x from drop_append x 3 [],
    fixed_outside h.un.wk.wk d (σ:=dropCopy x 3) (fun _ a => drop_out a.1)] at e
  exact e

/-- Build a common contraction tree with enough leaves. Its shape and
addresses depend on the chosen bound, never on a generator. -/
lemma absorbSlots (n : ℕ) (h : MGood (.wk x (.conj A B) p)) (w : MGood (.wk x (.conj A B) q)) :
    ∃ l : List Addr, Safe p.concl l ∧ n ≤ l.length ∧
      (Walk (Marked.pad A B l p) (Marked.pad A B l q) → Walk (.wk x (.conj A B) p) (.wk x (.conj A B) q)) := by
  induction n generalizing x p q with
  | zero => exact ⟨[],.nil,le_refl _,fun a => a.wk⟩
  | succ n i =>
    have hp := double_good h
    have hq := double_good w
    obtain ⟨l,s,len,close⟩ := i hp.un hq.un
    refine ⟨l++[3::x],safe_pad (A:=A) (B:=B) (by rw [pad_append]; exact s.good hp.un.wk A B),
      by simpa,?_⟩
    rw [pad_append,pad_append]
    exact fun e => (double_wk hp).symm.trans ((close e).un.trans (double_wk hq))

/-- The unrestricted path is internal to this construction. All edges
of its output preserve the Mix count and have the weakened root in scope. -/
theorem withRoot (a : FEq p q) (mp : mMixes p = 0) (mq : mMixes q = 0)
    (h : MGood (.wk x (.conj A B) p)) :
    Walk (.wk x (.conj A B) p) (.wk x (.conj A B) q) := by
  obtain ⟨n,f⟩ := simulate a h.wk mp mq A B
  obtain ⟨l,s,len,g⟩ := absorbSlots n h (a.wk.good h)
  exact g (f l s len)

lemma undo_push (h : MGood p) (m : p.concl x = some (.conj A B)) (b : bound p < n) :
    Walk (double x A B (p.readdress (pushCopy x n))) p := by
  have w := pushed_good h m b
  have e := Walk.rule (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) w (by simp [mMixes])
  have d := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) w).1
  have a := drop_children w.un.wk d
  have k : p.concl x ≠ none := by simp [m]
  have child := respects_push h k b
  have pri (y) (o : p.Principals y) :
      (p.readdress (pushCopy x n)).Principals (pushCopy x n y) := by
    clear h w e d a m k b child
    induction p <;> simp only [MPT.readdress,MPT.Principals,Equiv.apply_eq_iff_eq] at * <;> tauto
  have i : p.readdress id = p := by
    clear h w e d a m k b child pri
    induction p <;> simp [MPT.readdress, *]
  have eq : (p.readdress (pushCopy x n)).readdress (dropCopy x 3) = p := by
    rw [readdress_twice]
    refine Eq.trans ?_ i
    apply readdress_congr h.1 _ (fun _ _ _ => rfl)
    · intro y v
      change dropCopy x 3 (pushCopy x n y) = y
      by_cases f : x <:+ y
      · rw [← h.2 x y k v f,push_main]
        exact drop_append x 3 []
      rw [push_out n f,drop_out f]
    intro y o j
    simp only [Function.comp_apply, child y o j,a _ (pri y o)]
  rw [eq] at e
  exact e

theorem walk_conj (wid : pol.wide = true) {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0)
    (m : (embed a).concl x = some (.conj A B)) : Walk (embed a) (embed b) := by
  let n := max (bound (embed a)) (bound (embed b)) + 1
  have l : bound (embed a) < n := Nat.lt_succ_of_le (le_max_left _ _)
  have r : bound (embed b) < n := Nat.lt_succ_of_le (le_max_right _ _)
  have m' := d ▸ m
  have k := respects_push hp (x:=x) (by simp [m]) l
  have g := respects_push hq (x:=x) (by simp [m']) r
  have u := pushed_good hp m l
  have v := pushed_good hq m' r
  have eq : ((embed a).readdress (pushCopy x n)).concl =
      ((embed b).readdress (pushCopy x n)).concl := by
    funext y
    rw [concl_readdress _ _ k,concl_readdress _ _ g,d]
  have path : FEq ((embed a).readdress (pushCopy x n)) ((embed b).readdress (pushCopy x n)) := by
    have h := u.un.wk
    have w := v.un.wk
    have iso := e.transport hp hq k g
    rw [← embed_readdress] at h w
    rw [← embed_readdress,← embed_readdress] at eq iso ⊢
    exact feq_of_iso wid h w eq iso
  have mid := withRoot path (by rwa [mMixes_addr]) (by rwa [mMixes_addr]) u.un
  exact (undo_push hp m l).symm.trans (mid.un.trans (undo_push hq m' r))

/-- The weakening stack can be reordered using only adjacent exchanges. -/
lemma pads_pop (a : Pads p t) (h : MGood t) (n : p.concl x = none) (m : t.concl x = some A) :
    ∃ v, Pads p v ∧ Walk t (.wk x A v) := by
  induction a with
  | base => rw [n] at m; contradiction
  | @wk y D t d i =>
    by_cases l : x = y
    · subst y
      simp [MPT.concl,addRoot] at m
      subst D
      exact ⟨_,d,Walk.refl _⟩
    obtain ⟨v,a,e⟩ := i h.wk (by simpa [MPT.concl,addRoot,l] using m)
    have w := e.wk (x:=y) (A:=D)
    exact ⟨_,.wk a,w.trans (Walk.rule .ww (w.good h))⟩

lemma pads_align (a : Pads p t) (b : Pads p q) (ht : MGood t) (hq : MGood q)
    (c : t.concl = q.concl) : Walk t q := by
  induction b generalizing t with
  | base =>
    cases a with
    | base => exact Walk.refl _
    | @wk x A v a =>
      have n : p.concl x ≠ none := by rw [← c]; exact ht.wk_self
      exact (n ((a.sub ht.wk n).symm.trans ht.1.2)).elim
  | @wk x A q b i =>
    have n : p.concl x = none := by
      by_contra m
      exact m ((b.sub hq.wk m).symm.trans hq.1.2)
    obtain ⟨v,d,m⟩ := pads_pop a ht n (A:=A) (by rw [c]; simp [MPT.concl,addRoot])
    have w := m.good ht
    have f : v.concl = q.concl := by
      funext z
      by_cases l : z = x
      · subst z; exact w.1.2.trans hq.1.2.symm
      simpa [MPT.concl,addRoot,l] using congrFun (m.concl.symm.trans c) z
    exact m.trans (i d w.wk hq.wk f).wk

def OneAx (p : MPT) := ∃ u s k, Walk p u ∧ Seed s k ∧ Pads (embed s) u

lemma OneAx.ctr (a : OneAx p) (h : MGood (.un .ctr x p)) : OneAx (.un .ctr x p) := by
  obtain ⟨v,s,c,w,sd,d⟩ := a
  obtain ⟨D,l,k,_⟩ := ctr_seq_ne_none h.1.2.1
  have b := w.good h.un
  rw [w.concl] at l k
  have remove (j i : ℕ) (c : Copies j i) (m : v.concl (j::x) = some D)
      (gone : (embed s).concl (j::x) = none) : OneAx (.un .ctr x p) := by
    obtain ⟨u,g,r⟩ := pads_pop d b gone m
    have e := (w.trans r).un (x:=x) (r:=.ctr)
    have t := Walk.rule (.o2 c) (e.good h) (by simp [mMixes])
    obtain ⟨_,_,f,q⟩ := sd.rename (dropCopy x i)
    exact ⟨_,_,_,e.trans t,f,q ▸ g.rename (dropCopy x i)⟩
  by_cases i : (embed s).concl (2::x) = none
  · exact remove 2 3 (.inl ⟨rfl,rfl⟩) l i
  by_cases j : (embed s).concl (3::x) = none
  · exact remove 3 2 (.inr ⟨rfl,rfl⟩) k j
  have e := ((d.sub b i).symm.trans l).trans (k.symm.trans (d.sub b j))
  simpa using sd.apart i j e

theorem literal_normal {a : WPT} (h : MGood (embed a)) (l : Literals (embed a).concl)
    (m : mMixes (embed a) = 0) : OneAx (embed a) := by
  induction a with
  | one => exact ⟨_,_,_,Walk.refl _,.one,.base⟩
  | ax => exact ⟨_,_,_,Walk.refl _,.ax,.base⟩
  | and => exact (Literals.and_false l h).elim
  | mix => simp [embed,mMixes] at m
  | wk x D p i =>
    obtain ⟨_,_,_,e,s,d⟩ := i h.wk (Literals.wk l h) m
    exact ⟨_,_,_,e.wk,s,.wk d⟩
  | un r x p i =>
    obtain ⟨rfl,b⟩ := Literals.un l h
    exact (i h.un b m).ctr h

private def axView : PT → Option PT
  | .ax x y n => some (.ax x y n)
  | .one x => some (.one x)
  | _ => none

private lemma ax_view {a b : PT} (e : PermEq a b) : axView a = axView b := by
  induction e with
  | rel _ _ s =>
    cases s with
    | root r => cases r <;> rfl
    | _ => rfl
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

private lemma seed_view {s : WPT} {k : PT} (a : Seed s k) : axView k = some k := by
  cases a <;> rfl

private lemma seed_det {s t : WPT} {k : PT} (a : Seed s k) (b : Seed t k) : s = t := by
  cases a <;> cases b <;> rfl

theorem walk_literals {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0)
    (l : Literals (embed a).concl) : Walk (embed a) (embed b) := by
  obtain ⟨u,s,x,i,sx,g⟩ := literal_normal hp l ma
  obtain ⟨v,t,y,j,ty,k⟩ := literal_normal hq (d ▸ l) mb
  obtain ⟨p,rfl,cp⟩ := g.ax_core sx
  obtain ⟨q,rfl,cq⟩ := k.ax_core ty
  have a' := i.good hp
  have b' := j.good hq
  have c := i.concl.symm.trans (d.trans j.concl)
  have ep := (embed_good _).mp a'
  have eq := (embed_good _).mp b'
  have f := ((i.sound hp).symm.trans (e.trans (j.sound hq))).ordinary ep eq
  have r := f.core_perm ep eq (by simpa using c.symm)
  rw [cp,cq] at r
  obtain rfl : x = y := Option.some.inj ((seed_view sx).symm.trans ((ax_view r).trans (seed_view ty)))
  obtain rfl := seed_det sx ty
  exact i.trans ((pads_align g k a' b' c).trans j.symm)

lemma Route.fillR :
    Route (.un (.or₀ B) x p) (.un .or₂ x (.wk (1::x) B p)) := by
  intro h
  have b := h.child_none h.un_seq 1
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨A,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=0::x) (by simp [URule.digits]))
  apply Walk.symm
  apply Walk.rule .o3b
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 1::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma Route.fillL :
    Route (.un (.or₁ A) x p) (.un .or₂ x (.wk (0::x) A p)) := by
  intro h
  have b := h.child_none h.un_seq 0
  simp [MPT.concl,unOp,URule.digits] at b
  obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp
    (URule.input_ne_none h.1.2.1 (z:=1::x) (by simp [URule.digits]))
  apply Walk.symm
  apply Walk.rule .o3a
  refine h.build ⟨⟨h.un.1,b⟩,by simp [URule.seq,MPT.concl,addRoot,k],
    by simp [MPT.concl,addRoot,h.1.2.2]⟩ ?_
  funext y
  by_cases e : y = 0::x
  · simp [MPT.concl,e,b,unOp,URule.digits]
  simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e,k]

lemma Route.fillBoth : Route (.wk x (.disj A B) p)
    (.un .or₂ x (.wk (1::x) B (.wk (0::x) A p))) := by
  intro h
  have n := apart_none (h.apart.down 0)
  have w : MGood (.un (.or₀ B) x (.wk (0::x) A p)) := by
    refine h.build ⟨⟨h.wk.1,n⟩,by simp [URule.seq,MPT.concl,addRoot],
      by simp [MPT.concl,addRoot,h.1.2]⟩ ?_
    funext y
    by_cases e : y = 0::x
    · simp [MPT.concl,e,addRoot,unOp,URule.digits,n]
    simp [MPT.concl,addRoot,URule.seq,unOp,URule.digits,e]
  exact (Walk.rule .o3c w).symm.trans (Route.fillR w)

/-- Expose a chosen occurrence, returning an ordinary premise. -/
theorem open_or {a : WPT} (h : MGood (embed a)) (m : mMixes (embed a) = 0)
    (e : (embed a).concl x = some (.disj A B)) :
    ∃ b, Walk (embed a) (embed (.un .or₂ x b)) ∧ cost b < cost a := by
  induction a with
  | one =>
    simp only [embed,MPT.concl,oneOp] at e
    split_ifs at e
    cases e
  | ax =>
    simp only [embed,MPT.concl,axOp] at e
    split_ifs at e <;> cases e
  | mix => simp [embed,mMixes] at m
  | wk y D a i =>
    by_cases d : x = y
    · subst y
      simp [embed,MPT.concl,addRoot] at e
      subst D
      exact ⟨.wk (1::x) B (.wk (0::x) A a), Route.fillBoth h,
        by simp [cost,orWeight]; omega⟩
    have f : (embed a).concl x = some (.disj A B) := by
      simpa [embed,MPT.concl,addRoot,d] using e
    have l := h.apart x (by simp [f])
    obtain ⟨b,j,k⟩ := i h.wk m f
    have r := j.wk (x:=y) (A:=D)
    exact ⟨.wk y D b,r.trans (Route.intoUn l (r.good h)),by simp [cost,k]⟩
  | un r y a i =>
    by_cases d : x = y
    · subst y
      cases r with
      | or₀ D => exact ⟨.wk (1::x) D a,Route.fillR h,by simp [cost,unaryWeight]⟩
      | or₁ D => exact ⟨.wk (0::x) D a,Route.fillL h,by simp [cost,unaryWeight]⟩
      | or₂ => exact ⟨a,Walk.refl _,by simp [cost,unaryWeight]⟩
      | ctr =>
        obtain ⟨D,l,k,u⟩ := ctr_seq_ne_none h.1.2.1
        have c := ctr_seq_eq l k u
        change (MPT.un .ctr x (embed a)).concl x = _ at e
        rw [MPT.concl,unOp_self,c] at e
        cases Option.some.inj e
        contradiction
    have l := roots_indep h.2 h.un_seq (show (embed (WPT.un r y a)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : (embed a).concl x = some (.disj A B) := by
      simpa only [embed,MPT.concl,unOp_of_ne _ _ d (l.symm.not_mem_inputs r)] using e
    obtain ⟨b,j,k⟩ := i h.un m f
    have v := j.un (r:=r) (x:=y)
    exact ⟨.un r y b,v.trans (Walk.perm (.uu l (v.good h))),by simp [cost,k]⟩
  | and y a b i j =>
    by_cases d : x = y
    · subst y
      simp only [embed,MPT.concl,andOp_self,andSeq,andV] at e
      split at e <;> cases e
    have l := roots_indep h.2 h.and_self (show (embed (WPT.and y a b)).concl x ≠ none from
      by rw [e]; simp) (Ne.symm d)
    have f : ((embed a).concl x).or ((embed b).concl x) = some (.disj A B) :=
      (and_concl_of_ne d (l.symm.ne_cons 0) (l.symm.ne_cons 1)).symm.trans e
    change mMixes (embed a) + mMixes (embed b) = 0 at m
    obtain ⟨ma,mb⟩ := Nat.add_eq_zero_iff.mp m
    rcases h.1.2.2.2.2.2.2 x with u|u
    · obtain ⟨v,r,k⟩ := j h.and.2 mb ((or_eq_right u).symm.trans f)
      have w := r.andR (x:=y) (t:=embed a)
      exact ⟨.and y a v,w.trans (Walk.perm (.andR l (w.good h))),by simp [cost,k]⟩
    obtain ⟨v,r,k⟩ := i h.and.1 ma ((or_eq_left u).symm.trans f)
    have w := r.andL (x:=y) (t:=embed b)
    exact ⟨.and y v b,w.trans (Walk.perm (.andL l (w.good h))),by simp [cost,k]⟩

lemma Walk.mixes_eq (e : Walk p q) : mMixes p = mMixes q := by
  induction e with
  | rel _ _ a => exact a.2
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem walk_of_iso (wid : pol.wide = true) {a b : WPT} (hp : MGood (embed a)) (hq : MGood (embed b))
    (d : (embed a).concl = (embed b).concl) (e : Iso (embed a) (embed b))
    (ma : mMixes (embed a) = 0) (mb : mMixes (embed b) = 0) : Walk (embed a) (embed b) := by
  by_cases l : Literals (embed a).concl
  · exact walk_literals hp hq d e ma mb l
  unfold Literals at l
  push Not at l
  obtain ⟨x,D,m,n⟩ := l
  cases D with
  | lit | top | bot => exact (n trivial).elim
  | conj A B => exact walk_conj wid hp hq d e ma mb m
  | disj A B =>
    obtain ⟨a',u,k⟩ := open_or hp ma m
    obtain ⟨b',v,_⟩ := open_or hq mb (d ▸ m)
    have h := u.good hp
    have w := v.good hq
    have eq := u.concl.symm.trans (d.trans v.concl)
    have iso := (u.sound hp).symm.trans (e.trans (v.sound hq))
    obtain ⟨c,f⟩ := reflect_or h w eq iso
    have j := walk_of_iso wid (a:=a') (b:=b') h.un w.un c f
      (u.mixes_eq.symm.trans ma) (v.mixes_eq.symm.trans mb)
    exact u.trans (j.un.trans v.symm)
termination_by cost a

end PWS.LKStar.Units.Structural.Weak.Marked.FreeMF
