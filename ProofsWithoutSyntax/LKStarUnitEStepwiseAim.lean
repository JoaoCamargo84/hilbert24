import ProofsWithoutSyntax.LKStarUnitEStepwiseCast

/-! # Opening a literal edge

The two codes at a cut are printed at the two ports of a batch. If the
first port has a hit then both premises are exposed and the packet
starts there. If it has none the first premise is a weakening. The
orientation of the box is the side from which the state starts. -/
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
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Structural.Atomic (Port Wires Allowed allocate terms substitute compose Decodes)
open PWS.LKStar.Units.Structural.Elementary (Batch)

variable {b : Batch} {xs ys : List Addr} {A B : Formula} {L M : Seq} {p q p' q' : Code}
  {k : Label} {c c' : Ctl} {o : Bool} {P : Port}

/-- The port, listed first, shows the code. This compares two given
drawings and does not mention a cut. -/
structure Sits (P : Port) (xs : List Addr) (B : Formula) (L : Seq) (p : Code) : Prop where
  u : Boundary P.Γ (P.x::xs) (B::L)
  free : Free p (B::L)
  iso : P.X.toData.Iso (u.print free).cp.toData

lemma Sits.face (s : Sits P xs B L p) : B = lit P.a P.s :=
  Option.some.inj ((List.cons.inj s.u.map).1.symm.trans P.lit)

lemma Sits.change (s : Sits P xs B L p) (h : Convert (B::L) p q) : Sits P xs B L q :=
  ⟨s.u,h.dst,iso_trans s.iso (related_iff.mp (h.path s.u))⟩

lemma rename_val {ι κ : Type} (f : ι → κ) (x : Cell ι) : (x.rename f).val ≠ none ↔ x.val ≠ none := by
  cases x <;> simp [Cell.rename,Cell.val]

/-- The wires of the port at the sockets of the code. -/
theorem Sits.flat (s : Sits P xs B L p) : ∃ (N : NetAt P.ι) (_ : Decodes P.Γ P.g P.rows N)
    (x : Cell P.ι) (l : Row P.ι), Flat P.Γ (P.x::xs) N (x::l) ∧ Holds p (x::l) ∧ x.ty = B ∧
      ctx l = L ∧ (Nonempty P.Hit ↔ x.val ≠ none) := by
  obtain ⟨N,d⟩ := Atomic.decode P.d (PWS.LKStar.Units.Image.joinOK_of_iso (iso_symm s.iso) (Paper.joins _))
  obtain ⟨r,h⟩ := flat_exists (a:=P.d) d s.u.enum
  cases r with
  | nil => cases h.types
  | cons x l =>
    obtain ⟨v,g⟩ := flat_view (a:=P.d) d h s.u.inc serial_inj
    obtain ⟨e,t⟩ := rep_of_view s.u s.free g (v.map s.iso)
    rw [ctx_tag] at e
    obtain ⟨e,f⟩ := List.cons.inj e
    exact ⟨N,d,x,l,h,t,e,f,(hit_iff v).trans (rename_val serial x)⟩

/-- Both ports together list the wires of a batch. -/
theorem Sits.plan (s : Sits b.L xs A L p) (t : Sits b.R ys B M q) :
    ∃ π : Plan b xs ys, Holds p (π.x::π.l) ∧ Holds q (π.y::π.m) ∧ π.x.ty = A ∧ ctx π.l = L ∧
      π.y.ty = B ∧ ctx π.m = M ∧ (Nonempty b.L.Hit ↔ π.x.val ≠ none) ∧
      (Nonempty b.R.Hit ↔ π.y.val ≠ none) := by
  obtain ⟨N,d,x,l,h,g,e,f,z⟩ := s.flat
  obtain ⟨N',d',y,m,h',g',e',f',z'⟩ := t.flat
  exact ⟨⟨N,N',d,d',x,l,y,m,h,h'⟩,g,g',e,f,e',f',z,z'⟩

lemma holds_nd {ι : Type} [Fintype ι] {l : Row ι} (h : Holds p l) : (ends l).Nodup := by
  have n := h.sound.nd
  rw [ends_tag] at n
  exact n.of_map

lemma lit_bit {ι : Type} {x : Cell ι} {l : Row ι} (h : Paint p (x::l))
    (c : LitHead p (ctx (x::l))) : x.val ≠ none := by
  have e := (h.light.unique c.choose_spec).2
  cases x with
  | gap => cases e
  | hit => simp [Cell.val]

lemma bit_lit {ι : Type} {x : Cell ι} {l : Row ι} (h : Paint p (x::l)) (c : x.val ≠ none) :
    LitHead p (ctx (x::l)) := by
  cases x with
  | gap => exact (c rfl).elim
  | hit => exact ⟨_,h.light⟩

/-- The packet that starts at a hit port owes a copy for each hit. -/
theorem Plan.send (π : Plan b xs ys) (i : Perm.Incomp b.L.Γ) (hp : Holds p (π.x::π.l))
    (hq : Holds q (π.y::π.m)) (cp : LitHead p (ctx (π.x::π.l)))
    (cq : LitHead q (ctx (π.y::π.m))) :
    ∃ (v : Expansion b.R.ι) (h : Paint q (hit ⟨lit b.L.a (!b.L.s),v⟩ :: π.m)),
      Trail (π.stock h) (.send (lit b.L.a b.L.s) (ctx π.m) q (port (lit b.L.a b.L.s) (ctx π.l)) p)
        π.l π.hits (pendingOf Finset.univ) := by
  rw [π.hits_univ]
  obtain ⟨N,M,d,e,x,l,y,m,hl,hr⟩ := π
  have kp := hp.paint cp.clean
  have kq := hq.paint cq.clean
  have tx := port_type hl
  have ty := port_type hr
  rw [← b.frame.atom,b.frame.sign] at ty
  rcases y with B|⟨B,v⟩
  · exact (lit_bit kq cq rfl).elim
  change B = _ at ty
  subst B
  refine ⟨v,kq,.send rfl rfl rfl (α:=(x,true)::passive l) ?_ (by simpa using hp) ?_ (by simp)
    (roster_terms hl).symm (roster_terms hl).symm⟩
  · rw [stamp_head,tx]
  refine ⟨?_,?_,pass_idle d e hl b.allowed i,?_,by simpa using holds_nd hp⟩
  · rw [stamp_head,tx]
    exact by simp [port,Charged,Stock.face,Plan.stock]
  · intro z m o
    rcases List.mem_cons.mp m with rfl|m
    · exact lit_bit kp cp
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      cases o
  · exact pass_copy d e hl b.allowed (List.cons.inj hr.slots).1

lemma pass_quiet (π : Plan b xs ys) (h : π.hits = 0) (t : Paint p π.l) :
    Paint p π.kept := by
  have u : ∀ i, ¬ b.L.used i := by
    intro i
    rw [← (Atomic.terms_spec π.d).2]
    change i ∉ π.hits
    rw [h]
    exact Multiset.notMem_zero _
  have k : π.move = fun i => Expansion.one (Atomic.keep b.R.ι u i) := by
    funext i
    simp [Plan.move,Atomic.Allocation.replace,Atomic.keep,
      mt ((allocate b.allowed π.d π.e).exactHit i).mpr (u i)]
  have r : dye π.move = Cell.rename (Atomic.keep b.R.ι u) := by
    funext x
    cases x with
    | gap => rfl
    | hit v => simp [dye,tint,k,Atomic.grow_rename,Cell.rename,Perm.Val.rename]
  rw [Plan.kept,r]
  exact t.rename _

/-- A blank port. The box has nothing to copy, and the second context
only gets blank sockets. -/
theorem Plan.blank (π : Plan b xs ys) (hp : Holds (.wk A p) (π.x::π.l))
    (cp : Clean p (ctx π.l)) (e : π.x.ty = A) : (Finset.univ : Finset b.L.Hit) = ∅ ∧
      Paint p π.kept ∧ π.bank = blanks (ctx π.m) := by
  have c : Clean (.wk A p) (ctx (π.x::π.l)) := by
    rw [ctx_cons,e]; exact ⟨_,.wk A cp.choose_spec⟩
  have k := hp.paint c
  have z : π.x = gap A ∧ Paint p π.l := by
    generalize e : π.x::π.l = r at k
    cases k with
    | wk _ k => obtain ⟨a,b⟩ := List.cons.inj e; exact ⟨a,b ▸ k⟩
  have h : π.hits = 0 := by
    have s := (List.cons.inj π.left.slots).1
    rw [z.1] at s
    change terms (π.N b.L.x) = 0
    rw [s]
    rfl
  refine ⟨pending_zero.mp (π.hits_univ.trans h),pass_quiet π h z.2,?_⟩
  rw [Plan.bank,h,clones_zero]

/-! ## The four ways to start -/

theorem cast_left (s : Sits b.L xs A L p) (t : Sits b.R ys A.dual M q)
    (cp : LitHead p (A::L)) (cq : LitHead q (A.dual::M)) :
    Cast b true xs ys (.send A M q (port A L) p) Finset.univ := by
  obtain ⟨π,hp,hq,e,rfl,e',rfl,_⟩ := s.plan t
  have f := s.face
  rw [← e] at cp
  rw [← e'] at cq
  obtain ⟨v,h,t⟩ := π.send s.u.inc hp hq cp cq
  rw [f]
  exact .straight π h t

theorem cast_right (s : Sits b.L ys A.dual M q) (t : Sits b.R xs A L p)
    (cp : LitHead p (A::L)) (cq : LitHead q (A.dual::M)) :
    Cast b false xs ys (.turn M.length L.length (.send A.dual L p (port A.dual M) q))
      Finset.univ := by
  obtain ⟨π,hq,hp,e,rfl,e',rfl,_⟩ := s.plan t
  have f := s.face
  rw [← e'] at cp
  rw [← e] at cq
  obtain ⟨v,h,t⟩ := π.send s.u.inc hq hp cq cp
  rw [f]
  exact .turned π h (ctx_len _) (ctx_len _) t

theorem cast_dropL (s : Sits b.L xs A L (.wk A p)) (t : Sits b.R ys A.dual M q)
    (c : Clean p L) : (Finset.univ : Finset b.L.Hit) = ∅ ∧
      Cast b true xs ys (.done (p.fill L.length M)) Finset.univ := by
  obtain ⟨π,hp,_,e,rfl,_,rfl,_⟩ := s.plan t
  obtain ⟨z,h,f⟩ := π.blank hp c e
  refine ⟨z,.done π z ?_⟩
  have n : (ctx π.l).length = π.kept.length := by simp [Plan.kept]
  rw [f,n]
  exact h.fill _

theorem cast_dropR (s : Sits b.L ys A.dual M (.wk A.dual q)) (t : Sits b.R xs A L p)
    (c : Clean q M) : (Finset.univ : Finset b.L.Hit) = ∅ ∧
      Cast b false xs ys (.done (q.pad L)) Finset.univ := by
  obtain ⟨π,hq,_,e,rfl,_,rfl,_⟩ := s.plan t
  obtain ⟨z,h,f⟩ := π.blank hq c e
  refine ⟨z,.shut π z ?_⟩
  rw [f]
  exact h.pad _

/-! ## Answering a choice of the box -/

/-- The first move after an orientation has been chosen. -/
def firstMove (b : Batch) (o : Bool) : Label :=
  if (Finset.univ : Finset b.L.Hit) = ∅ then .drop else .take o

lemma univ_empty : (Finset.univ : Finset b.L.Hit) = ∅ ↔ ¬ Nonempty b.L.Hit := by
  rw [Finset.univ_eq_empty_iff,not_nonempty_iff]

section
variable {ι : Type} [Fintype ι] [Nonempty ι] {x : Cell ι} {l : Row ι}

/-- A blank head is exposed as a weakening by one equation. -/
lemma expose_blank (h : Holds p (x::l)) (e : x.val = none) :
    ∃ p', Clean p' (ctx l) ∧ Convert (ctx (x::l)) p (.wk x.ty p') := by
  cases x with
  | hit => cases e
  | gap A =>
    have s : Sound (tag serial l) := Sound.ungap h.sound
    obtain ⟨p',k⟩ := firm_code s.factor
    have k := k.rename (Function.invFun (serial (ι:=ι)))
    rw [untag] at k
    have g : Holds (.wk A p') (gap A::l) := holds_of (.wk A k.paint) (holds_nd h)
    have u := Rep.equate h g
    rw [ctx_tag] at u
    exact ⟨p',k.paint.clean,u⟩

/-- A hit head is exposed by one equation. -/
lemma expose_hit (h : Holds p (x::l)) (e : x.val ≠ none) :
    ∃ p', LitHead p' (ctx (x::l)) ∧ Convert (ctx (x::l)) p p' := by
  obtain ⟨p',u,k⟩ := h.firm
  exact ⟨p',bit_lit k.paint e,u⟩

end

theorem cast_open_left (s : Sits b.L xs A L p) (t : Sits b.R ys A.dual M q) :
    ∃ u a c, Run Fair u (.cut A L M p q) a ∧ (∀ k ∈ u, k = .silent) ∧ u.length ≤ 2 ∧
      Fair (firstMove b true) a c ∧ Cast b true xs ys c Finset.univ := by
  have f := s.face
  obtain ⟨π,hp,hq,e,rfl,e',rfl,n,n'⟩ := s.plan t
  by_cases h : Nonempty b.L.Hit
  · obtain ⟨p',cp,vp⟩ := expose_hit hp (n.mp h)
    obtain ⟨q',cq,vq⟩ := expose_hit hq (n'.mp (b.allowed h))
    rw [ctx_cons,e] at cp vp
    rw [ctx_cons,e'] at cq vq
    refine ⟨[.silent,.silent],_,_,.cons ⟨.exposeL vp,trivial⟩ (.cons ⟨.exposeR vq,trivial⟩
      (.nil _)),by simp,by simp,⟨?_,?_⟩,cast_left (s.change vp) (t.change vq) cp cq⟩
    · rw [firstMove,ite_eq_right (mt univ_empty.mp (not_not.mpr h))]
      exact .left cp cq (by rw [f]; trivial)
    · exact (cast_left (s.change vp) (t.change vq) cp cq).vital
  · obtain ⟨p',cp,vp⟩ := expose_blank hp (not_not.mp (mt n.mpr h))
    rw [ctx_cons,e] at vp
    refine ⟨[.silent],_,_,.cons ⟨.exposeL vp,trivial⟩ (.nil _),by simp,by simp,
      ⟨?_,(cast_dropL (s.change vp) t cp).2.vital⟩,(cast_dropL (s.change vp) t cp).2⟩
    rw [firstMove,ite_eq_left (univ_empty.mpr h)]
    exact .dropL cp

theorem cast_open_right (s : Sits b.L ys A.dual M q) (t : Sits b.R xs A L p) :
    ∃ u a c, Run Fair u (.cut A L M p q) a ∧ (∀ k ∈ u, k = .silent) ∧ u.length ≤ 2 ∧
      Fair (firstMove b false) a c ∧ Cast b false xs ys c Finset.univ := by
  have f := s.face
  obtain ⟨π,hq,hp,e,rfl,e',rfl,n,n'⟩ := s.plan t
  by_cases h : Nonempty b.L.Hit
  · obtain ⟨q',cq,vq⟩ := expose_hit hq (n.mp h)
    obtain ⟨p',cp,vp⟩ := expose_hit hp (n'.mp (b.allowed h))
    rw [ctx_cons,e'] at cp vp
    rw [ctx_cons,e] at cq vq
    refine ⟨[.silent,.silent],_,_,.cons ⟨.exposeL vp,trivial⟩ (.cons ⟨.exposeR vq,trivial⟩
      (.nil _)),by simp,by simp,⟨?_,?_⟩,cast_right (s.change vq) (t.change vp) cp cq⟩
    · rw [firstMove,ite_eq_right (mt univ_empty.mp (not_not.mpr h))]
      exact .right cp cq (by rw [f]; trivial)
    · exact (cast_right (s.change vq) (t.change vp) cp cq).vital
  · obtain ⟨q',cq,vq⟩ := expose_blank hq (not_not.mp (mt n.mpr h))
    rw [ctx_cons,e] at vq
    refine ⟨[.silent],_,_,.cons ⟨.exposeR vq,trivial⟩ (.nil _),by simp,by simp,
      ⟨?_,(cast_dropR (s.change vq) t cq).2.vital⟩,(cast_dropR (s.change vq) t cq).2⟩
    rw [firstMove,ite_eq_left (univ_empty.mpr h)]
    exact .dropR cq

end PWS.LKStar.Units.Structural.Stepwise
