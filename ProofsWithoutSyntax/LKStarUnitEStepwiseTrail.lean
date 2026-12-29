import ProofsWithoutSyntax.LKStarUnitEStepwiseFirm

/-! # A literal state and the copies that are still pending

`Trail P c I S T` reads the present state. The list I has the sockets
that are kept, S has the hits this part of the state is responsible
for, and T those whose copy has not been made yet. Crossing a rule
changes the syntax and leaves the box alone. Reaching an axiom makes
exactly one copy. -/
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
  {I J : Row ι} {S T S' T' : Multiset ι}

/-! ## The check on marks -/

/-- Each marked socket of a receiver is hit. A clean receiver shows
its hits, and one equation makes any receiver clean. This inspects
the packets that are present now and nothing else. -/
def Vital : Ctl → Prop
  | .send _ _ _ w p => ∃ q v, Convert (source w) p q ∧ Light q (source w) v ∧
      List.Forall₂ (fun a b => a.2 = true → b = true) w v
  | .ex _ _ c | .wk _ c | .par c | .ctr c | .turn _ _ c | .wait _ _ _ _ _ _ c
  | .seal _ _ _ _ c => Vital c
  | .mix _ _ _ a b | .tensor _ _ _ a b | .fire _ _ _ _ _ a b => Vital a ∧ Vital b
  | _ => True

lemma marks_bits : List.Forall₂ (fun (a : Formula × Bool) (b : Bool) => a.2 = true → b = true)
    (stamp α) (bits (whole α)) ↔ ∀ x ∈ α, x.2 = true → x.1.val ≠ none := by
  induction α with
  | nil => simp [stamp,whole,bits]
  | cons x α i =>
    rw [stamp_cons,whole_cons,bits_cons,List.forall₂_cons,i]
    have e : (bit x.1 = true) ↔ x.1.val ≠ none := by
      rw [bit,Option.isSome_iff_ne_none]
    simp [e]

section
variable [Fintype ι]

theorem vital_iff [Nonempty ι] (h : Holds p (whole α)) (e : stamp α = w) :
    Vital (.send A D Q w p) ↔ ∀ x ∈ α, x.2 = true → x.1.val ≠ none := by
  subst e
  rw [← marks_bits]
  constructor
  · rintro ⟨q,v,u,g,j⟩
    rw [← ctx_whole] at u g
    have k := (h.change u).paint ⟨_,g⟩
    rw [(g.unique k.light).2] at j
    exact j
  · intro j
    obtain ⟨q,u,g⟩ := h.firm
    rw [ctx_whole] at u
    exact ⟨q,_,u,by rw [← ctx_whole]; exact g.paint.light,j⟩

/-! ## The relation -/

inductive Trail (P : Stock ι κ μ) : Ctl → Row ι → Multiset ι → Multiset ι → Prop
  /- Returned. Every hit has its copy, and the copies of the context are
  joined in the sockets on the right. -/
  | done {r : Code} {I : Row ι} {S T : Multiset ι} : T = 0 →
      Paint r (I.map (dye P.move) ++ clones P.copy S P.row) → Trail P (.done r) I S T
  /- A packet. The pending copies are the hits below its marks. -/
  | send {A : Formula} {D : Seq} {Q p : Code} {w : Mask} {α : Roster ι} {I : Row ι}
      {S T : Multiset ι} : A = P.face → D = ctx P.row → Q = P.code → stamp α = w →
      Holds p (whole α) → Good P α → I = kept α → S = lots α → T = lots α →
      Trail P (.send A D Q w p) I S T
  | ex {s : Shuffle} {w : Mask} {c : Ctl} {α : Roster ι} {I : Row ι} {S T : Multiset ι} :
      stamp α = w → I = kept (s.act α) → Trail P c (kept α) S T → Trail P (.ex s w c) I S T
  | wk {B : Formula} {c : Ctl} {I J : Row ι} {S T : Multiset ι} : I = gap B :: J →
      Trail P c J S T → Trail P (.wk B c) I S T
  | par {x y : Cell ι} {c : Ctl} {I J : Row ι} {S T : Multiset ι} :
      I = Compound.par x y :: J → Trail P c (x::y::J) S T → Trail P (.par c) I S T
  | ctr {x y z : Cell ι} {c : Ctl} {I J : Row ι} {S T : Multiset ι} : I = z::J →
      AddCell x y z → Trail P c (x::y::J) S T → Trail P (.ctr c) I S T
  | mix {n m d : ℕ} {a b : Ctl} {I J K : Row ι} {S T S' T' U V : Multiset ι} :
      n = I.length → m = J.length → d = P.row.length → K = I ++ J → U = S + S' →
      V = T + T' → Trail P a I S T → Trail P b J S' T' → Trail P (.mix n m d a b) K U V
  | tensor {n m d : ℕ} {u v : Val ι} {a b : Ctl} {I J K : Row ι}
      {S T S' T' U V : Multiset ι} : n = I.length → m = J.length → d = P.row.length →
      K = hit (Perm.andVal u v) :: (I ++ J) → U = S + S' → V = T + T' →
      Trail P a (hit u::I) S T → Trail P b (hit v::J) S' T' →
      Trail P (.tensor n m d a b) K U V

theorem Trail.vital [Nonempty ι] (h : Trail P c I S T) : Vital c := by
  induction h with
  | done => trivial
  | send _ _ _ e h g => exact (vital_iff h e).mpr g.vital
  | ex _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ _ i => exact i
  | mix _ _ _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ _ _ i j => exact ⟨i,j⟩

/-- No copy is requested twice and none is requested outside S. -/
theorem Trail.pending (h : Trail P c I S T) : T ≤ S := by
  induction h with
  | done e => subst e; exact Multiset.zero_le _
  | send _ _ _ _ _ _ _ a b => rw [a,b]
  | ex _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ _ i => exact i
  | mix _ _ _ _ a b _ _ i j | tensor _ _ _ _ a b _ _ i j => subst a b; exact add_le_add i j

/-! ## Closing a frame -/

omit [Fintype ι] in
lemma reroute_kept {m' : Row μ} {f : ι → Expansion μ} (s : Shuffle) (e : stamp α = w)
    (h : Paint q ((kept α).map (dye f) ++ m')) :
    Paint (.ex (route s w) q) ((kept (s.act α)).map (dye f) ++ m') := by
  have t := Paint.ex (route s w) h
  have n : (rest w).length = (kept α).length := by rw [← e,stamp_rest,ctx_len]
  unfold route at *
  rw [show (rest w).length = ((kept α).map (dye f)).length by rw [List.length_map,n],
    Shuffle.front_append,← Shuffle.map,← e,kept_ex] at t
  simpa only [e,n,List.length_map] using t

/-- What a move does to the box. Every label but one leaves the
pending copies alone. A plug makes one of them. -/
def Copied (P : Stock ι κ μ) (k : Label) (c : Ctl) (I : Row ι) (S T : Multiset ι) : Prop :=
  (k ≠ .plug ∧ Trail P c I S T) ∨ (k = .plug ∧ ∃ i ∈ T, Trail P c I S (T.erase i))

lemma Copied.under (h : Copied P k c I S T)
    (f : ∀ {V}, Trail P c I S V → Trail P c' J S V) : Copied P k c' J S T := by
  rcases h with ⟨n,h⟩|⟨e,i,m,h⟩
  · exact .inl ⟨n,f h⟩
  · exact .inr ⟨e,i,m,f h⟩

lemma Copied.left {U : Multiset ι} (h : Copied P k c I S T)
    (f : ∀ {V}, Trail P c I S V → Trail P c' J U (V + T')) :
    Copied P k c' J U (T + T') := by
  rcases h with ⟨n,h⟩|⟨e,i,m,h⟩
  · exact .inl ⟨n,f h⟩
  · exact .inr ⟨e,i,Multiset.mem_add.mpr (.inl m),by
      rw [Multiset.erase_add_left_pos _ m]; exact f h⟩

lemma Copied.right {U : Multiset ι} (h : Copied P k c I S T)
    (f : ∀ {V}, Trail P c I S V → Trail P c' J U (T' + V)) :
    Copied P k c' J U (T' + T) := by
  rcases h with ⟨n,h⟩|⟨e,i,m,h⟩
  · exact .inl ⟨n,f h⟩
  · exact .inr ⟨e,i,Multiset.mem_add.mpr (.inr m),by
      rw [Multiset.erase_add_right_pos _ m]; exact f h⟩

/-! ## Crossing one rule -/

section
variable {i : ι} {a : ℕ}

omit [Fintype ι] in
theorem ax_idle (g : Good P [(hit (atom a false i),false),(hit (atom a true i),false)]) :
    Paint ((Code.ax a).fill 2 (ctx P.row))
      (([hit (atom a false i),hit (atom a true i)] : Row ι).map (dye P.move) ++
        clones P.copy 0 P.row) := by
  obtain ⟨j,hj⟩ := g.idle.1 i (by
    simp only [kept_false,ends_cons,atom_support]
    cases P.sign <;> simp)
  simp only [clones_zero,List.map_cons,List.map_nil,dye,tint_atom,hj]
  exact (Paint.ax a j).fill _

omit [Fintype ι] in
theorem ax_left (e : lit a false = P.face)
    (g : Good P [(hit (atom a false i),true),(hit (atom a true i),false)]) :
    Paint P.code (([hit (atom a true i)] : Row ι).map (dye P.move) ++
      clones P.copy {i} P.row) := by
  have t := g.active i (by simp [atom_support])
  have o := P.paint
  obtain ⟨u,v⟩ := Formula.lit.inj e
  rw [← u,← v] at o
  simp only [clones_one,List.map_cons,List.map_nil,dye,tint_atom,t,List.singleton_append]
  exact o.rename (P.copy i)

omit [Fintype ι] in
theorem ax_right (e : lit a true = P.face)
    (g : Good P [(hit (atom a false i),false),(hit (atom a true i),true)]) :
    Paint P.code (([hit (atom a false i)] : Row ι).map (dye P.move) ++
      clones P.copy {i} P.row) := by
  have t := g.active i (by simp [atom_support])
  have o := P.paint
  obtain ⟨u,v⟩ := Formula.lit.inj e
  rw [← u,← v] at o
  simp only [clones_one,List.map_cons,List.map_nil,dye,tint_atom,t,List.singleton_append]
  exact o.rename (P.copy i)

end

/-- An unmarked truth axiom keeps its wire. -/
theorem one_idle {i : ι} (g : Good P [(hit (truth i),false)]) :
    Paint (Code.one.fill 1 (ctx P.row))
      (([hit (truth i)] : Row ι).map (dye P.move) ++ clones P.copy 0 P.row) := by
  obtain ⟨j,hj⟩ := solo_truth (g.idle.2 (hit (truth i)) (by simp) _ rfl)
  simp only [clones_zero,List.map_cons,List.map_nil,dye,tint_truth,hj]
  exact (Paint.one j).fill _

/-- Every admissible move of the state is matched. A plug copies the
wire of the axiom that the packet has reached. -/
theorem Trail.forward [Nonempty ι] (g : Go k c c') (h : Trail P c I S T) (ok : Vital c') :
    Copied P k c' I S T := by
  induction g generalizing I S T with
  | receive e =>
    cases h with
    | send a b c d h g e' f f' =>
      subst d
      refine .inl ⟨by simp,.send a b c rfl (h.change ?_) g e' f f'⟩
      rwa [ctx_whole]
  | one =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨i,rfl⟩ := scan_one ⟨h.paint (by rw [ctx_whole,d]; exact ⟨_,.one⟩),d⟩
      subst ha hb hc e' f f'
      refine .inl ⟨by simp,.done (by simp) ?_⟩
      exact one_idle g
  | ax a =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨i,rfl⟩ := scan_ax ⟨h.paint (by rw [ctx_whole,d]; exact ⟨_,.ax a⟩),d⟩
      subst ha hb hc e' f f'
      refine .inl ⟨by simp,.done (by simp) ?_⟩
      exact ax_idle g
  | @plugL A D Q a e =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨i,rfl⟩ := scan_ax ⟨h.paint (by rw [ctx_whole,d]; exact ⟨_,.ax a⟩),d⟩
      subst ha hb hc e' f f'
      have n : lots [(hit (atom a false i),true),(hit (atom a true i),false)] = {i} := by
        simp [atom_support]
      refine .inr ⟨rfl,i,by simp [n],.done (by simp [n]) ?_⟩
      rw [n]
      exact ax_left e g
  | @plugR A D Q a e =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨i,rfl⟩ := scan_ax ⟨h.paint (by rw [ctx_whole,d]; exact ⟨_,.ax a⟩),d⟩
      subst ha hb hc e' f f'
      have n : lots [(hit (atom a false i),false),(hit (atom a true i),true)] = {i} := by
        simp [atom_support]
      refine .inr ⟨rfl,i,by simp [n],.done (by simp [n]) ?_⟩
      rw [n]
      exact ax_right e g
  | @ex A D Q s w p u =>
    cases h with
    | @send _ _ _ _ _ α _ _ _ ha hb hc d h g e' f f' =>
      have v : Scan p (s.rev.act α) w :=
        Scan.exchange ⟨h.paint (by rw [ctx_whole,d]; exact u),d⟩
      have g' := (good_ex (P:=P) (α:=s.rev.act α) s).mp (by rwa [Shuffle.act_rev])
      refine .inl ⟨by simp,.ex v.pat (by rw [e',Shuffle.act_rev])
        (.send ha hb hc v.pat (holds_of v.paint g'.nd) g' rfl ?_ ?_)⟩
      · rw [f,lots_ex]
      · rw [f',lots_ex]
  | wk u =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨β,rfl,v⟩ := Scan.wk ⟨h.paint (by rw [ctx_whole,d]; exact u),d⟩
      exact .inl ⟨by simp,.wk e' (.send ha hb hc v.pat (holds_of v.paint g.wk.nd) g.wk rfl
        (by simpa using f) (by simpa using f'))⟩
  | par u =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨x,y,β,rfl,v⟩ := Scan.par ⟨h.paint (by rw [ctx_whole,d]; exact u),d⟩
      exact .inl ⟨by simp,.par e' (.send ha hb hc v.pat (holds_of v.paint g.par.nd) g.par rfl
        (by simpa using f) (by simpa using f'))⟩
  | ctr u =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨x,y,z,β,rfl,a,v⟩ := Scan.ctr ⟨h.paint (by rw [ctx_whole,d]; exact u),d⟩
      exact .inl ⟨by simp,.ctr e' a (.send ha hb hc v.pat (holds_of v.paint (g.ctr a).nd)
        (g.ctr a) rfl (by simpa using f) (by simpa using f'))⟩
  | split u =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨x,y,z,β,rfl,a,v⟩ := Scan.ctr ⟨h.paint (by rw [ctx_whole,d]; exact u),d⟩
      have n : (ends (whole ((x,true)::(y,true)::β))).Nodup := by
        simpa only [whole_cons,ends_cons,a.draw,support_merge,add_assoc] using g.nd
      have k := (vital_iff (holds_of v.paint n) v.pat).mp ok
      have g' := g.split a (k (x,true) (by simp) rfl) (k (y,true) (by simp) rfl)
      exact .inl ⟨by simp,.send ha hb hc v.pat (holds_of v.paint n) g' e'
        (by rw [f,lots_sum a]) (by rw [f',lots_sum a])⟩
  | mix u =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨β,γ,rfl,v,v'⟩ := Scan.mix ⟨h.paint (by rw [ctx_whole,d]; exact u),d⟩
      refine .inl ⟨by simp,.mix ?_ ?_ ?_ (by rw [e',kept_app]) (by rw [f,lots_app])
        (by rw [f',lots_app])
        (.send ha hb hc v.pat (holds_of v.paint g.mix.1.nd) g.mix.1 rfl rfl rfl)
        (.send ha hb hc v'.pat (holds_of v'.paint g.mix.2.nd) g.mix.2 rfl rfl rfl)⟩
      · rw [v.len]
      · rw [v'.len]
      · rw [hb,ctx_len]
  | tensor u =>
    cases h with
    | send ha hb hc d h g e' f f' =>
      obtain ⟨a,b,β,γ,rfl,_,_,v,v'⟩ := Scan.tensor ⟨h.paint (by rw [ctx_whole,d]; exact u),d⟩
      refine .inl ⟨by simp,.tensor (I:=kept β) (J:=kept γ) ?_ ?_ ?_
        (by rw [e',kept_false,kept_app])
        (by rw [f,lots_false,lots_app]) (by rw [f',lots_false,lots_app])
        (.send ha hb hc v.pat (holds_of v.paint g.tensor.1.nd) g.tensor.1 rfl (by simp) (by simp))
        (.send ha hb hc v'.pat (holds_of v'.paint g.tensor.2.nd) g.tensor.2 rfl
          (by simp) (by simp))⟩
      · rw [v.clen]
      · rw [v'.clen]
      · rw [hb,ctx_len]
  | meet e =>
    cases h with
    | send ha => rw [ha] at e; cases e
  | closeEx =>
    cases h with
    | ex e e' h =>
      cases h with
      | done z h => subst e'; exact .inl ⟨by simp,.done z (reroute_kept _ e h)⟩
  | closeWk =>
    cases h with
    | wk e h =>
      cases h with
      | done z h => subst e; exact .inl ⟨by simp,.done z (.wk _ h)⟩
  | closePar =>
    cases h with
    | par e h =>
      cases h with
      | done z h =>
        subst e
        refine .inl ⟨by simp,.done z ?_⟩
        rw [List.map_cons,dye_par,List.cons_append]
        exact .par h
  | closeCtr =>
    cases h with
    | ctr e a h =>
      cases h with
      | done z h => subst e; exact .inl ⟨by simp,.done z (.ctr (dye_add _ a) h)⟩
  | closeMix =>
    cases h with
    | mix ha hb hc e f f' h g =>
      cases h with
      | done z h =>
        cases g with
        | done z' g =>
          subst ha hb hc e f f' z z'
          refine .inl ⟨by simp,.done (by simp) ?_⟩
          have t := paint_fuse h g
          rwa [List.length_map,List.length_map,← List.map_append] at t
  | closeTensor =>
    cases h with
    | tensor ha hb hc e f f' h g =>
      cases h with
      | done z h =>
        cases g with
        | done z' g =>
          subst ha hb hc e f f' z z'
          refine .inl ⟨by simp,.done (by simp) ?_⟩
          have t := paint_rebuild h g
          rw [List.length_map,List.length_map,← List.map_append] at t
          rw [List.map_cons,dye,tint_tensor]
          exact t
  | underEx _ i =>
    cases h with | ex e e' h => exact (i h ok).under fun h => .ex e e' h
  | underWk _ i =>
    cases h with | wk e h => exact (i h ok).under fun h => .wk e h
  | underPar _ i =>
    cases h with | par e h => exact (i h ok).under fun h => .par e h
  | underCtr _ i =>
    cases h with | ctr e a h => exact (i h ok).under fun h => .ctr e a h
  | mixL _ i =>
    cases h with
    | mix a b c d e f h g => subst f; exact (i h ok.1).left fun h => .mix a b c d e rfl h g
  | mixR _ i =>
    cases h with
    | mix a b c d e f h g => subst f; exact (i g ok.2).right fun g => .mix a b c d e rfl h g
  | tensorL _ i =>
    cases h with
    | tensor a b c d e f h g => subst f; exact (i h ok.1).left fun h => .tensor a b c d e rfl h g
  | tensorR _ i =>
    cases h with
    | tensor a b c d e f h g => subst f; exact (i g ok.2).right fun g => .tensor a b c d e rfl h g
  | _ => cases h

end

end PWS.LKStar.Units.Structural.Stepwise
