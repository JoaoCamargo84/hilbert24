import ProofsWithoutSyntax.LKStarUnitEStepwiseMatch
import ProofsWithoutSyntax.LKStarUnitEGentzenRound

/-! # Every syntactic move has an answer

The panel answers with one move of the same name. Before a frame can
close it finishes the bookkeeping of the premises. This takes a
bounded number of silent moves. An equation needs no answer. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Redex Fresh SimpleRow Reads joinOrder)

variable {A B X Y : Formula} {L M D : Seq} {p q r Q : Code} {n : ℕ} {x y z : Slot}
  {l m d e f k p' : Rows} {U V S T : Mask} {c c' : Ctl} {a b : Panel} {α β γ : Marks} {w t : Mask}
  {j : Label}

lemma rep_at (h : Rep p (x::l)) (e : x.ty = A) (i : Within l U) (u : Convert (A::source U) p q) :
    Rep q (x::l) := h.change (by rw [ctx_cons,e,i.types]; exact u)

lemma rep_head (h : Rep p (x::l)) (e : x.ty = A) (i : Within l U)
    (u : LitHead p (A::source U)) : x.val ≠ none :=
  h.lit (by rw [ctx_cons,e,i.types]; exact u)

/-- Read the marks of a packet on the last rule of its receiver. -/
lemma rep_marks (h : Rep p (input α)) (e : pattern α = w) (u : Clean p (source w)) :
    Reading p α w :=
  ⟨h.clean (by rw [← source_pattern,e]; exact u),h.sound.nd,e⟩

lemma reading_rep (h : Reading p α w) (s : Sound (input α)) : Rep p (input α) := h.paint.rep s

lemma Within.head_inv (h : Within (x::l) U) : ∃ j T, U = (x.ty,j)::T ∧ Within l T ∧
    (bit x = true → j = true) := by
  cases h with
  | @cons _ u _ T a h => exact ⟨u.2,T,by rw [a.1],h,a.2⟩

lemma Within.app_inv (h : Within (l ++ m) U) :
    ∃ S T, U = S ++ T ∧ Within l S ∧ Within m T := by
  induction l generalizing U with
  | nil => exact ⟨[],U,rfl,.nil,h⟩
  | cons x l i =>
    cases h with
    | cons a h =>
      obtain ⟨S,T,rfl,b,c⟩ := i h
      exact ⟨_::S,T,rfl,.cons a b,c⟩

lemma rest_size (h : Within (stay α) U) : (rest (pattern α)).length = U.length := by
  rw [rest_pattern,h.types]; exact List.length_map _

lemma rest_types (h : Within (stay α) U) : rest (pattern α) = source U := by
  rw [rest_pattern,h.types]

lemma sound_paired (h : Sound l) : Elementary.Paired l := by
  have f := h.factor
  clear h
  induction f with
  | one i => exact .one i
  | ax a i => exact .ax a i
  | perm e _ i => exact i.perm e
  | gap B _ i =>
    intro x m k a s
    rcases List.mem_cons.mp m with rfl|m
    · exact a.elim
    · exact i x m k a s
  | par _ i => exact i.join (Elementary.lits_par _ _) (par_ends _ _ _)
  | sum g _ _ _ i => exact i.merge g
  | tensor _ _ _ _ i j => exact i.tensor j
  | mix _ _ i j => exact i.append j

lemma busy_app : busy (w ++ t) = (busy w || busy t) := List.any_append

/-- The children of a packet at a rule with one premise or two. -/
lemma Match.packet {α : Marks} (h : Rep p (input α)) (e : pattern α = w) (c : Charged A w)
    (o : Rep Q (z::f)) (g : z.ty = A.dual) (i : face A) (b : rank A ≤ n+1)
    (u : Within (stay α) U) (v : Within f V) :
    Match (.send A (source V) Q w p) (.send n A z f α) U V :=
  .send h e c o g i b rfl u v

/-- A finished premise can be brought to its value. -/
lemma Match.finish (h : Match (.done r) a U V) :
    ∃ n l k, Quiet Beat n a (.val l k) ∧ Rep r (l ++ k) ∧ Within l U ∧ Within k V := by
  cases h with
  | done o s h i j =>
    obtain ⟨n,_,q⟩ := book_steps o s
    exact ⟨n,_,_,q,h,i,j⟩

lemma quiet_one {o : Link} {i : ℕ} (h : Quiet Beat i a b) :
    Quiet Beat i (.one o a) (.one o b) := h.map _ .one

lemma quiet_two {o : Branch} {i i' : ℕ} {a' b' : Panel} (h : Quiet Beat i a b)
    (g : Quiet Beat i' a' b') : Quiet Beat (i+i') (.two o a a') (.two o b b') :=
  (h.map (fun u => Panel.two o u a') .left).trans (g.map (Panel.two o b) .right)

lemma principal_rank (h : rank (conj X Y) ≤ n+1) : rank X ≤ n ∧ rank Y ≤ n := by
  rw [rank] at h; omega

lemma rank_succ (h : rank A ≤ n) : ∃ i, n = i+1 := by
  have := rank_pos A
  exact ⟨n-1,by omega⟩

/-- Close one frame. The premises have returned on the syntactic side. -/
theorem close_ex {s : Shuffle} (h : Match (.ex s w (.done r)) a U V) :
    ∃ i b, Answer Beat (.close .ex) i a b ∧ Match (.done (.ex (route s w) r)) b U V := by
  cases h with
  | @ex _ _ _ α β a _ _ e g o u h =>
    subst e g
    obtain ⟨i,l,k,q,t,v,v'⟩ := h.finish
    have c : ctx l = ctx (stay α) := by rw [v.types,source_look]
    have g := route_of_ex s c
    refine ⟨i,_,.move (quiet_one q) (.root (.returnRoute g)),.of_val ?_ (route_within g v u) v'⟩
    exact t.route _ (by rw [rest_pattern,← c,ctx_len]) s

/-- The two copies of the opposite bank are still to be added. -/
theorem match_mix {p q : Code} (t : Rep p (l ++ d)) (t' : Rep q (m ++ e)) (u : Within l S)
    (v : Within d V) (u' : Within m T) (v' : Within e V) :
    Match (.done (.fuse S.length T.length V.length p q))
      (.zip (tag even l ++ tag odd m) (tag even d) (tag odd e)) (S ++ T) V := by
  obtain ⟨P,K,s⟩ := Parallel.total l m (v.types.trans v'.types.symm)
  obtain ⟨a,b⟩ := u.parallel v u' v' s
  refine .done trivial s ?_ a b
  rw [← u.size,← u'.size,← v.size]
  exact t.fuse t' s

theorem close_mix {n m d : ℕ} {p q : Code} (h : Match (.mix n m d (.done p) (.done q)) a U V) :
    ∃ i b, Answer Beat (.close .mix) i a b ∧ Match (.done (.fuse n m d p q)) b U V := by
  cases h with
  | mix hn hm hd e h g =>
    subst hn hm hd e
    obtain ⟨i,l,k,o,t,u,v⟩ := h.finish
    obtain ⟨i',l',k',o',t',u',v'⟩ := g.finish
    exact ⟨_,_,.move (quiet_two o o') (.root .combine),match_mix t t' u v u' v'⟩

lemma simple_rename (h : SimpleRow (x::l)) {g : ℕ → ℕ} (i : Function.Injective g) :
    SimpleRow (x.rename g::tag g l) := by
  intro y m
  rw [← tag_cons] at m
  obtain ⟨u,o,rfl⟩ := List.mem_map.mp m
  rw [rename_draw,show (u.draw.rename g).support = u.draw.support.map (Prod.map g id) by
    simp only [support,Graph.rename,Multiset.map_map]; rfl]
  exact (h u o).map (i.prodMap Function.injective_id)

/-- After a tensor has been closed one head may be blank. The rest is
bookkeeping, and the value is that of the synchronous rejoin. -/
theorem match_tensor {p q : Code} (t : Rep p (x::l ++ d)) (t' : Rep q (y::m ++ e))
    (hx : x.ty = A) (hy : y.ty = B) (u : Within l S) (v : Within d V) (u' : Within m T)
    (v' : Within e V) : Match (.done (.rebuild S.length T.length V.length p q))
      (.one (.weave (ctx l) (ctx d) (ctx m) (ctx e))
        (.joint (x.rename even) (tag even l ++ tag even d)
          (y.rename odd) (tag odd m ++ tag odd e))) ((conj A B,true)::(S ++ T)) V := by
  obtain ⟨z,P,K,s⟩ := Rejoin.total x y l m (v.types.trans v'.types.symm)
  obtain ⟨b,b'⟩ := Within.rejoin u v u' v' s
  refine .done (p:=z::P) (k:=K) ⟨trivial,?_,?_⟩ ?_ ?_ ?_ b'
  · rw [← tag_app]
    exact simple_rename (Fresh.simple t.sound.nd) inj_even
  · rw [← tag_app]
    exact simple_rename (Fresh.simple t'.sound.nd) inj_odd
  · obtain ⟨a,b,c,g,w,ha,hb,hc,hg,rfl,F⟩ := s
    exact ⟨_,_,⟨_,rfl,w⟩,_,_,_,_,_,rfl,rfl,ha,hb,hc,hg,rfl,F⟩
  · rw [← u.size,← u'.size,← v.size]
    exact t.rebuild t' s
  · refine .cons ⟨?_,fun _ => rfl⟩ b
    rw [(s.safe t.sound t'.sound).1,hx,hy]

theorem close_tensor {n m d : ℕ} {p q : Code}
    (h : Match (.tensor n m d (.done p) (.done q)) a U V) :
    ∃ i b, Answer Beat (.close .tensor) i a b ∧ Match (.done (.rebuild n m d p q)) b U V := by
  cases h with
  | tensor hn hm hd e h g =>
    subst hn hm hd e
    obtain ⟨i,l,k,o,t,u,v⟩ := h.finish
    obtain ⟨i',l',k',o',t',u',v'⟩ := g.finish
    cases u with
    | cons a u => cases u' with
      | cons a' u' =>
        exact ⟨_,_,.move (quiet_two o o') (.root .rebuild),
          match_tensor t t' a.1 a'.1 u v u' v'⟩

theorem match_turn {r : Code} (t : Rep r (l ++ k)) (u : Within l V) (v : Within k U) :
    Match (.done (r.roll V.length U.length)) (.val k l) U V := by
  refine .of_val ?_ v u
  rw [← u.size,← v.size]
  exact t.swap

theorem close_turn {n m : ℕ} (h : Match (.turn n m (.done r)) a U V) :
    ∃ i b, Answer Beat (.close .turn) i a b ∧ Match (.done (r.roll n m)) b U V := by
  cases h with
  | turn hn hm h =>
    subst hn hm
    obtain ⟨i,l,k,o,t,u,v⟩ := h.finish
    exact ⟨_,_,.move (quiet_one o) (.root .swap),match_turn t u v⟩

/-- The three copies of the opposite bank after two smaller cuts. -/
theorem match_seal {j : Bool} {c : Rows} (t : Rep r ((m ++ e) ++ (p' ++ d ++ c)))
    (um : Within m T) (ue : Within e V) (up : Within p' S) (ud : Within d V)
    (uc : Within c V) :
    Match (.done (seam j (source S) (source T) (source V) r))
      (Elementary.collectCopies j p' m d e c) (joinOrder j S T) V := by
  cases j with
  | false =>
    obtain ⟨g,F⟩ := Fold.exists (ud.types.trans ue.types.symm)
    obtain ⟨k,G⟩ := Fold.exists ((ud.fold ue F).types.trans uc.types.symm)
    refine .done (p:=p' ++ m) (k:=k) ⟨trivial,trivial⟩ ⟨_,_,⟨rfl,F⟩,rfl,G⟩ ?_
      (up.app um) ((ud.fold ue F).fold uc G)
    have t' : Rep r ((m ++ e) ++ (p' ++ d) ++ c) := by simpa using t
    have a := t'.roll.triple F G
    have hp := congrArg List.length up.types
    have hm := congrArg List.length um.types
    have hd := congrArg List.length ud.types
    have he := congrArg List.length ue.types
    simp only [ctx_len] at hp hm hd he
    simpa only [seam,Bool.false_eq_true,ite_false,List.length_append,hp,hm,hd,he] using a
  | true =>
    obtain ⟨g,F⟩ := Fold.exists (ue.types.trans ud.types.symm)
    obtain ⟨k,G⟩ := Fold.exists ((ue.fold ud F).types.trans uc.types.symm)
    refine .done (p:=m ++ p') (k:=k) ⟨trivial,trivial⟩ ⟨_,_,⟨rfl,F⟩,rfl,G⟩ ?_
      (um.app up) ((ue.fold ud F).fold uc G)
    have t' : Rep r (m ++ e ++ (p' ++ d) ++ c) := by simpa using t
    have a := t'.triple F G
    have hp := congrArg List.length up.types
    have hm := congrArg List.length um.types
    have he := congrArg List.length ue.types
    simp only [ctx_len] at hp hm he
    simpa only [seam,ite_true,List.length_append,hp,hm,he] using a

theorem close_seal {j : Bool} {K H D : Seq} (h : Match (.seal j K H D (.done r)) a U V) :
    ∃ i b, Answer Beat (.close .pair) i a b ∧ Match (.done (seam j K H D r)) b U V := by
  cases h with
  | «seal» hK hH hD e h =>
    subst hK hH hD e
    obtain ⟨i,l,k,o,t,u,v⟩ := h.finish
    obtain ⟨m,e,rfl,um,ue⟩ := u.split
    obtain ⟨g,c,rfl,ug,uc⟩ := v.split
    obtain ⟨p,d,rfl,up,ud⟩ := ug.split
    exact ⟨_,_,.move (quiet_one o) (.root (.seal up.types um.types
      (by rw [ctx_app,up.types,ud.types]))),match_seal t um ue up ud uc⟩

end PWS.LKStar.Units.Structural.Stepwise
