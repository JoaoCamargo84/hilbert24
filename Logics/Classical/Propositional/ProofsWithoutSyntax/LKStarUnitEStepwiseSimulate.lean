import ProofsWithoutSyntax.LKStarUnitEStepwiseForward

/-! # Simulation of the strategy by the panels

The quantification is over every move of the strategy from every
related pair, including states from which the phase cannot end. -/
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
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Redex Fresh SimpleRow Reads joinOrder expose)

variable {A B X Y : Formula} {L M D : Seq} {p q r Q : Code} {n : ℕ} {x y z : Slot}
  {l m d e f k : Rows} {U V S T : Mask} {c c' : Ctl} {a b : Panel} {α β γ : Marks} {w t : Mask}
  {j : Label}

lemma charged_rows {α : Marks} {x : Slot} (h : Charged A (pattern ((x,true)::α))) : x.ty = A :=
  (charged_true.mp h).1

/-- A cut with an exposed weakening, or two live operands. -/
theorem forward_cut (h : Match (.cut A L M p q) a U V) (g : Go j (.cut A L M p q) c) :
    ∃ i b, Answer Beat j i a b ∧ Match c b U V := by
  cases h with
  | cut hp hq hx hy b hL hM u v =>
    subst hx hL hM
    obtain ⟨n,rfl⟩ := rank_succ b
    cases g with
    | exposeL e => exact ⟨0,_,.idle _,.cut (rep_at hp rfl u e) hq rfl hy b rfl rfl u v⟩
    | exposeR e => exact ⟨0,_,.idle _,.cut hp (rep_at hq hy v e) rfl hy b rfl rfl u v⟩
    | dropL e =>
      obtain ⟨hx,t⟩ := hp.unwk rfl (by rw [u.types]; exact e)
      rw [hx]
      refine ⟨0,_,.now (.root .eraseL),.of_val ?_ u ?_⟩
      · rw [← u.types,ctx_len,← v.types]; exact t.fill _
      · rw [v.types]; exact within_blanks _
    | dropR e =>
      obtain ⟨hx,t⟩ := hq.unwk hy (by rw [v.types]; exact e)
      rw [hx]
      refine ⟨0,_,.now (.root .eraseR),.of_val ?_ ?_ v⟩
      · rw [← u.types]; exact t.pad _
      · rw [u.types]; exact within_blanks _
    | left e i o =>
      have b' : rank _ ≤ n+1 := b
      refine ⟨0,_,.now (.root (.left (rep_head hp rfl u e) (rep_head hq hy v i) ((face_iff _).mp o))),?_⟩
      refine .packet (by simpa using hp) ?_ (by simp [port,Charged]) hq hy o b' (by simpa using u) v
      rw [pattern_port,u.types]
    | right e i o =>
      refine ⟨0,_,.now (.root (.right (rep_head hp rfl u e) (rep_head hq hy v i)
        ((face_iff _).mp (hy ▸ o)))),?_⟩
      rw [hy]
      refine .turn (List.length_map _) (List.length_map _) ?_
      refine .packet (by simpa using hq) ?_ (by simp [port,Charged]) hp (by simp) o
        (by rw [rank_dual]; exact b) (by simpa using v) u
      rw [pattern_port,hy,v.types]

lemma reading_sound (h : Reading p α w) : Sound (input α) := h.paint.sound h.fresh

lemma reading_mark (h : Reading p α w) : Rep p (input α) := h.paint.rep (reading_sound h)

lemma beat_root (h : Redex a b) (e : event a b = j) : Beat j a b := e ▸ .root h

/-- The bits of an opened contraction or disjunction are inherited. -/
lemma within_two {i : Bool} {l : Rows} (h : bit x = true → i = true) (g : bit y = true → i = true)
    (u : Within l U) : Within (x::y::l) ((x.ty,i)::(y.ty,i)::U) :=
  .cons ⟨rfl,h⟩ (.cons ⟨rfl,g⟩ u)

/-- A packet crosses the last rule of its receiver. -/
theorem forward_send (h : Match (.send A D Q w p) a U V) (g : Go j (.send A D Q w p) c) :
    ∃ i b, Answer Beat j i a b ∧ Match c b U V := by
  cases h with
  | send hp e hc hq hz o b hD u v =>
    subst hD
    have hD := v.types
    cases g with
    | receive i =>
      refine ⟨0,_,.idle _,.packet (hp.change ?_) e hc hq hz o b u v⟩
      rwa [← source_pattern,e]
    | one =>
      obtain ⟨i',rfl⟩ := reading_one (rep_marks hp e (Paint.one 0).clean)
      refine ⟨0,_,.now (.root .one),.of_val ?_ u (by rw [hD]; exact within_blanks _)⟩
      rw [← hD]
      exact ((Paint.one i').rep (Sound.one i')).fill _
    | ax i =>
      obtain ⟨i',rfl⟩ := reading_ax (rep_marks hp e (Paint.ax i 0).clean)
      refine ⟨0,_,.now (.root .ax),.of_val ?_ u (by rw [hD]; exact within_blanks _)⟩
      rw [← hD]
      exact ((Paint.ax i i').rep (Sound.ax i i')).fill _
    | plugL i =>
      subst i
      obtain ⟨i',rfl⟩ := reading_ax (rep_marks hp e (Paint.ax _ 0).clean)
      refine ⟨0,_,.now (.root (.plugL rfl)),.of_val hq ?_ v⟩
      cases u with | cons u t => cases t; exact .cons ⟨hz.trans u.1,fun _ => u.2 rfl⟩ .nil
    | plugR i =>
      subst i
      obtain ⟨i',rfl⟩ := reading_ax (rep_marks hp e (Paint.ax _ 0).clean)
      refine ⟨0,_,.now (.root (.plugR rfl)),.of_val hq ?_ v⟩
      cases u with | cons u t => cases t; exact .cons ⟨hz.trans u.1,fun _ => u.2 rfl⟩ .nil
    | @ex _ _ _ s w p i =>
      rename_i z f α
      have t := (rep_marks hp e i).exchange
      rw [← t.pat] at e hc ⊢
      rw [← e]
      exact ⟨0,_,.now (beat_root (.route (s.rev.perm α).symm) rfl),
        .ex (Shuffle.act_rev _ _) rfl t.fresh u (.packet (reading_mark t) rfl
          ((charged_ex s).mp hc) hq hz o b (within_look _) v)⟩
    | wk i =>
      obtain ⟨β,rfl,t⟩ := (rep_marks hp e i).wk
      obtain ⟨_,_,rfl,u,_⟩ := u.head_inv
      obtain ⟨_,_,rfl⟩ := t
      exact ⟨0,_,.now (.root .pad),.wk rfl (.packet (hp.sound.ungap |> fun h => by
        rename_i t _; exact t.rep h) rfl (charged_false.mp hc) hq hz o b u v)⟩
    | par i =>
      obtain ⟨x,y,β,rfl,t⟩ := (rep_marks hp e i).par
      obtain ⟨r,T,rfl,u,u'⟩ := u.head_inv
      have t' := t.pat
      simp only [pattern_cons,List.cons.injEq,Prod.mk.injEq,and_true] at t'
      obtain ⟨rfl,rfl,rfl⟩ := t'
      change bit (par x y) = true → _ at u'
      rw [bit_par,Bool.or_eq_true] at u'
      exact ⟨0,_,.now (.root .par),.par (A:=x.ty) (B:=y.ty) (i:=r) (j:=r) (T:=T)
        (by rw [Bool.or_self]; exact congrArg (fun A => (A,r)::T) (par_ty x y))
        (.packet (reading_mark t) rfl
          (charged_false.mpr (charged_false.mpr (charged_false.mp hc))) hq hz o b
          (within_two (fun h => u' (.inl h)) (fun h => u' (.inr h)) u) v)⟩
    | ctr i =>
      obtain ⟨x,y,s,β,rfl,g,t⟩ := (rep_marks hp e i).ctr
      obtain ⟨r,T,rfl,u,u'⟩ := u.head_inv
      have t' := t.pat
      simp only [pattern_cons,List.cons.injEq,Prod.mk.injEq,and_true] at t'
      obtain ⟨rfl,hy,rfl⟩ := t'
      change bit s = true → _ at u'
      rw [bit_add g,Bool.or_eq_true] at u'
      have k := within_two (fun h => u' (.inl h)) (fun h => u' (.inr h)) u
      rw [hy] at k
      exact ⟨0,_,.now (.root (.add g)),.ctr (A:=x.ty) (i:=r) (j:=r) (T:=T)
        (by rw [Bool.or_self]; exact congrArg (fun A => (A,r)::T) g.types.2)
        (.packet (reading_mark t) t.pat (charged_false.mpr hc) hq hz o b k v)⟩
    | split i =>
      obtain ⟨x,y,s,β,rfl,g,t⟩ := (rep_marks hp e i).ctr
      exact ⟨0,_,.now (.root (.split g)),
        .packet (reading_mark t) t.pat (charged_true.mpr ⟨rfl,hc⟩) hq hz o b u v⟩
    | mix i =>
      obtain ⟨β,γ,rfl,t,t'⟩ := (rep_marks hp e i).mix
      rw [stay_app] at u
      obtain ⟨S,T,rfl,u,u'⟩ := u.app_inv
      obtain ⟨hc,hc'⟩ := charged_app.mp hc
      rw [← t.pat,← t'.pat,rest_size u,rest_size u',← pattern_app]
      refine ⟨0,_,.now (beat_root (.mix (sound_paired (reading_sound t))
        (sound_paired (reading_sound t'))) rfl),.mix rfl rfl (List.length_map _) rfl ?_ ?_⟩
      · exact .packet (reading_mark t) rfl (t.pat ▸ hc) hq hz o b u v
      · exact .packet (reading_mark t') rfl (t'.pat ▸ hc') hq hz o b u' v
    | tensor i =>
      obtain ⟨a,a',β,γ,rfl,ha,ha',t,t'⟩ := (rep_marks hp e i).tensor
      subst ha ha'
      rw [stay_false,stay_app] at u
      obtain ⟨r,_,rfl,k,k'⟩ := u.head_inv
      obtain rfl := k' rfl
      obtain ⟨S,T,rfl,u,u'⟩ := k.app_inv
      have hc := charged_app.mp (charged_false.mp hc)
      have e := (List.cons.inj t.pat).2
      have e' := (List.cons.inj t'.pat).2
      change pattern β = _ at e
      change pattern γ = _ at e'
      rw [← e] at t hc
      rw [← e'] at t' hc
      rw [← e,← e',rest_size u,rest_size u',← pattern_app]
      refine ⟨0,_,.now (beat_root (.tensor (sound_paired (reading_sound t))
        (sound_paired (reading_sound t'))) rfl),
        .tensor (A:=(hit a).ty) (B:=(hit a').ty) rfl rfl (List.length_map _) rfl ?_ ?_⟩
      · exact .packet (reading_mark t) rfl (charged_false.mpr hc.1) hq hz o b
          (.cons ⟨rfl,fun _ => rfl⟩ u) v
      · exact .packet (reading_mark t') rfl (charged_false.mpr hc.2) hq hz o b
          (.cons ⟨rfl,fun _ => rfl⟩ u') v
    | meet h i =>
      subst h
      obtain ⟨a,a',β,γ,rfl,ha,ha',t,t'⟩ := (rep_marks hp e i).tensor
      subst ha ha'
      rw [stay_true,stay_app] at u
      obtain ⟨S,T,rfl,u,u'⟩ := u.app_inv
      have hc := charged_app.mp (charged_true.mp hc).2
      have e := (List.cons.inj t.pat).2
      have e' := (List.cons.inj t'.pat).2
      change pattern β = _ at e
      change pattern γ = _ at e'
      rw [← e] at t hc
      rw [← e'] at t' hc
      rw [← e,← e',rest_types u,rest_types u']
      refine ⟨0,_,.now (beat_root (.fire rfl (sound_paired (reading_sound t))
        (sound_paired (reading_sound t'))) rfl),
        .fire (X:=(hit a).ty) (Y:=(hit a').ty) rfl rfl rfl rfl rfl hq hz b v ?_ ?_⟩
      · exact .packet (reading_mark t) rfl (charged_false.mpr hc.1) hq hz o b
          (.cons ⟨rfl,fun _ => rfl⟩ u) v
      · exact .packet (reading_mark t') rfl (charged_false.mpr hc.2) hq hz o b
          (.cons ⟨rfl,fun _ => rfl⟩ u') v

/-- Read a represented disjunction at the head of the opposite operand. -/
lemma open_par {s : Code} (h : Rep Q (z::f)) (e : z.ty = (conj X Y).dual) (v : Within f V)
    (c : Convert (disj X.dual Y.dual::source V) Q (.par s))
    (g : Clean (.par s) (disj X.dual Y.dual::source V)) :
    ∃ x y, z = par x y ∧ x.ty = X.dual ∧ y.ty = Y.dual ∧ Rep s (x::y::f) := by
  have r : Paint (.par s) (z::f) :=
    (h.change (by rw [ctx_cons,e,v.types]; exact c)).clean (by rw [ctx_cons,e,v.types]; exact g)
  obtain ⟨x,y,rfl,a⟩ := r.openPar
  rw [par_ty,dual] at e
  obtain ⟨d,e⟩ := disj.inj e
  exact ⟨x,y,rfl,d,e,a.rep h.sound.openPar⟩

/-- The two orders for a principal pair whose three operands are given. -/
theorem match_pair {s : Code} {x' y' : Slot} (w : Rep s (x'::y'::f)) (t : Rep p (x::l ++ d))
    (t' : Rep q (y::m ++ e)) (hx : x.ty = X) (hy : y.ty = Y) (hx' : x'.ty = X.dual)
    (hy' : y'.ty = Y.dual) (r : rank X ≤ n) (r' : rank Y ≤ n) (u : Within l S) (k : Within d V)
    (u' : Within m T) (k' : Within e V) (v : Within f V) :
    Match (.wait false Y (source S) (source T) (source V) q
      (.cut X (source S ++ source V) (Y.dual::source V) p s))
      (expose false n x l d y m e x' y' f) (S ++ T) V ∧
    Match (.wait true X (source T) (source S) (source V) p
      (.cut Y (source T ++ source V) (X.dual::source V) q (.ex .swap s)))
      (expose true n y m e x l d y' x' f) (S ++ T) V := by
  unfold expose
  rw [u.types,k.types,u'.types,k'.types]
  exact ⟨.wait (j:=true) rfl rfl rfl rfl t' hy r' (u'.app k')
      (.cut t w hx hx' r source_app.symm rfl (u.app k) (.cons ⟨hy',fun _ => rfl⟩ v)),
    .wait (j:=true) rfl rfl rfl rfl t hx r (u.app k)
      (.cut t' w.flip hy hy' r' source_app.symm rfl (u'.app k') (.cons ⟨hx',fun _ => rfl⟩ v))⟩

/-- A principal cut with two finished premises becomes one cut and one
suspended cut. The two orders are the two answers of the panel. -/
theorem forward_main {s : Code}
    (h : Match (.fire (conj X Y) L M D (.par s) (.done p) (.done q)) a U V)
    (e : Clean (.par s) (disj X.dual Y.dual::D)) :
    (∃ i b, Answer Beat (.main false) i a b ∧
      Match (.wait false Y L M D q (.cut X (L ++ D) (Y.dual::D) p s)) b U V) ∧
    ∃ i b, Answer Beat (.main true) i a b ∧
      Match (.wait true X M L D p (.cut Y (M ++ D) (X.dual::D) q (.ex .swap s))) b U V := by
  cases h with
  | @fire _ _ _ _ _ _ _ _ _ _ _ n z f S T _ _ hA hL hM hD hU hQ hz hr v h g =>
    subst hL hM hD hU
    obtain ⟨rfl,rfl⟩ := conj.inj hA
    obtain ⟨i,l,d,o,t,u,k⟩ := h.finish
    obtain ⟨i',l',d',o',t',u',k'⟩ := g.finish
    cases u with
    | cons a u => cases u' with
      | cons a' u' =>
        obtain ⟨x',y',rfl,hx,hy,w⟩ := open_par hQ hz v (.refl e.free) e
        obtain ⟨r,r'⟩ := principal_rank hr
        obtain ⟨F,G⟩ := match_pair w t t' a.1 a'.1 hx hy r r' u k u' k' v
        exact ⟨⟨_,_,.move (quiet_two o o') (.root .firstL),F⟩,
          _,_,.move (quiet_two o o') (.root .firstR),G⟩

/-- The second cut acts on the stored operand and the head that the first
cut returned. -/
theorem match_second (hq : Rep q (y::m)) (t : Rep p (l ++ z::e)) (hy : y.ty = B)
    (hz : z.ty = B.dual) (hr : rank B ≤ n) (u : Within m (T ++ V)) (v : Within l (S ++ V))
    (k : Within e V) :
    Match (.cut B (source T ++ source V) (source S ++ source V ++ source V) q
      (p.pivot (source S ++ source V).length)) (.cut n y m z (l ++ e)) (T ++ V) (S ++ V ++ V) := by
  have i : (source S ++ source V).length = l.length := by
    rw [← source_app,← v.types,ctx_len]
  have w := t.pivot
  rw [← i] at w
  exact .cut hq w hy hz hr source_app.symm (by simp only [source_app]) u (v.app k)

theorem match_resume {r : Bool} (hq : Rep q (y::m)) (t : Rep p (l ++ z::e)) (hy : y.ty = B)
    (hz : z.ty = B.dual) (hr : rank B ≤ n) (u : Within m (T ++ V)) (v : Within l (S ++ V))
    (k : Within e V) :
    Match (.seal r (source S) (source T) (source V)
      (.cut B (source T ++ source V) (source S ++ source V ++ source V) q
        (p.pivot (source S ++ source V).length)))
      (.one (.seal r (source S) (source V) (source T) (source V)) (.cut n y m z (l ++ e)))
      (joinOrder r S T) V :=
  .seal rfl rfl rfl rfl (match_second hq t hy hz hr u v k)

theorem forward_resume {r : Bool} {B : Formula} {K H D : Seq} {q p : Code}
    (h : Match (.wait r B K H D q (.done p)) a U V) :
    ∃ i b, Answer Beat .resume i a b ∧ Match (.seal r K H D
      (.cut B (H ++ D) (K ++ D ++ D) q (p.pivot (K ++ D).length))) b U V := by
  cases h with
  | wait hK hH hD hU hq hy hr u h =>
    subst hK hH hD hU
    obtain ⟨i,l,_,o,t,v,k⟩ := h.finish
    cases k with
    | cons a k => exact ⟨_,_,.move (quiet_one o) (.root .second),match_resume hq t hy a.1 hr u v k⟩

/-- Every move of the strategy has an answer with the same name. The
relation holds again and the two banks keep their bits. -/
theorem forward (g : Go j c c') (h : Match c a U V) :
    ∃ i b, Answer Beat j i a b ∧ Match c' b U V := by
  induction g generalizing a U V with
  | exposeL e => exact forward_cut h (.exposeL e)
  | exposeR e => exact forward_cut h (.exposeR e)
  | receive e => exact forward_send h (.receive e)
  | reveal e =>
    cases h with
    | fire hA hL hM hD hU hQ hz hr v h g =>
      refine ⟨0,_,.idle _,.fire hA hL hM hD hU (hQ.change ?_) hz hr v h g⟩
      rw [ctx_cons,hz,v.types,← hD]
      exact e
  | dropL e => exact forward_cut h (.dropL e)
  | dropR e => exact forward_cut h (.dropR e)
  | left e f o => exact forward_cut h (.left e f o)
  | right e f o => exact forward_cut h (.right e f o)
  | one => exact forward_send h .one
  | ax i => exact forward_send h (.ax i)
  | plugL e => exact forward_send h (.plugL e)
  | plugR e => exact forward_send h (.plugR e)
  | ex e => exact forward_send h (.ex e)
  | wk e => exact forward_send h (.wk e)
  | par e => exact forward_send h (.par e)
  | ctr e => exact forward_send h (.ctr e)
  | split e => exact forward_send h (.split e)
  | mix e => exact forward_send h (.mix e)
  | tensor e => exact forward_send h (.tensor e)
  | meet e f => exact forward_send h (.meet e f)
  | first e => exact (forward_main h e).1
  | second e => exact (forward_main h e).2
  | resume => exact forward_resume h
  | closeEx => exact close_ex h
  | closeWk =>
    cases h with
    | wk e h =>
      subst e
      obtain ⟨i,l,k,q,t,u,v⟩ := h.finish
      exact ⟨_,_,.move (quiet_one q) (.root .returnPad),.of_val (t.wk _) (.cons ⟨rfl,by simp⟩ u) v⟩
  | closePar =>
    cases h with
    | par e h =>
      subst e
      obtain ⟨i,l,k,q,t,u,v⟩ := h.finish
      cases u with | cons a u => cases u with | cons b u =>
      exact ⟨_,_,.move (quiet_one q) (.root .returnPar),.of_val t.par
        (Within.par (.cons a (.cons b u))) v⟩
  | closeCtr =>
    cases h with
    | ctr e h =>
      subst e
      obtain ⟨i,l,k,q,t,u,v⟩ := h.finish
      cases u with | cons a u => cases u with | cons b u =>
      obtain ⟨z,g⟩ := AddCell.exists (a.1.trans b.1.symm)
      exact ⟨_,_,.move (quiet_one q) (.root (.returnAdd g)),.of_val (t.ctr g)
        (Within.add (.cons a (.cons b u)) g) v⟩
  | closeMix => exact close_mix h
  | closeTensor => exact close_tensor h
  | closeTurn => exact close_turn h
  | closeSeal => exact close_seal h
  | underEx _ i =>
    cases h with
    | ex e d f u h => obtain ⟨n,b,t,h⟩ := i h; exact ⟨n,_,t.map _ .one,.ex e d f u h⟩
  | underWk _ i =>
    cases h with
    | wk e h => obtain ⟨n,b,t,h⟩ := i h; exact ⟨n,_,t.map _ .one,.wk e h⟩
  | underPar _ i =>
    cases h with
    | par e h => obtain ⟨n,b,t,h⟩ := i h; exact ⟨n,_,t.map _ .one,.par e h⟩
  | underCtr _ i =>
    cases h with
    | ctr e h => obtain ⟨n,b,t,h⟩ := i h; exact ⟨n,_,t.map _ .one,.ctr e h⟩
  | mixL _ i =>
    cases h with
    | mix e f g o h k =>
      obtain ⟨n,b,t,h⟩ := i h
      exact ⟨n,_,t.map (fun u => Panel.two _ u _) .left,.mix e f g o h k⟩
  | mixR _ i =>
    cases h with
    | mix e f g o h k =>
      obtain ⟨n,b,t,k⟩ := i k
      exact ⟨n,_,t.map (Panel.two _ _) .right,.mix e f g o h k⟩
  | tensorL _ i =>
    cases h with
    | tensor e f g o h k =>
      obtain ⟨n,b,t,h⟩ := i h
      exact ⟨n,_,t.map (fun u => Panel.two _ u _) .left,.tensor e f g o h k⟩
  | tensorR _ i =>
    cases h with
    | tensor e f g o h k =>
      obtain ⟨n,b,t,k⟩ := i k
      exact ⟨n,_,t.map (Panel.two _ _) .right,.tensor e f g o h k⟩
  | fireL _ i =>
    cases h with
    | fire hA hL hM hD hU hQ hz hr v h k =>
      obtain ⟨n,b,t,h⟩ := i h
      exact ⟨n,_,t.map (fun u => Panel.two _ u _) .left,.fire hA hL hM hD hU hQ hz hr v h k⟩
  | fireR _ i =>
    cases h with
    | fire hA hL hM hD hU hQ hz hr v h k =>
      obtain ⟨n,b,t,k⟩ := i k
      exact ⟨n,_,t.map (Panel.two _ _) .right,.fire hA hL hM hD hU hQ hz hr v h k⟩
  | underTurn _ i =>
    cases h with
    | turn e f h => obtain ⟨n,b,t,h⟩ := i h; exact ⟨n,_,t.map _ .one,.turn e f h⟩
  | underWait _ i =>
    cases h with
    | wait hK hH hD hU hq hy hr u h =>
      obtain ⟨n,b,t,h⟩ := i h
      exact ⟨n,_,t.map _ .one,.wait hK hH hD hU hq hy hr u h⟩
  | underSeal _ i =>
    cases h with
    | «seal» e f g o h =>
      obtain ⟨n,b,t,h⟩ := i h
      exact ⟨n,_,t.map _ .one,.seal e f g o h⟩

/-- The number of bookkeeping moves in an answer is bounded by a
measure of the present panel. -/
theorem forward_bounded (g : Go j c c') (h : Match c a U V) :
    ∃ i b, i ≤ debt a ∧ Answer Beat j i a b ∧ Match c' b U V := by
  obtain ⟨i,b,t,k⟩ := forward g h
  refine ⟨i,b,?_,t,k⟩
  cases t with
  | idle => exact Nat.zero_le _
  | move q => exact (Nat.le_add_right _ _).trans q.bound

end PWS.LKStar.Units.Structural.Stepwise
