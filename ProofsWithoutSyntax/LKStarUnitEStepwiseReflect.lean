import ProofsWithoutSyntax.LKStarUnitEStepwiseSimulate
import ProofsWithoutSyntax.LKStarUnitEStepwiseOpen

/-! # Every admitted move of a panel has an answer

The panel may choose any redex. The syntax first writes the receiver
so that its last rule is the chosen one. This is one equation, or two
at a cut with two operands. It then makes one move of the same name.
Bookkeeping needs no answer.

The only condition is that every send row of the target keeps a hit.
It can only fail when a mix is split off with no hit on one side. -/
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

/-- A move of the syntax after at most two equations. -/
def Reply (j : Label) (c : Ctl) (b : Panel) (U V : Mask) : Prop :=
  ∃ i c', i ≤ 2 ∧ Answer Go j i c c' ∧ Match c' b U V

lemma Reply.map (h : Reply j c b U V) {U' V' : Mask} (F : Ctl → Ctl) {b' : Panel}
    (e : ∀ {k a b}, Go k a b → Go k (F a) (F b))
    (g : ∀ {c'}, Match c' b U V → Match (F c') b' U' V') : Reply j (F c) b' U' V' := by
  obtain ⟨i,c',s,t,h⟩ := h
  exact ⟨i,_,s,t.map F e,g h⟩

lemma reply_now {k : Label} (g : Go k c c') (e : k = j) (h : Match c' b U V) :
    Reply j c b U V := ⟨0,c',Nat.zero_le _,.now (e ▸ g),h⟩

/-- Rewrite one operand, then move. -/
lemma reply_after {k : Label} {c'' : Ctl} (s : Go .silent c c') (g : Go k c' c'') (e : k = j)
    (h : Match c'' b U V) : Reply j c b U V :=
  ⟨1,c'',by omega,.move (.cons s (.nil _)) (e ▸ g),h⟩

lemma as_painted (h : Rep p (x::l)) (e : x.ty = A) (u : Within l U) (t : Paint r (x::l)) :
    Convert (A::source U) p r := by
  have g := h.equate (t.rep h.sound)
  rwa [ctx_cons,e,u.types] at g

/-- Every redex at one cut. -/
theorem reflect_cut (h : Match (.cut A L M p q) a U V) (g : Redex a b) :
    Reply (event a b) (.cut A L M p q) b U V := by
  cases h with
  | cut hp hq hx hy hr hL hM u v =>
    subst hx hL hM
    cases g with
    | eraseL =>
      obtain ⟨r,t⟩ := factor_code hp.sound.ungap.factor
      have c : Clean r (source U) := by rw [← u.types]; exact t.clean
      refine reply_after (.exposeL (as_painted hp rfl u (.wk _ t))) (.dropL c) rfl
        (.of_val ?_ u ?_)
      · rw [← u.types,ctx_len,← v.types]
        exact (t.rep hp.sound.ungap).fill _
      · rw [v.types]; exact within_blanks _
    | eraseR =>
      obtain ⟨r,t⟩ := factor_code hq.sound.ungap.factor
      have c : Clean r (source V) := by rw [← v.types]; exact t.clean
      change _ = _ at hy
      subst hy
      refine reply_after (.exposeR (as_painted hq rfl v (.wk _ t))) (.dropR c) rfl
        (.of_val ?_ ?_ v)
      · rw [← u.types]; exact (t.rep hq.sound.ungap).pad _
      · rw [u.types]; exact within_blanks _
    | left nx ny o =>
      obtain ⟨p',t⟩ := factor_code hp.sound.factor
      obtain ⟨q',t'⟩ := factor_code hq.sound.factor
      have a := t.lit nx
      have b := t'.lit ny
      rw [ctx_cons,u.types] at a
      rw [ctx_cons,hy,v.types] at b
      refine ⟨2,_,le_rfl,.move (.cons (.exposeL (as_painted hp rfl u t))
        (.cons (.exposeR (as_painted hq hy v t')) (.nil _))) (.left a b ((face_iff _).mpr o)),?_⟩
      refine .packet (by simpa using t.rep hp.sound) ?_ (by simp [port,Charged])
        (t'.rep hq.sound) hy ((face_iff _).mpr o) hr (by simpa using u) v
      rw [pattern_port,u.types]
    | right nx ny o =>
      obtain ⟨p',t⟩ := factor_code hp.sound.factor
      obtain ⟨q',t'⟩ := factor_code hq.sound.factor
      have a := t.lit nx
      have b := t'.lit ny
      rw [ctx_cons,u.types] at a
      rw [ctx_cons,hy,v.types] at b
      have o' : face (dual _) := (face_iff _).mpr (hy ▸ o)
      refine ⟨2,_,le_rfl,.move (.cons (.exposeL (as_painted hp rfl u t))
        (.cons (.exposeR (as_painted hq hy v t')) (.nil _))) (.right a b o'),?_⟩
      rw [hy]
      refine .turn (List.length_map _) (List.length_map _) ?_
      refine .packet (by simpa using t'.rep hq.sound) ?_ (by simp [port,Charged])
        (t.rep hp.sound) (by simp) o' (by rw [rank_dual]; exact hr) (by simpa using v) u
      rw [pattern_port,hy,v.types]

/-- Write the receiver of a packet with a chosen last rule. -/
lemma receive_as (h : Rep p (input α)) (t : Paint r (input α)) :
    Go .silent (.send A D Q (pattern α) p) (.send A D Q (pattern α) r) :=
  .receive (by rw [source_pattern]; exact h.equate (t.rep h.sound))

lemma clean_at (t : Paint r (input α)) : Clean r (source (pattern α)) := by
  rw [source_pattern]; exact t.clean

/-- Every redex at a packet, provided that both parts of a mix keep a hit. -/
theorem reflect_send (h : Match (.send A D Q w p) (.send n A z f α) U V)
    (g : Redex (.send n A z f α) b) (ok : Lively b) :
    Reply (event (.send n A z f α) b) (.send A D Q w p) b U V := by
  cases h with
  | send hp e hc hq hz o hr hD u v =>
    subst hD e
    have hD := v.types
    cases g with
    | one =>
      refine reply_after (receive_as hp (.one _)) .one rfl
        (.of_val ?_ u (by rw [hD]; exact within_blanks _))
      rw [← hD]
      exact ((Paint.one _).rep (Sound.one _)).fill _
    | ax =>
      refine reply_after (receive_as hp (.ax _ _)) (.ax _) rfl
        (.of_val ?_ u (by rw [hD]; exact within_blanks _))
      rw [← hD]
      exact ((Paint.ax _ _).rep (Sound.ax _ _)).fill _
    | plugL i =>
      subst i
      refine reply_after (receive_as hp (.ax _ _)) (.plugL rfl) rfl (.of_val hq ?_ v)
      cases u with | cons u t => cases t; exact .cons ⟨hz.trans u.1,fun _ => u.2 rfl⟩ .nil
    | plugR i =>
      subst i
      refine reply_after (receive_as hp (.ax _ _)) (.plugR rfl) rfl (.of_val hq ?_ v)
      cases u with | cons u t => cases t; exact .cons ⟨hz.trans u.1,fun _ => u.2 rfl⟩ .nil
    | @route _ _ _ _ _ β i =>
      obtain ⟨s,i⟩ := Shuffle.exists_of_perm i
      subst i
      have k : Sound (input β) := hp.sound.perm (((s.perm β).map Prod.fst).symm)
      obtain ⟨r,t⟩ := factor_code k.factor
      have t' : Paint (.ex s r) (input (s.act β)) := by rw [input_ex]; exact .ex s t
      have c := t'.clean
      rw [← source_pattern,pattern_ex] at c
      have g := receive_as (A:=A) (D:=source V) (Q:=Q) hp t'
      have hc' := hc
      rw [pattern_ex] at g hc' ⊢
      refine reply_after g (.ex c) (by simp only [event,pattern_ex]) (.ex rfl rfl k.nd u ?_)
      exact .packet (t.rep k) rfl ((charged_ex s).mp hc') hq hz o hr (within_look _) v
    | @pad _ _ _ _ B β =>
      have k := hp.sound.ungap
      obtain ⟨r,t⟩ := factor_code k.factor
      have t' : Paint (.wk B r) (input ((gap B,false)::β)) := .wk B t
      obtain ⟨i,T,rfl,u,_⟩ := u.head_inv
      exact reply_after (receive_as hp t') (.wk (clean_at t')) rfl
        (.wk rfl (.packet (t.rep k) rfl (charged_false.mp hc) hq hz o hr u v))
    | @par _ x y _ _ _ β =>
      have k := hp.sound.openPar
      obtain ⟨r,t⟩ := factor_code k.factor
      have t' : Paint (.par r) (input ((par x y,false)::β)) := .par t
      have e : pattern ((par x y,false)::β) = (disj x.ty y.ty,false)::pattern β := by
        rw [pattern_cons,par_ty]
      obtain ⟨i,T,rfl,u,u'⟩ := u.head_inv
      change bit (par x y) = true → _ at u'
      rw [bit_par,Bool.or_eq_true] at u'
      have g := receive_as (A:=A) (D:=source V) (Q:=Q) hp t'
      have c := clean_at t'
      rw [e] at g c hc ⊢
      exact reply_after g (.par c) rfl (.par (A:=x.ty) (B:=y.ty) (i:=i) (j:=i) (T:=T)
        (by rw [Bool.or_self]; exact congrArg (fun A => (A,i)::T) (par_ty x y))
        (.packet (α:=(x,false)::(y,false)::β) (t.rep k) rfl
          (charged_false.mpr (charged_false.mpr (charged_false.mp hc))) hq hz o hr
          (within_two (fun h => u' (.inl h)) (fun h => u' (.inr h)) u) v))
    | @add _ x y _ s _ _ β i =>
      have k := sound_split hp.sound i
      obtain ⟨r,t⟩ := factor_code k.factor
      have t' : Paint (.ctr r) (input ((s,false)::β)) := .ctr i t
      have e : pattern ((s,false)::β) = (x.ty,false)::pattern β := by
        rw [pattern_cons,i.types.2]
      have e' : pattern ((x,false)::(y,false)::β) = (x.ty,false)::(x.ty,false)::pattern β := by
        rw [pattern_cons,pattern_cons,i.types.1]
      obtain ⟨j,T,rfl,u,u'⟩ := u.head_inv
      change bit s = true → _ at u'
      rw [bit_add i,Bool.or_eq_true] at u'
      have g := receive_as (A:=A) (D:=source V) (Q:=Q) hp t'
      have c := clean_at t'
      have w := within_two (fun h => u' (.inl h)) (fun h => u' (.inr h)) u
      rw [← i.types.1] at w
      rw [e] at g c hc ⊢
      exact reply_after g (.ctr c) rfl (.ctr (A:=x.ty) (i:=j) (j:=j) (T:=T)
        (by rw [Bool.or_self]; exact congrArg (fun A => (A,j)::T) i.types.2)
        (.packet (α:=(x,false)::(y,false)::β) (t.rep k) e'
          (charged_false.mpr hc) hq hz o hr w v))
    | @split _ x y _ s _ _ β i =>
      have k := sound_split hp.sound i
      obtain ⟨r,t⟩ := factor_code k.factor
      have t' : Paint (.ctr r) (input ((s,true)::β)) := .ctr i t
      obtain rfl : s.ty = A := (charged_true.mp hc).1
      have e' : pattern ((x,true)::(y,true)::β) = (s.ty,true)::(s.ty,true)::pattern β := by
        rw [pattern_cons,pattern_cons,i.types.1,i.types.2,i.types.1]
      exact reply_after (receive_as hp t') (.split (clean_at t')) rfl
        (.packet (α:=(x,true)::(y,true)::β) (t.rep k) e' (charged_true.mpr ⟨rfl,hc⟩)
          hq hz o hr u v)
    | @mix _ _ _ _ γ β hβ hγ =>
      have k := hp.sound
      rw [input_app] at k
      have k₁ := sound_left k hγ ok.1
      have k₂ := sound_right k hβ ok.2
      obtain ⟨r₁,t₁⟩ := factor_code k₁.factor
      obtain ⟨r₂,t₂⟩ := factor_code k₂.factor
      have t' : Paint (.mix (pattern β).length r₁ r₂) (input (β ++ γ)) := by
        rw [input_app,show (pattern β).length = (input β).length by simp]
        exact .mix t₁ t₂
      have g := receive_as (A:=A) (D:=source V) (Q:=Q) hp t'
      have c := clean_at t'
      rw [stay_app] at u
      obtain ⟨S,T,rfl,u,u'⟩ := u.app_inv
      have hc' := hc
      rw [pattern_app] at hc'
      have hc' := charged_app.mp hc'
      rw [pattern_app] at g c ⊢
      refine reply_after g (.mix c) (by simp only [event,pattern_app]) ?_
      rw [rest_size u,rest_size u']
      exact .mix rfl rfl (List.length_map _) rfl
        (.packet (t₁.rep k₁) rfl hc'.1 hq hz o hr u v)
        (.packet (t₂.rep k₂) rfl hc'.2 hq hz o hr u' v)
    | @tensor _ _ _ _ γ β j h hβ hγ =>
      have k := hp.sound
      rw [input_cons,input_app] at k
      obtain ⟨k₁,k₂⟩ := sound_tensor k hβ hγ
      obtain ⟨r₁,t₁⟩ := factor_code k₁.factor
      obtain ⟨r₂,t₂⟩ := factor_code k₂.factor
      have t' : Paint (.tensor (pattern β).length r₁ r₂)
          (input ((hit (Perm.andVal j h),false)::(β ++ γ))) := by
        rw [input_cons,input_app,show (pattern β).length = (input β).length by simp]
        exact .tensor t₁ t₂
      have g := receive_as (A:=A) (D:=source V) (Q:=Q) hp t'
      have c := clean_at t'
      have e : pattern ((hit (Perm.andVal j h),false)::(β ++ γ)) =
          (conj (hit j).ty (hit h).ty,false)::(pattern β ++ pattern γ) := by
        rw [pattern_cons,pattern_app]; rfl
      rw [stay_false,stay_app] at u
      obtain ⟨i,_,rfl,k,k'⟩ := u.head_inv
      obtain rfl := k' rfl
      obtain ⟨S,T,rfl,u,u'⟩ := k.app_inv
      rw [e] at g c hc ⊢
      have hc' := charged_app.mp (charged_false.mp hc)
      refine reply_after g (.tensor c) (by simp only [event,e]; rfl) ?_
      rw [rest_size u,rest_size u']
      exact .tensor (A:=(hit j).ty) (B:=(hit h).ty) rfl rfl (List.length_map _) rfl
        (.packet (α:=(hit j,false)::β) (t₁.rep k₁) rfl (charged_false.mpr hc'.1) hq hz o hr
          (.cons ⟨rfl,fun _ => rfl⟩ u) v)
        (.packet (α:=(hit h,false)::γ) (t₂.rep k₂) rfl (charged_false.mpr hc'.2) hq hz o hr
          (.cons ⟨rfl,fun _ => rfl⟩ u') v)
    | @fire _ _ _ _ γ β j h i hβ hγ =>
      have k := hp.sound
      rw [input_cons,input_app] at k
      obtain ⟨k₁,k₂⟩ := sound_tensor k hβ hγ
      obtain ⟨r₁,t₁⟩ := factor_code k₁.factor
      obtain ⟨r₂,t₂⟩ := factor_code k₂.factor
      have t' : Paint (.tensor (pattern β).length r₁ r₂)
          (input ((hit (Perm.andVal j h),true)::(β ++ γ))) := by
        rw [input_cons,input_app,show (pattern β).length = (input β).length by simp]
        exact .tensor t₁ t₂
      have g := receive_as (A:=A) (D:=source V) (Q:=Q) hp t'
      have c := clean_at t'
      have e : pattern ((hit (Perm.andVal j h),true)::(β ++ γ)) =
          (conj (hit j).ty (hit h).ty,true)::(pattern β ++ pattern γ) := by
        rw [pattern_cons,pattern_app]; rfl
      rw [stay_true,stay_app] at u
      obtain ⟨S,T,rfl,u,u'⟩ := u.app_inv
      rw [e] at g c hc ⊢
      have hc' := charged_app.mp (charged_true.mp hc).2
      refine reply_after g (.meet i c) rfl ?_
      rw [rest_types u,rest_types u']
      exact .fire (X:=(hit j).ty) (Y:=(hit h).ty) i.symm rfl rfl rfl rfl hq hz hr v
        (.packet (α:=(hit j,false)::β) (t₁.rep k₁) rfl (charged_false.mpr hc'.1) hq hz o hr
          (.cons ⟨rfl,fun _ => rfl⟩ u) v)
        (.packet (α:=(hit h,false)::γ) (t₂.rep k₂) rfl (charged_false.mpr hc'.2) hq hz o hr
          (.cons ⟨rfl,fun _ => rfl⟩ u') v)

/-- Install the principal pair of cuts in either order. -/
theorem reflect_main {u v : Slot}
    (h : Match (.fire A L M D Q c c') (.two (.fire n (par u v) f)
      (.val (x::l) d) (.val (y::m) e)) U V) :
    Reply (.main false) (.fire A L M D Q c c') (expose false n x l d y m e u v f) U V ∧
    Reply (.main true) (.fire A L M D Q c c') (expose true n y m e x l d v u f) U V := by
  cases h with
  | fire hA hL hM hD hU hQ hz hr w h g =>
    subst hA hL hM hD hU
    obtain ⟨r,rfl,t,i,k⟩ := h.val
    obtain ⟨r',rfl,t',i',k'⟩ := g.val
    obtain ⟨s,o⟩ := factor_code hQ.sound.openPar.factor
    have o' := Paint.par o
    have a := as_painted hQ hz w o'
    have b := o'.clean
    rw [ctx_cons,hz,w.types] at b
    rw [par_ty,dual] at hz
    obtain ⟨hu,hv⟩ := disj.inj hz
    obtain ⟨j,j'⟩ := principal_rank hr
    cases i with
    | cons z i => cases i' with
      | cons z' i' =>
        obtain ⟨F,G⟩ := match_pair (o.rep hQ.sound.openPar) t t' z.1 z'.1 hu hv j j' i k i' k' w
        exact ⟨reply_after (.reveal a) (.first b) rfl F,reply_after (.reveal a) (.second b) rfl G⟩

/-- Every admitted move of a related panel has an answer. The panel
may work on any premise and in any order. -/
theorem reflect (g : Beat j a b) (h : Match c a U V) (ok : Lively b) : Reply j c b U V := by
  induction h generalizing b with
  | done o r hr u v =>
    obtain ⟨rfl,o',r'⟩ := g.book o r
    exact ⟨0,_,by omega,.idle _,.done o' r' hr u v⟩
  | cut hp hq hx hy hr hL hM u v =>
    cases g with
    | root g => exact reflect_cut (.cut hp hq hx hy hr hL hM u v) g
  | send hp e hc hq hz o hr hD u v =>
    cases g with
    | root g => exact reflect_send (.send hp e hc hq hz o hr hD u v) g ok
  | ex e d w u h i =>
    cases g with
    | root g =>
      cases g with
      | returnRoute g =>
        obtain ⟨r,rfl,t,v,v'⟩ := h.val
        have k := route_fixed w v e g
        subst d
        refine reply_now .closeEx rfl (.of_val ?_ (route_within g v u) v')
        have c : ctx _ = ctx (stay _) := v.types.trans source_look
        rw [k]
        exact t.route _ (by rw [rest_pattern,← c,ctx_len]) _
    | one g => exact (i g ok).map _ .underEx (.ex e d w u)
  | wk e h i =>
    cases g with
    | root g =>
      cases g with
      | returnPad =>
        obtain ⟨r,rfl,t,v,v'⟩ := h.val
        subst e
        exact reply_now .closeWk rfl (.of_val (t.wk _) (.cons ⟨rfl,by simp⟩ v) v')
    | one g => exact (i g ok).map _ .underWk (.wk e)
  | par e h i =>
    cases g with
    | root g =>
      cases g with
      | returnPar =>
        obtain ⟨r,rfl,t,v,v'⟩ := h.val
        subst e
        exact reply_now .closePar rfl (.of_val t.par (Within.par v) v')
    | one g => exact (i g ok).map _ .underPar (.par e)
  | ctr e h i =>
    cases g with
    | root g =>
      cases g with
      | returnAdd g =>
        obtain ⟨r,rfl,t,v,v'⟩ := h.val
        subst e
        exact reply_now .closeCtr rfl (.of_val (t.ctr g) (Within.add v g) v')
    | one g => exact (i g ok).map _ .underCtr (.ctr e)
  | mix hn hm hd e h h' i i' =>
    cases g with
    | root g =>
      cases g with
      | combine =>
        obtain ⟨r,rfl,t,u,v⟩ := h.val
        obtain ⟨r',rfl,t',u',v'⟩ := h'.val
        subst hn hm hd e
        exact reply_now .closeMix rfl (match_mix t t' u v u' v')
    | left g => exact (i g ok.1).map _ .mixL (.mix hn hm hd e · h')
    | right g => exact (i' g ok.2).map _ .mixR (.mix hn hm hd e h)
  | tensor hn hm hd e h h' i i' =>
    cases g with
    | root g =>
      cases g with
      | rebuild =>
        obtain ⟨r,rfl,t,u,v⟩ := h.val
        obtain ⟨r',rfl,t',u',v'⟩ := h'.val
        subst hn hm hd e
        cases u with
        | cons a u => cases u' with
          | cons a' u' => exact reply_now .closeTensor rfl (match_tensor t t' a.1 a'.1 u v u' v')
    | left g => exact (i g ok.1).map _ .tensorL (.tensor hn hm hd e · h')
    | right g => exact (i' g ok.2).map _ .tensorR (.tensor hn hm hd e h)
  | fire hA hL hM hD hU hQ hz hr v h h' i i' =>
    cases g with
    | root g =>
      cases g with
      | firstL => exact (reflect_main (.fire hA hL hM hD hU hQ hz hr v h h')).1
      | firstR => exact (reflect_main (.fire hA hL hM hD hU hQ hz hr v h h')).2
    | left g => exact (i g ok.1).map _ .fireL (.fire hA hL hM hD hU hQ hz hr v · h')
    | right g => exact (i' g ok.2).map _ .fireR (.fire hA hL hM hD hU hQ hz hr v h)
  | turn e d h i =>
    cases g with
    | root g =>
      cases g with
      | swap =>
        obtain ⟨r,rfl,t,v,v'⟩ := h.val
        subst e d
        exact reply_now .closeTurn rfl (match_turn t v v')
    | one g => exact (i g ok).map _ .underTurn (.turn e d)
  | wait hK hH hD hU hq hy hr u h i =>
    cases g with
    | root g =>
      cases g with
      | second =>
        obtain ⟨r,rfl,t,v,k⟩ := h.val
        subst hK hH hD hU
        cases k with
        | cons a k => exact reply_now .resume rfl (match_resume hq t hy a.1 hr u v k)
    | one g => exact (i g ok).map _ .underWait (.wait hK hH hD hU hq hy hr u)
  | «seal» hK hH hD hU h i =>
    cases g with
    | root g =>
      cases g with
      | «seal» hp hq ha =>
        obtain ⟨r,rfl,t,v,k⟩ := h.val
        subst hK hH hD hU
        obtain ⟨um,ue⟩ := v.parts hq
        obtain ⟨k,uc⟩ := k.parts (ha.trans source_app.symm)
        obtain ⟨up,ud⟩ := k.parts hp
        exact reply_now .closeSeal rfl (match_seal t um ue up ud uc)
    | one g => exact (i g ok).map _ .underSeal (.seal hK hH hD hU)

end PWS.LKStar.Units.Structural.Stepwise
