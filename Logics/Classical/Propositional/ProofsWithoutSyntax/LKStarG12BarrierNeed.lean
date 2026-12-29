import ProofsWithoutSyntax.LKStarG12Barrier

/-! # c3: the exchange of a weakening with a contraction is needed

The states of `LKStarG12Barrier` are preserved by all other schemes. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Field.Barrier

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch In Closed i₀ i₁)
open PWS.LKStar.Syn.Need.Act (l d)
open PWS.LKStar.G12.Erase (Real)
open PWS.LKStar.G12.Need (Invariant c3_of)
open Fd

variable {p q t : MPT} {x y z : Addr} {A B : Formula} {r : URule} {Γ : ASeq} {n : ℕ}

/-- The forgotten set is empty unless the state is low. -/
lemma low_of {u : State} (h : MGood p) (i : In Cls p.concl) (e : model.eval p u)
    (m : z ∈ u.S none) : Low p.concl u := by
  induction p generalizing u z with
  | star => exact e.elim
  | ax x y n =>
    rcases e with rfl | ⟨c,rfl⟩
    · exact m.elim
    · simp [one] at m
  | mark x p ih => exact ih h.mark i e.1 m
  | wk x A p ih =>
    obtain ⟨u,e,rfl⟩ := e
    obtain ⟨⟨lo,na⟩,-⟩ := m
    refine ⟨lo.1,fun z k => ?_,fun z k => ?_⟩
    · simp only [MPT.concl,addRoot] at k
      split_ifs at k with f
      · exact na (Option.some.inj k)
      · exact lo.2.1 z k
    · simp only [MPT.concl,addRoot] at k
      split_ifs at k with f
      · exact .inr ⟨⟨lo,na⟩,.inr f⟩
      · exact (lo.2.2 z k).imp id fun k => ⟨⟨lo,na⟩,.inl k⟩
  | un r x p ih =>
    by_cases hr : r = .ctr
    swap
    · exact (no_or h i hr).elim
    subst hr
    obtain ⟨u,e,rfl⟩ := e
    have ip := (PWS.LKStar.G12.Need.in_ctr h).mp i
    have lo : Low p.concl u := by
      by_cases f : z = x
      · subst f; exact ih h.un ip e (mem_un_self.mp m).1
      · exact ih h.un ip e ((mem_un f).mp m).1
    obtain ⟨C,b,c,k⟩ := Perm.ctr_seq_ne_none h.1.2.1
    have root {z C'} (g : (MPT.un .ctr x p).concl z = some C') : z = x ∧ C' = C ∨
        z ≠ x ∧ z ≠ 2::x ∧ z ≠ 3::x ∧ p.concl z = some C' := by
      by_cases f : z = x
      · subst f
        simp only [MPT.concl,unOp_self,URule.seq,b,c] at g
        simp only [k,if_true,and_true,true_and] at g
        exact .inl ⟨rfl,(Option.some.inj g).symm⟩
      · have g₂ : z ≠ 2::x := by rintro rfl; rw [h.child_none h.un_seq] at g; cases g
        have g₃ : z ≠ 3::x := by rintro rfl; rw [h.child_none h.un_seq] at g; cases g
        simp only [MPT.concl] at g
        rw [unOp_of_ne _ _ f (by simp [URule.digits,g₂,g₃])] at g
        exact .inr ⟨f,g₂,g₃,g⟩
    refine ⟨.inl lo.1,fun z g => ?_,fun z g => ?_⟩
    · rcases root g with ⟨rfl,rfl⟩ | ⟨-,-,-,g⟩
      · exact lo.2.1 _ b
      · exact lo.2.1 _ g
    · rcases root g with ⟨rfl,rfl⟩ | ⟨f,g₂,g₃,g⟩
      · rcases lo.2.2 _ b with ⟨c',m⟩ | m
        · exact .inl ⟨c',mem_un_self.mpr (.inl m)⟩
        · rcases lo.2.2 _ c with ⟨c',m'⟩ | m'
          · exact .inl ⟨c',mem_un_self.mpr (.inr m')⟩
          · exact .inr (mem_un_self.mpr ⟨m,m'⟩)
      · refine (lo.2.2 _ g).imp (fun ⟨c',m⟩ => ⟨c',(mem_un f).mpr ⟨m,g₂,g₃⟩⟩) fun m => ?_
        exact (mem_un f).mpr ⟨m,g₂,g₃⟩
  | mix p q ih jh => obtain ⟨u,v,-,-,-,rfl⟩ := e; exact ((mem_mix.mp m).1 rfl).elim
  | and x p q ih jh =>
    obtain ⟨u,v,-,-,-,-,rfl⟩ := e
    by_cases f : z = x
    · subst f; exact ((mem_and_self.mp m).1 rfl).elim
    · exact ((mem_and f).mp m).1 rfl |>.elim

lemma none_eq {u v : State} (h : ∀ c : Bool, u.S (some c) = v.S (some c))
    (h' : ∀ z, z ∈ u.S none ↔ z ∈ v.S none) (t : u.T = v.T) : u = v := by
  refine Fs.ext (funext fun k => ?_) t
  cases k with
  | none => exact Set.ext h'
  | some c => exact h c

lemma mem_W {u : State} : z ∈ (W Γ x A u).S none ↔ (Low Γ u ∧ A ≠ l 1) ∧ (z ∈ u.S none ∨ z = x) :=
  Iff.rfl

lemma used_W {u : State} : used ((W Γ x A u).b z) ↔ used (u.b z) := Iff.rfl

/-- Weakening after a state that is not low leaves the forgotten set empty. -/
lemma W_idle {u : State} (h : ¬ (Low Γ u ∧ A ≠ l 1)) (e : ∀ z, z ∉ u.S none) : W Γ x A u = u :=
  none_eq (fun _ => rfl) (fun z => iff_of_false (fun m => h m.1) (e z)) rfl

/-- After a weakening the state is low exactly if it was and the formula is no positive atom. -/
lemma low_W {u : State} (n : Γ x = none) (a : ¬ used (u.b x)) :
    Low (addRoot x A Γ) (W Γ x A u) ↔ Low Γ u ∧ A ≠ l 1 := by
  constructor
  · rintro ⟨j,no,k⟩
    have na : A ≠ l 1 := fun e => no x (by simp [addRoot,e])
    refine ⟨⟨j,fun z e => ?_,fun z e => ?_⟩,na⟩ <;>
      have f : z ≠ x := by rintro rfl; rw [n] at e; cases e
    · exact no z (by simpa [addRoot,f] using e)
    · rcases k z (by simpa [addRoot,f] using e) with k | k
      · exact .inl k
      · exact k.1.1.2.2 z e
  · rintro ⟨lo,na⟩
    refine ⟨lo.1,fun z k => ?_,fun z k => ?_⟩
    · simp only [addRoot] at k
      split_ifs at k with f
      · exact na (Option.some.inj k)
      · exact lo.2.1 z k
    · simp only [addRoot] at k
      split_ifs at k with f
      · exact .inr ⟨⟨lo,na⟩,.inr f⟩
      · exact (lo.2.2 z k).imp id fun k => ⟨⟨lo,na⟩,.inl k⟩

lemma eval_dax {s : State} : model.eval (dax x y n) s ↔ s = none' := by
  constructor
  · rintro ⟨rfl | ⟨c,rfl⟩,m⟩
    · rfl
    · exact (m ⟨c,show x ∈ (one c x y).S (some c) by simp [one]⟩).elim
  · rintro rfl; exact ⟨.inl rfl,fun ⟨_,m⟩ => m⟩

/-- Contraction with a weakened copy. -/
lemma copy {c c' : ℕ} (b : Copies c' c) (h : MGood (.un .ctr x (.wk (c'::x) A p)))
    (i : In Cls (MPT.un .ctr x (.wk (c'::x) A p)).concl) {s : State} :
    model.eval (.un .ctr x (.wk (c'::x) A p)) s ↔ model.eval (p.readdress (dropCopy x c)) s := by
  obtain ⟨σ,a,k⟩ := drop laws b h
  have iw := (PWS.LKStar.G12.Need.in_ctr h).mp i
  have ip := iw.wk h.un
  have ca := (only_copy b h).2.1
  have cc : c::x ≠ c'::x := by rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have same {u : State} (e : model.eval p u) : model.un .ctr x (W p.concl (c'::x) A u) = u.move σ := by
    have no (j) : c'::x ∉ u.S j := absent laws h.un.wk.1 h.un.1.2 e j
    -- the forgotten set of `u` survives
    have keep (z) (m : z ∈ u.S none) : Low p.concl u ∧ A ≠ l 1 := by
      have lo := low_of h.un.wk ip e m
      exact ⟨lo,fun f => lo.2.1 _ (f ▸ ca)⟩
    refine k u _ e (fun j z n => ?_) (fun j => ?_) ?_
    · cases j with
      | some j => rfl
      | none =>
        rw [mem_W]
        exact ⟨fun m => m.2.resolve_right n,fun m => ⟨keep z m,.inl m⟩⟩
    · cases j with
      | some j =>
        have := no (some j)
        rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact or_iff_right this
        · exact or_iff_left this
      | none =>
        have key : (c'::x ∈ (W p.concl (c'::x) A u).S none ∧ c::x ∈ (W p.concl (c'::x) A u).S none) ↔
            c::x ∈ u.S none := by
          rw [mem_W,mem_W]
          exact ⟨fun m => m.2.2.resolve_right cc,fun m => ⟨⟨keep _ m,.inr rfl⟩,keep _ m,.inl m⟩⟩
        rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact key
        · exact and_comm.trans key
    · refine Tk.ext (propext (or_iff_left ?_)) rfl
      rintro ⟨c₁,c₂,-,m,m'⟩
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact no (some c₁) m
      · exact no (some c₂) m'
  constructor
  · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
    rw [same e]; exact (a u).mpr e
  · intro e
    rw [← move_symm (u := s) σ] at e ⊢
    have e := (a _).mp e
    exact ⟨_,⟨_,e,rfl⟩,(same e).symm⟩

lemma mix_none {u v : State} (z) : z ∉ (model.mix u v).S none := fun m => (mem_mix.mp m).1 rfl
lemma and_none {u v : State} (z) : z ∉ (model.and x u v).S none := fun m => by
  by_cases f : z = x
  · subst f; exact (mem_and_self.mp m).1 rfl
  · exact ((mem_and f).mp m).1 rfl

lemma mix_W {u v : State} : model.mix (W Γ x A u) v = model.mix u v :=
  none_eq (fun _ => rfl) (fun z => iff_of_false (mix_none z) (mix_none z)) rfl
lemma mix_W' {u v : State} : model.mix u (W Γ x A v) = model.mix u v :=
  none_eq (fun _ => rfl) (fun z => iff_of_false (mix_none z) (mix_none z)) rfl
lemma and_W {u v : State} : model.and x (W Γ y A u) v = model.and x u v :=
  none_eq (fun _ => rfl) (fun z => iff_of_false (and_none z) (and_none z)) rfl
lemma and_W' {u v : State} : model.and x u (W Γ y A v) = model.and x u v :=
  none_eq (fun _ => rfl) (fun z => iff_of_false (and_none z) (and_none z)) rfl

lemma concl_mixL : (MPT.mix (.wk x A p) q).concl = (MPT.wk x A (.mix p q)).concl := by
  funext z; simp only [MPT.concl,mixOp,addRoot]; split_ifs <;> rfl

lemma concl_mixR (h : MGood (.mix p (.wk x A q))) :
    (MPT.mix p (.wk x A q)).concl = (MPT.wk x A (.mix p q)).concl := by
  funext z; simp only [MPT.concl,mixOp,addRoot]
  split_ifs with f
  · subst f
    have : p.concl z = none := (h.1.2.2 z).resolve_right (by simp [MPT.concl,addRoot])
    rw [this]; rfl
  · rfl

lemma concl_andL (h : MGood (.and x (.wk y A p) q)) (b : y ≠ 0::x) :
    (MPT.and x (.wk y A p) q).concl = (MPT.wk y A (.and x p q)).concl := by
  have r : (MPT.wk y A p).concl y ≠ none := by simp [MPT.concl,addRoot]
  have a : y ≠ x := by rintro rfl; exact r h.1.2.2.2.2.1
  have c : y ≠ 1::x := by
    rintro rfl; exact (h.1.2.2.2.2.2.2 _).elim r h.1.2.2.2.1
  funext z
  simp only [MPT.concl,andOp,andSeq,andV,addRoot,if_neg b.symm]
  by_cases f : z = y
  · subst f; simp [a,b,c]
  · simp [f]

lemma concl_andR (h : MGood (.and x p (.wk y A q))) (b : y ≠ 1::x) :
    (MPT.and x p (.wk y A q)).concl = (MPT.wk y A (.and x p q)).concl := by
  have r : (MPT.wk y A q).concl y ≠ none := by simp [MPT.concl,addRoot]
  have a : y ≠ x := by rintro rfl; exact r h.1.2.2.2.2.2.1
  have c : y ≠ 0::x := by
    rintro rfl; exact (h.1.2.2.2.2.2.2 _).elim h.1.2.2.1 r
  have n : p.concl y = none := (h.1.2.2.2.2.2.2 y).resolve_right r
  funext z
  simp only [MPT.concl,andOp,andSeq,andV,addRoot,if_neg b.symm]
  by_cases f : z = y
  · subst f; simp [a,b,c,n]
  · simp [f]

lemma concl_K (g : MGood (.wk x (.conj A B) (.mix p q))) :
    (K x A B p q).concl = (MPT.wk x (.conj A B) (.mix p q)).concl := by
  have ap := g.apart
  have no (d : ℕ) : (MPT.mix p q).concl (d::x) = none := by
    by_contra k; exact (ap _ k).1 (List.suffix_cons _ _)
  have n₀ := no 0
  have n₁ := no 1
  simp only [MPT.concl,mixOp] at n₀ n₁
  funext z
  simp only [K,MPT.concl,andOp,andSeq,andV,addRoot,mixOp,if_true]
  split_ifs with f f₀ f₁
  · rfl
  · rw [f₀,n₀]
  · rw [f₁,n₁]
  · rfl

theorem invariant : Invariant model.eval Cls (· = .wun_ctr) where
  ctx C c e _ := ctx C c e
  rot e h _ _ _ := rot laws e h
  rule {n p q} real o e h g i sf sf' := by
    funext s
    apply propext
    cases e with
    | exchange => exact (real.1 rfl).elim
    | swap => exact (real.2.1 rfl).elim
    | drop => exact (real.2.2 rfl).elim
    | wun_ctr => exact (o rfl).elim
    | wun_or0 | wun_or1 | wun_or2 | o3a | o3b | o3c | o3d => exact (no_or h i (by simp)).elim
    | m2un_or0 | m2un_or1 | m2un_or2 | m2side_or0 | m2side_or1 | m2side_or2 =>
      exact (no_or h.mark i (by simp)).elim
    | o2a => exact copy (.inl ⟨rfl,rfl⟩) h i
    | o2b => exact copy (.inr ⟨rfl,rfl⟩) h i
    | m2side_ctr n => exact mark_un h n
    | m2mixL a => exact mark_mixL laws same h a
    | m2mixR a => exact mark_mixR laws same h a
    | m2andL a n => exact mark_andL laws same h a n
    | m2andR a n => exact mark_andR laws same h a n
    | m2comm => exact mark_comm
    | m2idem => exact mark_idem
    | @ww x y A B p =>
      have swap {x y : Addr} {A B : Formula} (h : MGood (.wk y B (.wk x A p)))
          {u : State} (e : model.eval p u) (z) :
          z ∈ (W (addRoot x A p.concl) y B (W p.concl x A u)).S none ↔
            Low p.concl u ∧ (A ≠ l 1 ∧ B ≠ l 1) ∧ (z ∈ u.S none ∨ z = x ∨ z = y) := by
        rw [mem_W,low_W h.wk.1.2 (fun ⟨c,m⟩ => absent laws h.wk.wk.1 h.wk.1.2 e _ m),mem_W]
        tauto
      constructor
      · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
        refine ⟨_,⟨u,e,rfl⟩,none_eq (fun _ => rfl) (fun z => ?_) rfl⟩
        exact (swap h e z).trans (Iff.trans (by tauto) (swap g e z).symm)
      · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
        refine ⟨_,⟨u,e,rfl⟩,none_eq (fun _ => rfl) (fun z => ?_) rfl⟩
        exact (swap g e z).trans (Iff.trans (by tauto) (swap h e z).symm)
    | @wmixL x A p q =>
      have idle {u v : State} (e : model.eval p u) (f : model.eval q v) (a : model.apart u.T v.T) :
          W (MPT.mix p q).concl x A (model.mix u v) = model.mix u v :=
        W_idle (fun k => mix_not_low g.wk sf' ((concl_mixL ▸ i).wk g) e f a k.1) mix_none
      constructor
      · rintro ⟨_,v,⟨u,e,rfl⟩,f,a,rfl⟩
        exact ⟨_,⟨u,v,e,f,a,rfl⟩,mix_W.trans (idle e f a).symm⟩
      · rintro ⟨_,⟨u,v,e,f,a,rfl⟩,rfl⟩
        exact ⟨_,v,⟨u,e,rfl⟩,f,a,(idle e f a).trans mix_W.symm⟩
    | @wmixR x A p q =>
      have idle {u v : State} (e : model.eval p u) (f : model.eval q v) (a : model.apart u.T v.T) :
          W (MPT.mix p q).concl x A (model.mix u v) = model.mix u v :=
        W_idle (fun k => mix_not_low g.wk sf' (((concl_mixR h) ▸ i).wk g) e f a k.1) mix_none
      constructor
      · rintro ⟨u,_,e,⟨v,f,rfl⟩,a,rfl⟩
        exact ⟨_,⟨u,v,e,f,a,rfl⟩,mix_W'.trans (idle e f a).symm⟩
      · rintro ⟨_,⟨u,v,e,f,a,rfl⟩,rfl⟩
        exact ⟨u,_,e,⟨v,f,rfl⟩,a,(idle e f a).trans mix_W'.symm⟩
    | @wandL x y A p q b =>
      have idle {u v : State} (e : model.eval p u) (f : model.eval q v) (a : model.apart u.T v.T)
          (c : model.conOk (u.b (0::x)) (v.b (1::x))) :
          W (MPT.and x p q).concl y A (model.and x u v) = model.and x u v :=
        W_idle (fun k => and_not_low g.wk (((concl_andL h b) ▸ i).wk g) e f a c k.1) and_none
      constructor
      · rintro ⟨_,v,⟨u,e,rfl⟩,f,a,c,rfl⟩
        exact ⟨_,⟨u,v,e,f,a,c,rfl⟩,and_W.trans (idle e f a c).symm⟩
      · rintro ⟨_,⟨u,v,e,f,a,c,rfl⟩,rfl⟩
        exact ⟨_,v,⟨u,e,rfl⟩,f,a,c,(idle e f a c).trans and_W.symm⟩
    | @wandR x y A p q b =>
      have idle {u v : State} (e : model.eval p u) (f : model.eval q v) (a : model.apart u.T v.T)
          (c : model.conOk (u.b (0::x)) (v.b (1::x))) :
          W (MPT.and x p q).concl y A (model.and x u v) = model.and x u v :=
        W_idle (fun k => and_not_low g.wk (((concl_andR h b) ▸ i).wk g) e f a c k.1) and_none
      constructor
      · rintro ⟨u,_,e,⟨v,f,rfl⟩,a,c,rfl⟩
        exact ⟨_,⟨u,v,e,f,a,c,rfl⟩,and_W'.trans (idle e f a c).symm⟩
      · rintro ⟨_,⟨u,v,e,f,a,c,rfl⟩,rfl⟩
        exact ⟨u,_,e,⟨v,f,rfl⟩,a,c,(idle e f a c).trans and_W'.symm⟩
    | @o4 x A B p q =>
      have idle {u v : State} (e : model.eval p u) (f : model.eval q v) (a : model.apart u.T v.T) :
          W (MPT.mix p q).concl x (.conj A B) (model.mix u v) = model.mix u v :=
        W_idle (fun k => mix_not_low g.wk sf' (((concl_K g) ▸ i).wk g) e f a k.1) mix_none
      have ap := g.apart
      have fr {t : MPT} {u : State} (gt : t.WF) (e : model.eval t u)
          (d : ∀ z, t.concl z ≠ none → (MPT.mix p q).concl z ≠ none) (j) :
          x ∉ u.S j ∧ 0::x ∉ u.S j ∧ 1::x ∉ u.S j := by
        refine ⟨?_,?_,?_⟩ <;> intro m <;> have k := ap _ (d _ (roots laws gt e m))
        · exact k.ne rfl
        · exact k.1 (List.suffix_cons _ _)
        · exact k.1 (List.suffix_cons _ _)
      have key {u v : State} (e : model.eval p u) (f : model.eval q v) :
          model.conOk (u.b (0::x)) (v.b (1::x)) ∧ model.and x u v = model.mix u v := by
        have a := fr g.wk.mix.1.1 e fun z m => mix_ne_none_left m
        have b := fr g.wk.mix.2.1 f fun z m => mix_ne_none_right m
        have ua : ¬ used (u.b (0::x)) := fun ⟨c,m⟩ => (a _).2.1 m
        have vb : ¬ used (v.b (1::x)) := fun ⟨c,m⟩ => (b _).2.2 m
        refine ⟨iff_of_false ua vb,Fs.ext (funext fun k => ?_) rfl⟩
        ext z
        rw [mem_mix]
        by_cases f : z = x
        · subst f; rw [mem_and_self]
          exact iff_of_false (fun m => m.2.elim ua vb) fun m => m.2.elim (a k).1 (b k).1
        · rw [mem_and f]
          have h₀ : z = 0::x → z ∉ u.S k ∧ z ∉ v.S k := fun e => e ▸ ⟨(a k).2.1,(b k).2.1⟩
          have h₁ : z = 1::x → z ∉ u.S k ∧ z ∉ v.S k := fun e => e ▸ ⟨(a k).2.2,(b k).2.2⟩
          tauto
      constructor
      · rintro ⟨_,_,⟨u,e,rfl⟩,⟨v,f,rfl⟩,a,-,rfl⟩
        exact ⟨_,⟨u,v,e,f,a,rfl⟩,
          and_W.trans (and_W'.trans ((key e f).2.trans (idle e f a).symm))⟩
      · rintro ⟨_,⟨u,v,e,f,a,rfl⟩,rfl⟩
        exact ⟨_,_,⟨u,e,rfl⟩,⟨v,f,rfl⟩,a,(key e f).1,
          (idle e f a).trans ((key e f).2.symm.trans (and_W'.symm.trans and_W.symm))⟩
    | @m2un_ctr x p =>
      have un_used {u : State} : used ((model.un .ctr x u).b x) ↔ used (u.b (2::x)) ∨ used (u.b (3::x)) := by
        constructor
        · rintro ⟨c,m⟩; exact (mem_un_self.mp m).imp (fun m => ⟨c,m⟩) fun m => ⟨c,m⟩
        · rintro (⟨c,m⟩ | ⟨c,m⟩)
          · exact ⟨c,mem_un_self.mpr (.inl m)⟩
          · exact ⟨c,mem_un_self.mpr (.inr m)⟩
      constructor
      · rintro ⟨⟨u,e,rfl⟩,m⟩
        have m := (not_congr un_used).mp m
        push Not at m
        exact ⟨u,⟨⟨e,m.2⟩,m.1⟩,rfl⟩
      · rintro ⟨u,⟨⟨e,m⟩,m'⟩,rfl⟩
        exact ⟨⟨u,e,rfl⟩,fun f => (un_used.mp f).elim m' m⟩
    | m2wk n =>
      constructor
      · rintro ⟨⟨u,e,rfl⟩,m⟩
        exact ⟨u,⟨e,m⟩,rfl⟩
      · rintro ⟨u,⟨e,m⟩,rfl⟩
        exact ⟨⟨u,e,rfl⟩,m⟩
    | @m2and x p q =>
      have an_used {u v : State} : used ((model.and x u v).b x) ↔ used (u.b (0::x)) ∨ used (v.b (1::x)) := by
        constructor
        · rintro ⟨c,m⟩; exact (mem_and_self.mp m).2
        · intro m; exact ⟨true,mem_and_self.mpr ⟨by simp [model],m⟩⟩
      constructor
      · rintro ⟨⟨u,v,e,f,a,c,rfl⟩,m⟩
        have m := (not_congr an_used).mp m
        push Not at m
        exact ⟨u,v,⟨e,m.1⟩,⟨f,m.2⟩,a,c,rfl⟩
      · rintro ⟨u,v,⟨e,m⟩,⟨f,m'⟩,a,c,rfl⟩
        exact ⟨⟨u,v,e,f,a,c,rfl⟩,fun k => (an_used.mp k).elim m m'⟩
    | @m3 x A p =>
      refine ⟨fun k => k.1,fun k => ⟨k,?_⟩⟩
      obtain ⟨u,e,rfl⟩ := k
      exact fun ⟨c,f⟩ => absent laws h.mark.wk.1 h.mark.1.2 e _ f
    | @m1R x A p q =>
      constructor
      · rintro ⟨u,v,e,f,a,c,rfl⟩
        refine ⟨u,v,e,⟨f,fun m => ?_⟩,a,c,rfl⟩
        obtain ⟨u,e,rfl⟩ := e
        obtain ⟨c',m⟩ := c.mpr m
        exact absent laws h.and.1.wk.1 h.and.1.1.2 e _ m
      · rintro ⟨u,v,e,⟨f,-⟩,a,c,rfl⟩; exact ⟨u,v,e,f,a,c,rfl⟩
    | @m1L x B p q =>
      constructor
      · rintro ⟨u,v,e,f,a,c,rfl⟩
        refine ⟨u,v,⟨e,fun m => ?_⟩,f,a,c,rfl⟩
        obtain ⟨v,f,rfl⟩ := f
        obtain ⟨c',m⟩ := c.mp m
        exact absent laws h.and.2.wk.1 h.and.2.1.2 f _ m
      · rintro ⟨u,v,⟨e,-⟩,f,a,c,rfl⟩; exact ⟨u,v,e,f,a,c,rfl⟩
    | @m6R x p q =>
      constructor
      · rintro ⟨u,v,⟨e,m⟩,f,a,c,rfl⟩; exact ⟨u,v,⟨e,m⟩,⟨f,fun k => m (c.mpr k)⟩,a,c,rfl⟩
      · rintro ⟨u,v,e,⟨f,-⟩,a,c,rfl⟩; exact ⟨u,v,e,f,a,c,rfl⟩
    | @m6L x p q =>
      constructor
      · rintro ⟨u,v,e,⟨f,m⟩,a,c,rfl⟩; exact ⟨u,v,⟨e,fun k => m (c.mp k)⟩,⟨f,m⟩,a,c,rfl⟩
      · rintro ⟨u,v,⟨e,-⟩,f,a,c,rfl⟩; exact ⟨u,v,e,f,a,c,rfl⟩
    | @flip x y n =>
      rw [eval_dax]
      constructor
      · rintro ⟨rfl | ⟨c,rfl⟩,m⟩
        · rfl
        · exact (m ⟨c,show y ∈ (one c x y).S (some c) by simp [one]⟩).elim
      · rintro rfl; exact ⟨.inl rfl,fun ⟨_,m⟩ => m⟩
    | @exch a b x y m n =>
      have key {a b x y : Addr} {m n : ℕ} : model.eval (.wk a (.lit m false)
          (.wk b (.lit m true) (dax x y n))) s ↔ s = none' := by
        have idle {Γ x A} : W Γ x A none' = none' := W_idle (fun k => k.1.1) fun _ m => m
        constructor
        · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
          rw [eval_dax.mp e,idle,idle]
        · rintro rfl
          exact ⟨_,⟨_,eval_dax.mpr rfl,rfl⟩,(by rw [idle,idle] : none' = W _ _ _ (W _ _ _ none'))⟩
      rw [key,key]
    | @absorb x y n p =>
      have hn : Cls (.lit n false) ∧ Cls (.lit n true) := by
        have hx := h.mix.1.mark.1
        constructor
        · exact i x _ (by simp [dax,MPT.concl,mixOp,axOp])
        · exact i y _ (by simp [dax,MPT.concl,mixOp,axOp,Ne.symm hx])
      have n1 : n = 1 := by simpa [Cls,l,d] using hn.2
      subst n1
      have z (u : State) (e : ∀ z, z ∉ u.S none) : model.mix none' u = u := by
        refine none_eq (fun c => ?_) (fun z => iff_of_false (mix_none z) (e z)) ?_
        · ext z; exact mem_mix.trans (by simp [model,none'])
        · exact Tk.ext (propext (or_iff_right id)) (Set.empty_union _)
      have two (u : State) : W (addRoot y (.lit 1 true) p.concl) x (.lit 1 false)
          (W p.concl y (.lit 1 true) u) = model.mix none' u := by
        refine none_eq (fun c => ?_) (fun z => ?_) ?_
        · ext z
          have : z ∈ (model.mix none' u).S (some c) ↔ z ∈ u.S (some c) :=
            mem_mix.trans (by simp [model,none'])
          exact this.symm
        · exact iff_of_false (fun m => m.1.2 rfl) (mix_none z)
        · exact (Tk.ext (propext (or_iff_right id)) (Set.empty_union _)).symm
      constructor
      · rintro ⟨u,v,e,f,-,rfl⟩
        rw [eval_dax.mp e]
        exact ⟨_,⟨v,f,rfl⟩,(two v).symm⟩
      · rintro ⟨_,⟨u,e,rfl⟩,rfl⟩
        exact ⟨none',u,eval_dax.mpr rfl,e,Set.empty_disjoint _,two u⟩

/-! ## The verdict -/

/-- Two links whose ends `1` are joined by a conjunction. -/
def two : Weak.WPT := .and [1] (.ax [0,1] [2,2] 1) (.ax [1,1] [3,2] 1)

def after : Weak.WPT := .wk [3] (l 5) (.un .ctr [2] two)
def before : Weak.WPT := .un .ctr [2] (.wk [3] (l 5) two)

/-- Both links in `two` are followed. -/
def both : State := model.and [1] (one true [0,1] [2,2]) (one false [1,1] [3,2])

lemma both_eval : model.eval (embed two) both :=
  ⟨_,_,.inr ⟨true,rfl⟩,.inr ⟨false,rfl⟩,by simp [model,one],
    ⟨fun _ => ⟨false,by simp [one,Fs.b]⟩,fun _ => ⟨true,by simp [one,Fs.b]⟩⟩,rfl⟩

/-- No link is joined before the contraction. -/
lemma apart_two {u : State} (e : model.eval (embed two) u) : ¬ u.T.j := by
  obtain ⟨u,v,e,f,-,-,rfl⟩ := e
  rcases e with rfl | ⟨c,rfl⟩ <;> rcases f with rfl | ⟨c',rfl⟩ <;> exact fun h => h.elim id id

lemma concl_after {z : Addr} {A : Formula} (e : (Weak.WPT.un .ctr [2] two).concl z = some A) :
    z = [1] ∧ A = .conj (l 1) (l 1) ∨ z = [2] ∧ A = d 1 := by
  simp only [two,Weak.WPT.concl,unOp,URule.digits,andOp,andSeq,andV,axOp,URule.seq] at e
  by_cases f : z = [2]
  · subst f; refine .inr ⟨rfl,?_⟩; simp [contractible] at e; exact e.symm
  · refine .inl ?_
    by_cases g : z = [1]
    · subst g; refine ⟨rfl,?_⟩; simp at e; exact e.symm
    · simp [f,g] at e; grind

theorem c3_wun_ctr : Qc3 s_wun_ctr := by
  obtain ⟨ha,hb,i⟩ := PWS.LKStar.Syn.Need.Check.same_spec (n := 12) (a := after) (b := before)
    (by decide +kernel)
  refine c3_of invariant closed_cls ha hb ?_ i ?_
  · intro z A e
    simp only [after,Weak.WPT.concl,addRoot] at e
    split_ifs at e with f
    · cases e; exact .inr (.inr (.inl rfl))
    · rcases concl_after e with ⟨-,rfl⟩ | ⟨-,rfl⟩
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inl rfl)
  · intro e
    -- after the contraction both links are joined
    have lo : Low (Weak.WPT.un .ctr [2] two).concl (model.un .ctr [2] both) := by
      refine ⟨.inr ⟨true,false,by simp,?_,?_⟩,fun z k => ?_,fun z k => ?_⟩
      · exact (mem_and (by simp)).mpr ⟨by simp [model],.inl (by simp [one,i₀]),by simp [i₀],by simp [i₀]⟩
      · exact (mem_and (by simp)).mpr ⟨by simp [model],.inr (by simp [one,i₁]),by simp [i₁],by simp [i₁]⟩
      · rcases concl_after k with ⟨-,k⟩ | ⟨-,k⟩ <;> simp [l,d] at k
      · rcases concl_after k with ⟨rfl,-⟩ | ⟨-,k⟩
        · refine .inl ⟨true,(mem_un (by simp)).mpr ⟨mem_and_self.mpr ⟨by simp [model],.inl ?_⟩,by simp [i₀],by simp [i₁]⟩⟩
          exact ⟨true,by simp [one,Fs.b]⟩
        · simp [d] at k
    have k : model.eval (embed after) (W (MPT.un .ctr [2] (embed two)).concl [3] (l 5) (model.un .ctr [2] both)) :=
      ⟨_,⟨_,both_eval,rfl⟩,rfl⟩
    rw [e] at k
    have m : [3] ∈ (W (MPT.un .ctr [2] (embed two)).concl [3] (l 5) (model.un .ctr [2] both)).S none := by
      refine ⟨⟨?_,by simp [l]⟩,.inr rfl⟩
      exact lo
    obtain ⟨_,⟨u,k,rfl⟩,f⟩ := k
    rw [f] at m
    exact apart_two k ((mem_un (by simp)).mp m).1.1.1.1

end PWS.LKStar.G12.Field.Barrier
