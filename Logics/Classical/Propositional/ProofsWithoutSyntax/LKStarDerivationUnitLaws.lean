import ProofsWithoutSyntax.LKStarDerivationUnitAssembled

/-! # Laws of cuts, with units

The laws of `LKStarDerivationLaws` hold with both units, in full LK and in
LK*W. In LK*W the law for weakened cut formulas needs one more hypothesis:
the premise that is returned has to be a derivation of LK*W. Otherwise the
phase of the cut would still collapse duplicate vertices of this premise. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Elementary (rule rule_lawful)

variable {A B : Formula} {F G : Figure ℕ} {L M N K : Seq} {p q r : Code} {C : Code → Code}
  {Γ Δ Ω : ASeq} {i j : Addr} {xs ys zs : List Addr} {X : Annals Γ} {Y : Annals Δ}
  {Z : Annals Ω} {x y : Slot} {l m k n : Rows} {w : Bool}

/-! ## Values at addressed targets -/

/-- An exchange reads the same combinatorial proofs in another order. -/
theorem read_ex (t : LK p L) (u : Boundary Γ zs L) (s : Shuffle) :
    Value w (.ex s p) (s.act L) (.read (s.act zs) X) ↔ Value w p L (.read zs X) := by
  have key {q : Code} (h : Free q L) :
      Shown (.ex s q) (.read (s.act zs) X) ↔ Shown q (.read zs X) := by
    have e : (boundary_act u s).print (.ex s h) = u.print h := by
      simp only [Boundary.print,Code.write,Shuffle.rev_act]
    rw [shown_iff (boundary_act u s) (.ex s h),shown_iff u h,e]
  rw [value_iff (.ex s t),value_iff t]
  constructor
  · rintro ⟨_,n,e⟩
    cases n with | ex _ n => exact ⟨_,n,(key (n.free t)).mp e⟩
  · rintro ⟨q,n,e⟩
    exact ⟨_,n.ex s,(key (n.free t)).mpr e⟩

/-- A cut is the graph cut of G7e on the values of its premises. -/
theorem read_cut (f : Frame Γ Δ Ω i j A) (u : Boundary Γ (i::xs) (A::L))
    (v : Boundary Δ (j::ys) (A.dual::M)) (o : Boundary Ω (xs ++ ys) (L ++ M)) (t : LK p (A::L)) :
    Value w (.cut A p q) (L ++ M) (.read (xs ++ ys) Z) ↔ ∃ (X : Annals Γ) (Y : Annals Δ),
      Value w p (A::L) (.read (i::xs) X) ∧ Value w q (A.dual::M) (.read (j::ys) Y) ∧
        rule w f X Y Z := by
  rw [value_cut t]
  constructor
  · rintro ⟨F,G,h,g,k⟩
    obtain ⟨X,hx,a⟩ := h.image u
    obtain ⟨Y,hy,b⟩ := g.image v
    exact ⟨X,Y,h.map a,g.map b,(cut_reduce f u v o hx hy).mp (k.map a b (.refl _))⟩
  · rintro ⟨X,Y,h,g,k⟩
    exact ⟨_,_,h,g,(cut_reduce f u v o (h.joins u) (g.joins v)).mpr k⟩

/-- One addressed target is enough to compare two derivations. -/
theorem same_read (u : Boundary Γ zs L) (tp : LK p L) (tq : LK q L)
    (h : ∀ X : Annals Γ, Value w p L (.read zs X) ↔ Value w q L (.read zs X)) :
    Same w L p q := by
  refine ⟨tp,tq,fun F => ⟨fun v => ?_,fun v => ?_⟩⟩
  · obtain ⟨X,_,e⟩ := v.image u
    exact ((h X).mp (v.map e)).map e.symm
  · obtain ⟨X,_,e⟩ := v.image u
    exact ((h X).mpr (v.map e)).map e.symm

/-! ## The two sides of a cut -/

/-- The calculation of G8b has no preferred side. -/
theorem calculate_symm (a : y.ty = x.ty.dual) (h : Calculate forest x l y m k n) :
    Calculate forest y m x l n k := by
  have e : rank y.ty = rank x.ty := by rw [a,rank_dual]
  unfold Calculate at h ⊢
  rw [e]
  generalize rank x.ty = d at h
  cases d with
  | zero => exact h.elim
  | succ d =>
    cases h with
    | erase g =>
      cases g with
      | left => exact .erase (.right ..)
      | right => exact .erase (.left ..)
    | left a b g => exact .right b a g
    | right a b g => exact .left b a g

theorem reduce_symm (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (o : Perm.Incomp Ω)
    (h : JoinOK X) (g : JoinOK Y) (t : Reduce f X Y Z) : Reduce f.swap Y X Z := by
  rw [← large_reduce f a b o h g] at t
  rw [← large_reduce f.swap b a o g h]
  obtain ⟨zs,ws,x,l,y,m,k,n,ez,ew,vx,sx,vy,sy,t,w⟩ := t
  obtain ⟨hx,tx⟩ := f.tail ez vx.1
  obtain ⟨hy,ty⟩ := f.swap.tail ew vy.1
  have d : y.ty = x.ty.dual := by rw [hx,hy]
  obtain ⟨c,c',_⟩ := calculate_safe t d sx sy
  have w := view_act w (.roll zs.length ws.length)
  rw [Shuffle.roll_two,show zs.length = k.length from
      ((ctx_length c).trans (FitsAt.length tx).symm).symm,
    show ws.length = n.length from ((ctx_length c').trans (FitsAt.length ty).symm).symm,
    Shuffle.roll_two] at w
  exact ⟨ws,zs,y,m,x,l,n,k,ew,ez,vy,sy,vx,sx,calculate_symm d t,w⟩

theorem reduce_swap (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (o : Perm.Incomp Ω)
    (h : JoinOK X) (g : JoinOK Y) : Reduce f.swap Y X Z ↔ Reduce f X Y Z := by
  refine ⟨fun t => ?_,reduce_symm f a b o h g⟩
  have k := reduce_symm f.swap b a o g h t
  rw [← large_reduce f.swap.swap a b o h g] at k
  exact (large_reduce f a b o h g).mp k

theorem rule_swap (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (o : Perm.Incomp Ω)
    (h : JoinOK X) (g : JoinOK Y) : rule w f.swap Y X Z ↔ rule w f X Y Z := by
  cases w with
  | false => exact reduce_swap f a b o h g
  | true => exact exists_congr fun U => and_congr_left fun _ => reduce_swap f a b o h g

/-- **A cut can be turned.** The exchange restores the conclusion. -/
theorem same_turn (tp : LK p (A::L)) (tq : LK q (A.dual::M)) :
    Same w (L ++ M) (.cut A p q) (.ex (.roll M.length L.length) (.cut A.dual q p)) := by
  obtain ⟨i,j,xs,ys,Γ,Δ,Ω,f,u,v,o⟩ := some_frame A L M
  have tp' : LK p (A.dual.dual::L) := by simpa using tp
  have u' : Boundary Γ (i::xs) (A.dual.dual::L) := by simpa using u
  have hx : xs.length = L.length := Nat.succ.inj u.len
  have hy : ys.length = M.length := Nat.succ.inj v.len
  have o' : Boundary Ω (ys ++ xs) (M ++ L) := by
    have h := boundary_act o (.roll xs.length ys.length)
    rwa [Shuffle.roll_two,hx,hy,Shuffle.roll_two] at h
  have c : LK (.cut A.dual q p) (M ++ L) := .cut _ trivial tq tp'
  have k := fun Z : Annals Ω => read_ex (w:=w) c o' (.roll M.length L.length) (X:=Z)
  have c' := Judges.ex (.roll M.length L.length) c
  rw [Shuffle.roll_two] at c'
  refine same_read o (.cut _ trivial tp tq) c' fun Z => ?_
  have k := k Z
  rw [Shuffle.roll_two] at k
  rw [← hx,← hy,Shuffle.roll_two] at k
  rw [hx,hy] at k
  rw [k,read_cut f u v o tp,read_cut f.swap v u' o' tq]
  constructor
  · rintro ⟨X,Y,h,g,r⟩
    exact ⟨Y,X,g,by simpa using h,(rule_swap f ⟨u.inc,finite_of_enum u.enum⟩
      ⟨v.inc,finite_of_enum v.enum⟩ o.inc (h.joins u) (g.joins v)).mpr r⟩
  · rintro ⟨Y,X,g,h,r⟩
    have h : Value w p (A::L) (.read (i::xs) X) := by simpa using h
    exact ⟨X,Y,h,g,(rule_swap f ⟨u.inc,finite_of_enum u.enum⟩
      ⟨v.inc,finite_of_enum v.enum⟩ o.inc (h.joins u) (g.joins v)).mp r⟩

/-- **An exchange of side formulas can pass a cut.** -/
theorem same_side (tp : LK p (A::L)) (tq : LK q (A.dual::M)) (s s' : Shuffle) :
    Same w (s.act L ++ s'.act M) (.cut A (.ex (.keep s) p) (.ex (.keep s') q))
      (.ex (beside s L.length s') (.cut A p q)) := by
  obtain ⟨i,j,xs,ys,Γ,Δ,Ω,f,u,v,o⟩ := some_frame A L M
  have hx : xs.length = L.length := Nat.succ.inj u.len
  have u' : Boundary Γ (i::s.act xs) (A::s.act L) := boundary_act u (.keep s)
  have v' : Boundary Δ (j::s'.act ys) (A.dual::s'.act M) := boundary_act v (.keep s')
  have o' := boundary_act o (beside s L.length s')
  have c : LK (.cut A p q) (L ++ M) := .cut _ trivial tp tq
  have k := fun Z : Annals Ω => read_ex (w:=w) c o (beside s L.length s') (X:=Z)
  have c' := Judges.ex (beside s L.length s') c
  rw [beside_act _ _ _ _ rfl] at c'
  rw [beside_act _ _ _ _ rfl,beside_act _ _ _ _ hx] at o'
  refine same_read o' (.cut _ trivial (.ex (.keep s) tp) (.ex (.keep s') tq)) c' fun Z => ?_
  have k := k Z
  rw [beside_act _ _ _ _ rfl,beside_act _ _ _ _ hx] at k
  rw [k,read_cut f u' v' o' (.ex (.keep s) tp),read_cut f u v o tp]
  exact exists_congr fun X => exists_congr fun Y =>
    and_congr (read_ex tp u (.keep s)) (and_congr (read_ex tq v (.keep s')) .rfl)

/-! ## A cut against a weakened formula -/

/-- If some vertex lies over the first formula, then this formula is live. -/
lemma live_head (h : Rep p (x::l)) (a : ∀ F, Shown p F → ∃ v, (F.spot v).1 = 0) :
    x.val ≠ none := by
  have d := view_drawn (positions (ctx (x::l))) (h.view (positions _))
  obtain ⟨v,z⟩ := a _ ⟨_,h,d⟩
  obtain ⟨G,d⟩ := d
  have w := d.here v
  generalize Figure.spot _ v = t at w z
  rw [show t = (0,t.2) from Prod.ext z rfl,List.map_cons,recs_zero] at w
  intro n
  cases x with
  | gap => simp [Cell.draw,Graph.empty] at w
  | hit => cases n

/-- A live formula is cut against a weakened one. The left premise is
lost. Its side formulas return blank. -/
theorem cutoff_lost (h : Rep p (x::l)) (a : x.val ≠ none) (g : Free q M) :
    Cutoff false x.ty (ctx l) M p (.wk x.ty.dual q) r ↔
      Convert (ctx l ++ M) (q.pad (ctx l)) r := by
  obtain ⟨m,rfl,k⟩ := free_row g
  have w := k.pad (ctx l)
  have c : ctx (blanks (ctx l) ++ m : Rows) = ctx l ++ ctx m := by rw [ctx_app,ctx_blanks]
  have key : (∃ k n, Calculate forest x l (gap x.ty.dual) m k n ∧ Rep r (k ++ n)) ↔
      Rep r (blanks (ctx l) ++ m) := by
    constructor
    · rintro ⟨k,n,t,e⟩
      unfold Calculate at t
      generalize rank x.ty = d at t
      cases d with
      | zero => exact t.elim
      | succ d =>
        cases t with
        | erase t =>
          cases t with
          | left => exact (a rfl).elim
          | right => exact e
        | left _ b _ => exact (b rfl).elim
        | right _ b _ => exact (b rfl).elim
    · intro e
      obtain ⟨d,c⟩ : ∃ d, rank x.ty = d+1 :=
        ⟨rank x.ty - 1,by cases x.ty <;> simp [rank]⟩
      refine ⟨_,_,?_,e⟩
      unfold Calculate
      rw [c]
      exact .erase (.right ..)
  refine (cutoff_rows h (k.wk x.ty.dual) rfl).trans (key.trans ⟨fun e => ?_,fun e => ?_⟩)
  · exact c ▸ w.equate e
  · exact w.change (c.symm ▸ e)

lemma pad_typed {u : Prop} (h : Judges u q M) (L : Seq) : Judges u (q.pad L) (L ++ M) := by
  induction L with
  | nil => exact h
  | cons A L i => exact .wk A i

lemma pad_norm (L : Seq) : Norm w (q.pad L) r ↔ ∃ s, Norm w q s ∧ r = s.pad L := by
  induction L generalizing r with
  | nil => exact ⟨fun h => ⟨r,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩
  | cons A L i =>
    constructor
    · intro h
      cases h with | wk _ h =>
      obtain ⟨s,k,e⟩ := i.mp h
      exact ⟨s,k,congrArg _ e⟩
    · rintro ⟨s,h,rfl⟩
      exact .wk A (i.mpr ⟨s,h,rfl⟩)

lemma pad_slim {u : Prop} (h : Slim u q M) (L : Seq) : Slim u (q.pad L) (L ++ M) := by
  induction L with
  | nil => exact h
  | cons A L i => exact .wk A i

lemma Norm.slim (h : Norm true p q) (t : Slim True p L) : Slim False q L := by
  obtain ⟨σ,g⟩ := some_legal t.judges
  exact ((h.program g).slim t).free (h.free t.judges)

/-- A derivation of LK*W does not collapse any further. -/
theorem neat_slim (h : Free p L) (s : w = true → Slim False p L) :
    Neat w L p q ↔ Convert L p q ∧ (w = true → Slim False q L) := by
  constructor
  · intro n
    refine ⟨?_,n.slim⟩
    cases w with
    | false => exact (neat_full h).mp n
    | true =>
      let o := boundary (Perm.nice_roots L.length) (Perm.roots_length L.length)
      have a := (neat_weak o h h).mp ⟨.refl,s⟩
      have b := (neat_weak o h (n.free h)).mp n
      exact convert_of o h (n.free h) (related_iff.mpr (a.1.unique b.1))
  · exact fun ⟨c,t⟩ => ⟨.single (.inl c),t⟩

/-- **A cut against a weakened formula returns the other premise,** if the
formula is live in every value of the first premise. Both premises may
contain cuts. In LK*W the second premise has to be a derivation of LK*W. -/
theorem same_lost (tp : LK p (A::L)) (tq : LK q M) (s : w = true → Slim True q M)
    (a : ∀ F, Value w p (A::L) F → ∃ v, (F.spot v).1 = 0) :
    Same w (L ++ M) (.cut A p (.wk A.dual q)) (q.pad L) := by
  have key {p' q' r : Code} (n : Norm w p p') (m : Norm w q q') :
      Cutoff w A L M p' (.wk A.dual q') r ↔
        Convert (L ++ M) (q'.pad L) r ∧ (w = true → Slim False r (L ++ M)) := by
    obtain ⟨l,e,h⟩ := free_row (n.free tp)
    obtain _ | ⟨x,l⟩ := l
    · cases e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have live : x.val ≠ none := live_head h fun F s => a F ((value_iff tp).mpr ⟨p',n,s⟩)
    have t : w = true → Slim False (q'.pad (ctx l)) (ctx l ++ M) := fun e => by
      subst e; exact pad_slim (m.slim (s rfl)) _
    have f := pad_typed (m.free tq) (ctx l)
    refine Iff.trans ?_ (neat_slim f t)
    rw [cutoff_neat]
    constructor
    · rintro ⟨r',k,n⟩
      have c := (cutoff_lost h live (m.free tq)).mp k
      exact n.change c.symm (.refl (n.free c.dst)) n.slim
    · exact fun n => ⟨_,(cutoff_lost h live (m.free tq)).mpr (.refl f),n⟩
  refine ⟨.cut _ trivial tp (.wk _ tq),pad_typed tq L,fun F => ?_⟩
  rw [value_iff (.cut _ trivial tp (.wk _ tq)),value_iff (pad_typed tq L)]
  constructor
  · rintro ⟨r,n,e⟩
    cases n with | cut n m k =>
    cases m with | wk _ m =>
    obtain ⟨-,rfl⟩ := List.cons.inj (typed_unique k.left (n.free tp))
    obtain ⟨-,rfl⟩ := List.cons.inj (typed_unique k.right (.wk _ (m.free tq)))
    exact ⟨_,(pad_norm _).mpr ⟨_,m,rfl⟩,e.change ((key n m).mp k).1.symm⟩
  · rintro ⟨r,n,e⟩
    obtain ⟨q',m,rfl⟩ := (pad_norm L).mp n
    obtain ⟨p',n⟩ := norm_total (w:=w) tp
    have t := pad_typed (m.free tq) L
    refine ⟨_,.cut n (.wk _ m) ((key n m).mpr ⟨.refl t,fun e => ?_⟩),e⟩
    subst e
    exact pad_slim (m.slim (s rfl)) L

/-! ## Equations with holes -/

/-- **An equation between two contexts.** If it holds for every cut-free
proof in the hole, it holds for every derivation in the hole. -/
theorem uniform {D : Code → Code} (c : Nest N L C) (d : Nest N L D)
    (h : ∀ q, Free q N → Same w L (C q) (D q)) (t : LK p N) : Same w L (C p) (D p) := by
  refine ⟨c.typed t,d.typed t,fun F => ?_⟩
  rw [through c t,through d t]
  exact exists_congr fun q => and_congr_right fun n => (h q (n.free t)).all F

variable {ι : Type}

/-- An expression with holes. Every hole occurs exactly once, in a typed
context, and has its own sequent. -/
def Linear [DecidableEq ι] (N : ι → Seq) (L : Seq) (C : (ι → Code) → Code) : Prop :=
  ∀ ρ : ι → Code, (∀ i, LK (ρ i) (N i)) → ∀ i, Nest (N i) L fun p => C (Function.update ρ i p)

/-- **Ordinary equations hold for derivations with cuts.** Two expressions
have the same holes, and every hole occurs once in each of them. If they
agree for all cut-free proofs in the holes, they agree for all
derivations in the holes, in full LK and in LK*W. -/
theorem schema [DecidableEq ι] [Fintype ι] {N : ι → Seq} {C D : (ι → Code) → Code}
    (c : Linear N L C) (d : Linear N L D)
    (h : ∀ ρ, (∀ i, Free (ρ i) (N i)) → Same w L (C ρ) (D ρ)) {ρ : ι → Code}
    (t : ∀ i, LK (ρ i) (N i)) : Same w L (C ρ) (D ρ) := by
  have key : ∀ (S : Finset ι) (ρ : ι → Code), (∀ i, LK (ρ i) (N i)) →
      (∀ i, i ∉ S → Free (ρ i) (N i)) → Same w L (C ρ) (D ρ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun ρ _ f => h ρ fun i => f i (Finset.notMem_empty i)
    | @insert i S _ ih =>
      intro ρ t f
      have k := uniform (c ρ t i) (d ρ t i) (fun q g => ih (Function.update ρ i q) ?_ ?_) (t i)
      · simpa only [Function.update_eq_self] using k
      · intro j
        by_cases a : j = i
        · subst a; rw [Function.update_self]; exact g.admitCuts
        · rw [Function.update_of_ne a]; exact t j
      · intro j m
        by_cases a : j = i
        · subst a; rw [Function.update_self]; exact g
        · rw [Function.update_of_ne a]
          exact f j fun n => (Finset.mem_insert.mp n).elim a m
  exact key Finset.univ ρ t fun i m => (m (Finset.mem_univ i)).elim

/-- As an example, the two premises of a Mix can be exchanged. They may
contain cuts. -/
theorem same_mix (tp : LK p L) (tq : LK q M) : Same w (L ++ M) (.mix L.length p q)
    (.ex (.roll M.length L.length) (.mix M.length q p)) := by
  have free {p q : Code} (h : Free p L) (g : Free q M) : Convert (L ++ M) (.mix L.length p q)
      (.ex (.roll M.length L.length) (.mix M.length q p)) := by
    obtain ⟨l,rfl,a⟩ := free_row h
    obtain ⟨m,rfl,b⟩ := free_row g
    have a := a.rename inj_even
    have b := b.rename inj_odd
    have u := a.mix b (apart l m)
    have v := (b.mix a (apart l m).symm).ex (.roll (tag odd m).length (tag even l).length)
    rw [Shuffle.roll_two] at v
    simpa using u.equate v
  have linear : ∀ ρ : Bool → Code, (∀ b, LK (ρ b) (cond b M L)) →
      LK (ρ false) L ∧ LK (ρ true) M := fun ρ t => ⟨t false,t true⟩
  refine schema (N:=fun b : Bool => cond b M L)
    (C:=fun ρ => .mix L.length (ρ false) (ρ true))
    (D:=fun ρ => .ex (.roll M.length L.length) (.mix M.length (ρ true) (ρ false)))
    (ρ:=fun b => cond b q p) ?_ ?_ (fun ρ t => .convert (free (t false) (t true)))
    (by rintro (_|_); exacts [tp,tq])
  · rintro ρ t (_|_)
    · exact .one (.mixL (linear ρ t).2)
    · exact .one (.mixR (linear ρ t).1)
  · rintro ρ t (_|_)
    · have c := (Nest.one (N:=L) (.mixR (linear ρ t).2)).snoc
        (.ex (.roll M.length L.length))
      rwa [Shuffle.roll_two] at c
    · have c := (Nest.one (N:=M) (.mixL (linear ρ t).1)).snoc
        (.ex (.roll M.length L.length))
      rwa [Shuffle.roll_two] at c

/-! ## The equations -/

/-- The five laws. -/
inductive Law (w : Bool) : Seq → Code → Code → Prop
  | plain {L : Seq} {p q : Code} : Convert L p q → Law w L p q
  | schema {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → Seq} {L : Seq}
      {C D : (ι → Code) → Code} {ρ : ι → Code} : Linear N L C → Linear N L D →
      (∀ τ, (∀ i, Free (τ i) (N i)) → Convert L (C τ) (D τ)) → (∀ i, LK (ρ i) (N i)) →
      Law w L (C ρ) (D ρ)
  | turn {A : Formula} {L M : Seq} {p q : Code} : LK p (A::L) → LK q (A.dual::M) →
      Law w (L ++ M) (.cut A p q) (.ex (.roll M.length L.length) (.cut A.dual q p))
  | side {A : Formula} {L M : Seq} {p q : Code} (s t : Shuffle) :
      LK p (A::L) → LK q (A.dual::M) →
      Law w (s.act L ++ t.act M) (.cut A (.ex (.keep s) p) (.ex (.keep t) q))
        (.ex (beside s L.length t) (.cut A p q))
  | lost {A : Formula} {L M : Seq} {p q : Code} : LK p (A::L) → LK q M →
      (w = true → Slim True q M) →
      (∀ F, Value w p (A::L) F → ∃ v, (F.spot v).1 = 0) →
      Law w (L ++ M) (.cut A p (.wk A.dual q)) (q.pad L)

theorem Law.same (h : Law w L p q) : Same w L p q := by
  cases h with
  | plain h => exact .convert h
  | schema c d h t => exact Derivation.schema c d (fun τ g => .convert (h τ g)) t
  | turn tp tq => exact same_turn tp tq
  | side s s' tp tq => exact same_side tp tq s s'
  | lost tp tq s a => exact same_lost tp tq s a

/-- One law at any place of a derivation, in one of its two directions. -/
inductive Laws (w : Bool) (L : Seq) : Code → Code → Prop
  | use {N : Seq} {C : Code → Code} {p q : Code} :
      Nest N L C → Law w N p q → Laws w L (C p) (C q)
  | back {N : Seq} {C : Code → Code} {p q : Code} :
      Nest N L C → Law w N q p → Laws w L (C p) (C q)

/-- **Soundness of the laws.** Derivations that are connected by the laws
have the same graph results, and the same cut-free results of all runs. -/
theorem laws_sound (t : LK p L) (h : Relation.ReflTransGen (Laws w L) p q) : Same w L p q := by
  induction h with
  | refl => exact .refl t
  | tail _ e i =>
    cases e with
    | use c h => exact i.trans (h.same.nest c)
    | back c h => exact i.trans (h.same.symm.nest c)

/-- The equations of `equations_sound` are among the laws. -/
theorem Equation.laws (h : Equation L p q) : Laws w L p q := by
  cases h with | «local» c h => exact .use c (.plain h)

/-! ## A Mix cannot leave a premise -/

namespace Mixing

/-- The first premise mixes the axiom that contains the cut formula with a
second axiom. The cut formula of the other premise is weakened. -/
def inside : Code := .cut (lit 0 false) (.mix 2 (.ax 0) (.ax 1)) (.wk (lit 0 true) (.ax 2))

/-- The same derivation after the Mix has moved below the cut. -/
def outside : Code := .ex (.keep (.roll 2 2))
  (.mix 3 (.cut (lit 0 false) (.ax 0) (.wk (lit 0 true) (.ax 2))) (.ax 1))

def target : Seq := [lit 0 true,lit 1 false,lit 1 true,lit 2 false,lit 2 true]

lemma value_ax (a : ℕ) : Value w (.ax a) [lit a false,lit a true] F ↔ F.Iso .link :=
  (value_free (.ax a)).trans
    ⟨fun h => h.unique (shown_ax a),fun h => (shown_ax a).map h.symm⟩

lemma live_ax (h : Value w (.ax 0) [lit 0 false,lit 0 true] F) : ∃ v, (F.spot v).1 = 0 := by
  obtain ⟨d,_,_,k⟩ := ((value_ax 0).mp h).symm
  exact ⟨d false,congrArg Prod.fst (k false)⟩

/-- With the Mix inside, the cut discards both axioms of the premise. -/
theorem same_inside : Same w target inside (.pad [lit 0 true,lit 1 false,lit 1 true] (.ax 2)) := by
  refine same_lost (.mix (l:=[lit 0 false,lit 0 true]) (.ax 0) (.ax 1)) (.ax 2)
    (fun _ => .ax 2) fun F h => ?_
  obtain ⟨G,H,g,_,e,_,_,c⟩ := (value_mix (L:=[lit 0 false,lit 0 true]) (.ax 0)).mp h
  obtain ⟨v,z⟩ := live_ax g
  exact ⟨e (.inl v),(congrArg Prod.fst (c (.inl v))).trans z⟩

lemma target_roll : (Shuffle.keep (.roll 2 2)).act
    [lit 0 true,lit 2 false,lit 2 true,lit 1 false,lit 1 true] = target :=
  congrArg (List.cons _) (Shuffle.roll_two [lit 2 false,lit 2 true] [lit 1 false,lit 1 true])

/-- With the Mix outside, the cut discards one axiom only. -/
theorem same_outside : Same w target outside (.ex (.keep (.roll 2 2))
    (.mix 3 (.pad [lit 0 true] (.ax 2)) (.ax 1))) :=
  target_roll ▸ ((same_lost (A:=lit 0 false) (.ax 0) (.ax 2) (fun _ => .ax 2)
    fun _ => live_ax).nest
    (.snoc .nil (.mixL (L:=[lit 0 true,lit 2 false,lit 2 true]) (.ax 1)))).nest
    (.snoc .nil (.ex (.keep (.roll 2 2))))

/-- One link is left inside. -/
theorem count_inside (h : Value w inside target F) : Nat.card F.V = 2 := by
  have h := (value_free (pad_typed (.ax 2) _)).mp ((same_inside.all F).mp h)
  obtain ⟨e,_⟩ := h.unique ((((shown_ax 2).wk _).wk _).wk _)
  refine (Nat.card_congr e).trans ?_
  change Nat.card Bool = 2
  simp

/-- Two links are left outside. -/
theorem count_outside (h : Value w outside target F) : Nat.card F.V = 4 := by
  have t : Free (.pad [lit 0 true] (.ax 2)) [lit 0 true,lit 2 false,lit 2 true] := .wk _ (.ax 2)
  have w : Free (.mix 3 (.pad [lit 0 true] (.ax 2)) (.ax 1))
    [lit 0 true,lit 2 false,lit 2 true,lit 1 false,lit 1 true] := .mix t (.ax 1)
  have h := (value_free (.ex (.keep (.roll 2 2)) w)).mp
    (target_roll.symm ▸ (same_outside.all F).mp h)
  have k := ((((shown_ax 2).wk (lit 0 true)).mix (shown_ax 1) t).ex w (.keep (.roll 2 2)))
  obtain ⟨e,_⟩ := h.unique k
  refine (Nat.card_congr e).trans ?_
  change Nat.card (Bool ⊕ Bool) = 4
  simp

/-- **Moving a Mix out of a premise is not an equation of proofs.** The two
derivations do not even have one common result. -/
theorem no_common : ¬ (Value w inside target F ∧ Value w outside target F) := by
  rintro ⟨h,g⟩
  exact absurd ((count_inside h).symm.trans (count_outside g)) (by decide)

theorem not_same : ¬ Same w target inside outside := by
  intro h
  obtain ⟨F,v⟩ := value_total h.src
  exact no_common ⟨v,(h.all F).mp v⟩

end Mixing

/-! ## A rule for ∧ cannot leave a premise of a cut -/

namespace Joining
open Mixing (live_ax)

/-- One axiom link supplies the second conjunct. The other link is not
connected to it. -/
def other : Code := .mix 2 (.ax 1) (.ax 3)

/-- The first premise contains the rule for ∧. The cut formula of the other
premise is weakened. -/
def inside : Code := .cut (lit 0 false)
  (.ex .swap (.tensor 1 (.ex .swap (.ax 0)) other)) (.wk (lit 0 true) (.ax 2))

/-- The same derivation after the rule for ∧ has moved below the cut. -/
def outside : Code := .ex (.keep (.roll 2 3))
  (.tensor 2 (.cut (lit 0 false) (.ax 0) (.wk (lit 0 true) (.ax 2))) other)

def side : Seq := [lit 1 true,lit 3 false,lit 3 true]
def target : Seq := conj (lit 0 true) (lit 1 false)::(side ++ [lit 2 false,lit 2 true])

lemma other_free : Free other (lit 1 false::side) :=
  .mix (l:=[lit 1 false,lit 1 true]) (.ax 1) (.ax 3)

lemma other_shown : Shown other (Figure.link.mix 2 .link) := (shown_ax 1).mix (shown_ax 3) (.ax 1)

/-- With the rule inside, the cut discards everything in this premise. -/
theorem same_inside : Same w target inside
    (.pad (conj (lit 0 true) (lit 1 false)::side) (.ax 2)) := by
  have a : Free (.ex .swap (.ax 0)) [lit 0 true,lit 0 false] := .ex .swap (.ax 0)
  have b : Free (.tensor 1 (.ex .swap (.ax 0)) other)
    (conj (lit 0 true) (lit 1 false)::([lit 0 false] ++ side)) := .tensor a other_free
  have t : Free (.ex .swap (.tensor 1 (.ex .swap (.ax 0)) other))
    (lit 0 false::conj (lit 0 true) (lit 1 false)::side) := .ex .swap b
  refine same_lost t.admitCuts (.ax 2) (fun _ => .ax 2) fun F h => ?_
  have s := (shown_ax 0).ex (.ax 0) .swap
  have w := s.whole other_shown a other_free ⟨true,rfl⟩ ⟨.inl false,rfl⟩
  obtain ⟨c,_,_,k⟩ := (Figure.core_all w).symm
  obtain ⟨d,_,_,j⟩ := ((s.tensor other_shown a other_free).ex b .swap).unique ((value_free t).mp h)
  exact ⟨d (c (.inl false)),(congrArg Prod.fst (j _)).trans
    (congrArg (fun z => (moved .swap 5 z).1) (k (.inl false)))⟩

lemma target_roll : (Shuffle.keep (.roll 2 3)).act
    (conj (lit 0 true) (lit 1 false)::([lit 2 false,lit 2 true] ++ side)) = target :=
  congrArg (List.cons _) (Shuffle.roll_two [lit 2 false,lit 2 true] side)

/-- With the rule outside, the cut discards one axiom only. -/
theorem same_outside : Same w target outside (.ex (.keep (.roll 2 3))
    (.tensor 2 (.pad [lit 0 true] (.ax 2)) other)) :=
  target_roll ▸ ((same_lost (A:=lit 0 false) (.ax 0) (.ax 2) (fun _ => .ax 2)
    fun _ => live_ax).nest
    (.snoc .nil (.tensorL (L:=[lit 2 false,lit 2 true]) other_free.admitCuts))).nest
    (.snoc .nil (.ex (.keep (.roll 2 3))))

/-- No vertex over the side formula `¬3` is left inside. -/
theorem none_inside (h : Value w inside target F) (v : F.V) : (F.spot v).1 ≠ 2 := by
  have h := (value_free (pad_typed (.ax 2) _)).mp ((same_inside.all F).mp h)
  obtain ⟨e,_,_,k⟩ := h.unique (((((shown_ax 2).wk _).wk _).wk _).wk _)
  rw [← k v]
  generalize e v = b
  cases b <;> exact (by decide)

/-- The two proofs joined at the conjunction, before any deletion. -/
def joined : Figure ℕ := (Figure.link.move (shift 1)).fuse 2 (Figure.link.mix 2 .link)

/-- Everything but the link that ends in the conjunction. -/
def rest : Set joined.V := {u | ∀ v : Bool, u ≠ (Sum.inr (Sum.inl v) : Bool ⊕ (Bool ⊕ Bool))}

/-- These vertices lie over literals, so nothing has to be lifted there. -/
lemma unhurt : Figure.Lifts
    (conj (lit 0 true) (lit 1 false)::([lit 2 false,lit 2 true] ++ side)) joined rest := by
  constructor
  · rintro (u|u|u) m (v|v|v) s
    all_goals first
      | exact (s : False).elim
      | exact (m _ rfl).elim
      | exact fun _ e => by cases e
  · rintro (u|u|u) m t ⟨_,_,h,_,_,_,_,z⟩
    · cases u <;> cases h <;> exact (z.ne rfl).elim
    · exact (m _ rfl).elim
    · cases u <;> cases h <;> exact (z.ne rfl).elim

/-- One is left outside. The conjunction loses its vertices, but the link
over `¬3` and `3` is not affected. -/
theorem some_outside (h : Value w outside target F) : ∃ v, (F.spot v).1 = 2 := by
  have t : Free (.pad [lit 0 true] (.ax 2)) [lit 0 true,lit 2 false,lit 2 true] := .wk _ (.ax 2)
  have w : Free (.tensor 2 (.pad [lit 0 true] (.ax 2)) other)
    (conj (lit 0 true) (lit 1 false)::([lit 2 false,lit 2 true] ++ side)) := .tensor t other_free
  have h := (value_free (.ex (.keep (.roll 2 3)) w)).mp
    (target_roll.symm ▸ (same_outside.all F).mp h)
  obtain ⟨e,_,_,k⟩ := ((((shown_ax 2).wk (lit 0 true)).tensor other_shown t other_free).ex w
    (.keep (.roll 2 3))).unique h
  let u : joined.V := .inr (.inr false)
  have n : u ∈ rest := fun _ e => by cases Sum.inr.inj e
  have m := Figure.safe_greatest unhurt n
  obtain ⟨j,x,y⟩ := act_get (.keep (.roll 2 3))
    (conj (lit 0 true) (lit 1 false)::([lit 2 false,lit 2 true] ++ side)) (k:=2) (a:=lit 3 false)
    (by rw [target_roll]; rfl)
  have z : j = 4 := by
    match j,x with
    | 4,_ => rfl
    | 0,x | 1,x | 2,x | 3,x | 5,x => cases x
    | _+6,x => cases x
  subst z
  exact ⟨e ⟨u,m⟩,(congrArg Prod.fst (k ⟨u,m⟩)).trans y⟩

/-- **Moving a rule for ∧ out of a premise is not an equation of proofs.**
The two derivations have no common result, in full LK and in LK*W. -/
theorem no_common : ¬ (Value w inside target F ∧ Value w outside target F) := by
  rintro ⟨h,g⟩
  obtain ⟨v,e⟩ := some_outside g
  exact none_inside h v e

theorem not_same : ¬ Same w target inside outside := by
  intro h
  obtain ⟨F,v⟩ := value_total h.src
  exact no_common ⟨v,(h.all F).mp v⟩

end Joining

end PWS.LKStar.Units.Structural.Derivation
