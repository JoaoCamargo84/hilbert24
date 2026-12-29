import ProofsWithoutSyntax.LKStarG13SideKinds
import ProofsWithoutSyntax.LKStarDerivationUnitLaws

/-!
# F1 · Side rules of a premise pass a cut, with units

`LKStarG12Side` for derivations with ⊤ and ⊥, in full LK. `transfer` carries a side move of the rows to
the cut-free results of a phase, in both directions. `uniform` then allows cuts in the premises.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Pass

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Compound.Side
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Derivation hiding Law
open PWS.LKStar.Gentzen (Shuffle)

variable {T : Rows → Rows → Prop} {σ τ : Plan} {l l' m m' k n : Rows} {x y : Slot}
  {A B C : Formula} {L M N Γ : Seq} {p q r p' q' : Code} {E : Code → Code}

def Piece.flip : Piece → Piece | .keep B => .keep B | .block Γ Δ => .block Δ Γ

lemma flip (h : Pt T σ l l') : Pt (Inv T) (σ.map Piece.flip) l' l := by
  induction h with
  | nil => exact .nil
  | keep a _ i => exact .keep a i
  | block t a b _ i => exact .block (T:=Inv T) t b a i

lemma flip_flip (σ : Plan) : (σ.map Piece.flip).map Piece.flip = σ := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id σ]
  exact List.map_congr_left fun s _ => by cases s <;> rfl

/-- A relation that passes the calculation in both directions. -/
structure Two (T : Rows → Rows → Prop) : Prop where
  law : Law T
  law' : Law (Inv T)
  moves : Moves T
  moves' : Moves (Inv T)

theorem transfer (W : Two T) (hp : Rep p (x::l)) (hq : Rep q (y::m)) (hp' : Rep p' (x::l'))
    (hq' : Rep q' (y::m')) (a : Pt T σ l l') (b : Pt T τ m m') (e : y.ty = x.ty.dual)
    (hE : ∀ k n k' n' r, Pt T σ k k' → Pt T τ n n' → Rep r (k ++ n) → Rep (E r) (k' ++ n')) :
    Cutoff false x.ty (ctx l') (ctx m') p' q' r ↔
      ∃ s, Cutoff false x.ty (ctx l) (ctx m) p q s ∧ Convert (ctx l' ++ ctx m') (E s) r := by
  rw [cutoff_rows hp' hq' e]
  constructor
  · rintro ⟨k',n',h,j⟩
    obtain ⟨k,n,hk,hn,h'⟩ := W.moves'.calculate W.law' h e (flip a) (flip b)
    have hk := flip hk
    have hn := flip hn
    rw [flip_flip] at hk hn
    obtain ⟨t₁,t₂,s⟩ := calculate_safe h' e hp.sound hq.sound
    obtain ⟨s',c⟩ := factor_code s.factor
    have c := c.rep s
    have z := (hE _ _ _ _ _ hk hn c).equate j
    rw [ctx_app,hk.types.2,hn.types.2,← a.types.2,← b.types.2] at z
    exact ⟨s',(cutoff_rows hp hq e).mpr ⟨k,n,h',c⟩,z⟩
  · rintro ⟨s,h,z⟩
    obtain ⟨k,n,h,j⟩ := (cutoff_rows hp hq e).mp h
    obtain ⟨k',n',hk,hn,h'⟩ := W.moves.calculate W.law h e a b
    refine ⟨k',n',h',(hE _ _ _ _ _ hk hn j).change ?_⟩
    rwa [ctx_app,hk.types.2,hn.types.2,← a.types.2,← b.types.2]

lemma norm_cut (hp : Free p (A::L)) (hq : Free q (A.dual::M)) :
    Norm false (.cut A p q) r ↔ Cutoff false A L M p q r := by
  constructor
  · intro h
    cases h with | cut a b c =>
    rw [a.idle hp.zero,b.idle hq.zero] at c
    obtain ⟨-,rfl⟩ := List.cons.inj (typed_unique c.left hp)
    obtain ⟨-,rfl⟩ := List.cons.inj (typed_unique c.right hq)
    exact c
  · exact fun c => .cut (.same hp.zero) (.same hq.zero) c

/-- A context of one-premise rules acts on the results. -/
def Plain (E : Code → Code) : Prop := ∀ p r, Norm false (E p) r ↔ ∃ s, Norm false p s ∧ r = E s

lemma plain_id : Plain id := fun p r => ⟨fun h => ⟨r,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩
lemma Plain.ex (h : Plain E) (s : Shuffle) : Plain (fun p => .ex s (E p)) := fun p r => by
  constructor
  · intro g; cases g with | ex _ g => obtain ⟨t,a,rfl⟩ := (h _ _).mp g; exact ⟨t,a,rfl⟩
  · rintro ⟨t,a,rfl⟩; exact .ex s ((h _ _).mpr ⟨t,a,rfl⟩)
lemma Plain.wk (h : Plain E) (B : Formula) : Plain (fun p => .wk B (E p)) := fun p r => by
  constructor
  · intro g; cases g with | wk _ g => obtain ⟨t,a,rfl⟩ := (h _ _).mp g; exact ⟨t,a,rfl⟩
  · rintro ⟨t,a,rfl⟩; exact .wk B ((h _ _).mpr ⟨t,a,rfl⟩)
lemma Plain.ctr (h : Plain E) : Plain (fun p => .ctr (E p)) := fun p r => by
  constructor
  · intro g; cases g with | ctr g => obtain ⟨t,a,rfl⟩ := (h _ _).mp g; exact ⟨t,a,rfl⟩
  · rintro ⟨t,a,rfl⟩; exact .ctr ((h _ _).mpr ⟨t,a,rfl⟩)
lemma Plain.par (h : Plain E) : Plain (fun p => .par (E p)) := fun p r => by
  constructor
  · intro g; cases g with | par g => obtain ⟨t,a,rfl⟩ := (h _ _).mp g; exact ⟨t,a,rfl⟩
  · rintro ⟨t,a,rfl⟩; exact .par ((h _ _).mpr ⟨t,a,rfl⟩)

/-- For cut-free premises an equation of phases is an equation of derivations. -/
theorem same_of (hp : Free p (A::L)) (hq : Free q (A.dual::M)) {L' M' : Seq}
    (hp' : Free p' (A::L')) (hq' : Free q' (A.dual::M')) (he : Plain E)
    (t : LK (E (.cut A p q)) (L' ++ M'))
    (h : ∀ r, Cutoff false A L' M' p' q' r ↔ ∃ s, Cutoff false A L M p q s ∧ Convert (L' ++ M') (E s) r) :
    Same false (L' ++ M') (.cut A p' q') (E (.cut A p q)) := by
  have c : LK (.cut A p' q') (L' ++ M') := .cut _ trivial hp'.admitCuts hq'.admitCuts
  refine ⟨c,t,fun F => ?_⟩
  rw [value_iff c,value_iff t]
  constructor
  · rintro ⟨r,n,e⟩
    obtain ⟨s,k,z⟩ := (h r).mp ((norm_cut hp' hq').mp n)
    exact ⟨_,(he _ _).mpr ⟨s,(norm_cut hp hq).mpr k,rfl⟩,e.change z.symm⟩
  · rintro ⟨r,n,e⟩
    obtain ⟨s,k,rfl⟩ := (he _ _).mp n
    have k := (norm_cut hp hq).mp k
    have g : Free (E s) (L' ++ M') := ((he _ _).mpr ⟨s,(norm_cut hp hq).mpr k,rfl⟩ : Norm false _ _).free t
    exact ⟨_,(norm_cut hp' hq').mpr ((h _).mpr ⟨s,k,.refl g⟩),e⟩

/-! ## The three rules -/

theorem wk_two : Two WkT := ⟨wk_law,wk_inv_law,.inr wk_gather,.inl wk_reverse⟩
theorem add_two : Two AddT := ⟨add_law,add_inv_law,.inr add_gather,.inl add_reverse⟩
theorem par_two : Two ParT := ⟨par_law,par_inv_law,.inr par_gather,.inl par_reverse⟩

/-- The rows of a cut-free derivation of a nonempty sequent. -/
lemma row_cons (h : Free p (A::L)) : ∃ x l, Rep p (x::l) ∧ x.ty = A ∧ ctx l = L := by
  obtain ⟨l,e,k⟩ := free_row h
  obtain _|⟨x,l⟩ := l
  · cases e
  · obtain ⟨rfl,rfl⟩ := List.cons.inj e; exact ⟨x,l,k,rfl,rfl⟩

lemma ctx_split (h : ctx l = A::L) : ∃ x k, l = x::k ∧ x.ty = A ∧ ctx k = L := by
  obtain _|⟨x,l⟩ := l
  · cases h
  · obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact ⟨x,l,rfl,rfl,rfl⟩

/-- A rule with two premise formulas `g`, its relation T, and the row it writes. -/
structure Fits2 (T : Rows → Rows → Prop) (g : Code → Code) (B C D : Formula) : Prop where
  two : Two T
  plain : ∀ {E}, Plain E → Plain fun p => g (E p)
  shell : ∀ L, Gentzen.Shell (B::C::L) (D::L) g
  typed : ∀ {u L p}, Gentzen.Judges u p (B::C::L) → Gentzen.Judges u (g p) (D::L)
  row : ∀ {a b l p}, Rep p (a::b::l) → a.ty = B → b.ty = C → ∃ c, Rep (g p) (c::l) ∧ T [a,b] [c] ∧ c.ty = D
  back : ∀ {xs zs l p}, T xs zs → ctx xs = [B,C] → Rep p (xs ++ l) → Rep (g p) (zs ++ l)

variable {g : Code → Code} {D : Formula}

lemma act_front {α : Type} (x : α) (a b : α) (l : List α) : (Shuffle.roll 1 2).act (x::a::b::l) = a::b::x::l :=
  Shuffle.roll_append [x] [a,b] l

theorem left_free (V : Fits2 T g B C D) (hp : Free p (A::B::C::L)) (hq : Free q (A.dual::M)) :
    Same false (D::(L ++ M)) (.cut A (.ex .swap (g (.ex (.roll 1 2) p))) q) (g (.cut A p q)) := by
  obtain ⟨x,l,hx,rfl,el⟩ := row_cons hp
  obtain ⟨a,l,rfl,ea,el⟩ := ctx_split el
  obtain ⟨b,l,rfl,eb,rfl⟩ := ctx_split el
  obtain ⟨y,m,hy,e,rfl⟩ := row_cons hq
  have h₁ := hx.ex (.roll 1 2)
  rw [act_front] at h₁
  obtain ⟨c,h₂,t,ec⟩ := V.row h₁ ea eb
  have h₃ : Rep _ (x::c::l) := h₂.ex .swap
  have hp' := h₃.free
  simp only [ctx_cons,ec] at hp'
  have pt : Pt T (.block [B,C] [D]::keeps (ctx l)) (a::b::l) (c::l) :=
    .block t (by simp [ea,eb]) (by simp [ec]) (.refl l)
  refine same_of (E:=g) (L':=D::ctx l) hp hq hp' hq (V.plain plain_id)
    (V.typed (L:=ctx l ++ ctx m) (.cut _ trivial hp.admitCuts hq.admitCuts)) fun r => ?_
  have key := transfer (E:=g) (r:=r) V.two hx hy h₃ hy pt (.refl m) e ?_
  · simpa only [ctx_cons,ea,eb,ec] using key
  · intro k n k' n' s hk hn j
    cases hn.same_one
    cases hk with | block t a b hk =>
    cases hk.same_one
    rw [List.append_assoc] at j ⊢
    exact V.back t a j

theorem right_free (V : Fits2 T g B C D) (hp : Free p (A::L)) (hq : Free q (A.dual::B::C::M)) :
    Same false (L ++ D::M) (.cut A p (.ex .swap (g (.ex (.roll 1 2) q))))
      (.ex (.roll 1 L.length) (g (.ex (.roll L.length 2) (.cut A p q)))) := by
  obtain ⟨x,l,hx,rfl,rfl⟩ := row_cons hp
  obtain ⟨y,m,hy,e,em⟩ := row_cons hq
  obtain ⟨a,m,rfl,ea,em⟩ := ctx_split em
  obtain ⟨b,m,rfl,eb,rfl⟩ := ctx_split em
  have h₁ := hy.ex (.roll 1 2)
  rw [act_front] at h₁
  obtain ⟨c,h₂,t,ec⟩ := V.row h₁ ea eb
  have h₃ : Rep _ (y::c::m) := h₂.ex .swap
  have hq' := h₃.free
  simp only [ctx_cons,ec,e] at hq'
  have pt : Pt T (.block [B,C] [D]::keeps (ctx m)) (a::b::m) (c::m) :=
    .block t (by simp [ea,eb]) (by simp [ec]) (.refl m)
  have ty : LK (.ex (.roll 1 (ctx l).length) (g (.ex (.roll (ctx l).length 2) (.cut x.ty p q))))
      (ctx l ++ D::ctx m) := by
    have h : LK _ _ := .cut _ trivial hp.admitCuts hq.admitCuts
    have h := Gentzen.Judges.ex (.roll (ctx l).length 2) h
    rw [show ctx l ++ B::C::ctx m = ctx l ++ [B,C] ++ ctx m by simp,
      show (Shuffle.roll (ctx l).length 2).act (ctx l ++ [B,C] ++ ctx m) = _ from
        Shuffle.roll_append (ctx l) [B,C] (ctx m)] at h
    have h := Gentzen.Judges.ex (.roll 1 (ctx l).length) (V.typed (L:=ctx l ++ ctx m) (by simpa using h))
    rw [show D::(ctx l ++ ctx m) = [D] ++ ctx l ++ ctx m by simp,
      show (Shuffle.roll 1 (ctx l).length).act ([D] ++ ctx l ++ ctx m) = _ from
        Shuffle.roll_append [D] (ctx l) (ctx m)] at h
    simpa using h
  refine same_of (E:=fun r => .ex (.roll 1 (ctx l).length) (g (.ex (.roll (ctx l).length 2) r)))
    (M':=D::ctx m) hp hq hp hq' ((V.plain (plain_id.ex _)).ex _) ty fun r => ?_
  have key := transfer (r:=r)
    (E:=fun r => .ex (.roll 1 (ctx l).length) (g (.ex (.roll (ctx l).length 2) r)))
    V.two hx hy hx h₃ (.refl l) pt e ?_
  · simpa only [ctx_cons,ea,eb,ec] using key
  · intro k n k' n' s hk hn j
    have len : (ctx l).length = k.length := by
      rw [← Side.ctx_len k,hk.types.1,dom_keeps]
    cases hk.same_one
    cases hn with | @block _ _ xs zs _ n n' t ex ez hn =>
    cases hn.same_one
    rw [len]
    have lx : xs.length = 2 := by rw [← Side.ctx_len xs,ex]; rfl
    have lz : zs.length = 1 := by rw [← Side.ctx_len zs,ez]; rfl
    have j₁ := j.ex (.roll k.length 2)
    rw [← List.append_assoc,← lx,Shuffle.roll_append,List.append_assoc] at j₁
    have j₂ := (V.back t ex j₁).ex (.roll 1 k.length)
    rw [← List.append_assoc,← lz,Shuffle.roll_append,List.append_assoc] at j₂
    simpa only [lx,lz] using j₂

theorem ctr_fits (B : Formula) : Fits2 AddT Code.ctr B B B where
  two := add_two
  plain := fun h => h.ctr
  shell := fun _ => .ctr
  typed := fun h => .ctr h
  row := by
    intro a b l p h ha hb
    obtain ⟨c,hc⟩ := AddCell.exists (ha.trans hb.symm)
    exact ⟨c,h.ctr hc,.mk hc,hc.types.2.trans ha⟩
  back := by rintro _ _ l p ⟨h⟩ - r; exact r.ctr h

theorem par_fits (B C : Formula) : Fits2 ParT Code.par B C (disj B C) where
  two := par_two
  plain := fun h => h.par
  shell := fun _ => .par
  typed := fun h => .par h
  row := by
    intro a b l p h ha hb
    exact ⟨Compound.par a b,h.par,ParT.mk a b,by rw [par_ty,ha,hb]⟩
  back := by rintro _ _ l p ⟨x,y⟩ - r; exact r.par

/-! ## Weakening -/

theorem wk_left_free (hp : Free p (A::L)) (hq : Free q (A.dual::M)) :
    Same false (B::(L ++ M)) (.cut A (.ex .swap (.wk B p)) q) (.wk B (.cut A p q)) := by
  obtain ⟨x,l,hx,rfl,rfl⟩ := row_cons hp
  obtain ⟨y,m,hy,e,rfl⟩ := row_cons hq
  have h₃ : Rep _ (x::gap B::l) := (hx.wk B).ex .swap
  refine same_of (E:=Code.wk B) (L':=B::ctx l) hp hq h₃.free hq (plain_id.wk B)
    (.wk B (.cut _ trivial hp.admitCuts hq.admitCuts)) fun r => ?_
  refine transfer (E:=Code.wk B) (r:=r) wk_two hx hy h₃ hy
    (σ:=.block [] [B]::keeps (ctx l)) (.block (WkT.mk B) rfl rfl (.refl l)) (.refl m) e ?_
  intro k n k' n' s hk hn j
  cases hn.same_one
  cases hk with | @block _ _ _ _ _ k k' t a b hk =>
  cases hk.same_one
  cases t
  obtain rfl := (List.cons.inj b).1
  exact j.wk _

theorem wk_right_free (hp : Free p (A::L)) (hq : Free q (A.dual::M)) :
    Same false (L ++ B::M) (.cut A p (.ex .swap (.wk B q)))
      (.ex (.roll 1 L.length) (.wk B (.cut A p q))) := by
  obtain ⟨x,l,hx,rfl,rfl⟩ := row_cons hp
  obtain ⟨y,m,hy,e,rfl⟩ := row_cons hq
  have h₃ : Rep _ (y::gap B::m) := (hy.wk B).ex .swap
  have hq' := h₃.free
  simp only [ctx_cons,e] at hq'
  have ty : LK (.ex (.roll 1 (ctx l).length) (.wk B (.cut x.ty p q))) (ctx l ++ B::ctx m) := by
    have h : LK (.cut x.ty p q) (ctx l ++ ctx m) := .cut _ trivial hp.admitCuts hq.admitCuts
    have h := Gentzen.Judges.ex (.roll 1 (ctx l).length) (h.wk B)
    rw [show B::(ctx l ++ ctx m) = [B] ++ ctx l ++ ctx m by simp,
      show (Shuffle.roll 1 (ctx l).length).act ([B] ++ ctx l ++ ctx m) = _ from
        Shuffle.roll_append [B] (ctx l) (ctx m)] at h
    simpa using h
  refine same_of (E:=fun r => .ex (.roll 1 (ctx l).length) (.wk B r))
    (M':=B::ctx m) hp hq hp hq' ((plain_id.wk B).ex _) ty fun r => ?_
  refine transfer (r:=r) (E:=fun r => .ex (.roll 1 (ctx l).length) (.wk B r))
    wk_two hx hy hx h₃ (.refl l) (τ:=.block [] [B]::keeps (ctx m))
    (.block (WkT.mk B) rfl rfl (.refl m)) e ?_
  intro k n k' n' s hk hn j
  have len : (ctx l).length = k.length := by
    rw [← Side.ctx_len k,hk.types.1,dom_keeps]
  cases hk.same_one
  cases hn with | @block _ _ _ _ _ n n' t a b hn =>
  cases hn.same_one
  cases t with | mk B' =>
  obtain rfl := (List.cons.inj b).1
  rw [len]
  rw [List.nil_append] at j
  have h := (j.wk B').ex (.roll 1 k.length)
  rw [show (gap B'::(k ++ n) : Rows) = [gap B'] ++ k ++ n by simp,
    show (Shuffle.roll 1 k.length).act ([gap B'] ++ k ++ n) = _ from
      Shuffle.roll_append [(gap B' : Slot)] k n] at h
  simpa [Cell.ty] using h

/-! ## Premises with cuts -/

/-- An equation with one hole in each premise needs only cut-free premises. -/
theorem lift {C D : Code → Code → Code} (tp : LK p L) (tq : LK q M)
    (c₁ : ∀ q, LK q M → Nest L N fun p => C p q) (d₁ : ∀ q, LK q M → Nest L N fun p => D p q)
    (c₂ : ∀ p, LK p L → Nest M N (C p)) (d₂ : ∀ p, LK p L → Nest M N (D p))
    (h : ∀ p q, Free p L → Free q M → Same false N (C p q) (D p q)) : Same false N (C p q) (D p q) :=
  uniform (N:=L) (C:=fun p => C p q) (D:=fun p => D p q) (c₁ q tq) (d₁ q tq) (fun p hp =>
    uniform (N:=M) (C:=C p) (D:=D p) (c₂ p hp.admitCuts) (d₂ p hp.admitCuts)
      (fun q hq => h p q hp hq) tq) tp

lemma nest_ex {K : Seq} (c : Nest N K E) (s : Shuffle) (e : s.act K = L) :
    Nest N L (fun p => .ex s (E p)) := e ▸ c.snoc (.ex s)

lemma act_roll (k : ℕ) (L : Seq) (h : L.length = k) (Γ M : Seq) (j : ℕ) (hj : Γ.length = j) :
    (Shuffle.roll j k).act (Γ ++ (L ++ M)) = L ++ (Γ ++ M) := by
  subst h hj
  simpa using Shuffle.roll_append Γ L M

theorem left_all (V : Fits2 T g B C D) (tp : LK p (A::B::C::L)) (tq : LK q (A.dual::M)) :
    Same false (D::(L ++ M)) (.cut A (.ex .swap (g (.ex (.roll 1 2) p))) q) (g (.cut A p q)) := by
  have front {N : Seq} {E : Code → Code} (c : Nest N (A::B::C::L) E) :
      Nest N (A::D::L) (fun p => .ex .swap (g (.ex (.roll 1 2) (E p)))) :=
    nest_ex ((nest_ex c (.roll 1 2) (act_front ..)).snoc (V.shell (A::L))) .swap rfl
  have h₀ := front .nil
  refine lift (C:=fun p q => .cut A (.ex .swap (g (.ex (.roll 1 2) p))) q)
    (D:=fun p q => g (.cut A p q)) tp tq (fun q tq => ?_) (fun q tq => ?_) (fun p tp => ?_)
    (fun p tp => ?_) (fun p q => left_free V)
  · exact h₀.snoc (.cutL tq)
  · exact (Nest.nil.snoc (.cutL (L:=B::C::L) tq)).snoc (V.shell (L ++ M))
  · exact Nest.nil.snoc (.cutR (L:=D::L) (h₀.typed tp))
  · exact (Nest.nil.snoc (.cutR tp)).snoc (V.shell (L ++ M))

theorem right_all (V : Fits2 T g B C D) (tp : LK p (A::L)) (tq : LK q (A.dual::B::C::M)) :
    Same false (L ++ D::M) (.cut A p (.ex .swap (g (.ex (.roll 1 2) q))))
      (.ex (.roll 1 L.length) (g (.ex (.roll L.length 2) (.cut A p q)))) := by
  have h₀ : Nest (A.dual::B::C::M) (A.dual::D::M) (fun p => .ex .swap (g (.ex (.roll 1 2) p))) :=
    nest_ex ((nest_ex .nil (.roll 1 2) (act_front ..)).snoc (V.shell (A.dual::M))) .swap rfl
  have back {N : Seq} {E : Code → Code} (c : Nest N (L ++ B::C::M) E) : Nest N (L ++ D::M)
      (fun p => .ex (.roll 1 L.length) (g (.ex (.roll L.length 2) (E p)))) :=
    nest_ex ((nest_ex c (.roll L.length 2) (act_roll 2 [B,C] rfl L M _ rfl)).snoc
      (V.shell (L ++ M))) (.roll 1 L.length) (act_roll _ L rfl [D] M 1 rfl)
  refine lift (C:=fun p q => .cut A p (.ex .swap (g (.ex (.roll 1 2) q))))
    (D:=fun p q => .ex (.roll 1 L.length) (g (.ex (.roll L.length 2) (.cut A p q)))) tp tq
    (fun q tq => ?_) (fun q tq => ?_) (fun p tp => ?_) (fun p tp => ?_) (fun p q => right_free V)
  · exact Nest.nil.snoc (.cutL (h₀.typed tq))
  · exact back (Nest.nil.snoc (.cutL tq))
  · exact h₀.snoc (.cutR tp)
  · exact back (Nest.nil.snoc (.cutR tp))

/-- **Weakening passes a cut, with units.** -/
theorem weakening (tp : LK p (A::L)) (tq : LK q (A.dual::M)) :
    Same false (B::(L ++ M)) (.cut A (.ex .swap (.wk B p)) q) (.wk B (.cut A p q)) ∧
    Same false (L ++ B::M) (.cut A p (.ex .swap (.wk B q)))
      (.ex (.roll 1 L.length) (.wk B (.cut A p q))) := by
  have h₀ (C : Formula) (N : Seq) : Nest (C::N) (C::B::N) (fun p => .ex .swap (.wk B p)) :=
    nest_ex (Nest.nil.snoc (.wk B)) .swap rfl
  have back {N : Seq} {E : Code → Code} (c : Nest N (L ++ M) E) : Nest N (L ++ B::M)
      (fun p => .ex (.roll 1 L.length) (.wk B (E p))) :=
    nest_ex (c.snoc (.wk B)) (.roll 1 L.length) (act_roll _ L rfl [B] M 1 rfl)
  constructor
  · refine lift (C:=fun p q => .cut A (.ex .swap (.wk B p)) q) (D:=fun p q => .wk B (.cut A p q))
      tp tq (fun q tq => ?_) (fun q tq => ?_) (fun p tp => ?_) (fun p tp => ?_)
      (fun p q => wk_left_free)
    · exact (h₀ A L).snoc (.cutL tq)
    · exact (Nest.nil.snoc (.cutL tq)).snoc (.wk B)
    · exact Nest.nil.snoc (.cutR (L:=B::L) ((h₀ A L).typed tp))
    · exact (Nest.nil.snoc (.cutR tp)).snoc (.wk B)
  · refine lift (C:=fun p q => .cut A p (.ex .swap (.wk B q)))
      (D:=fun p q => .ex (.roll 1 L.length) (.wk B (.cut A p q)))
      tp tq (fun q tq => ?_) (fun q tq => ?_) (fun p tp => ?_) (fun p tp => ?_)
      (fun p q => wk_right_free)
    · exact Nest.nil.snoc (.cutL ((h₀ A.dual M).typed tq))
    · exact back (Nest.nil.snoc (.cutL tq))
    · exact (h₀ A.dual M).snoc (.cutR tp)
    · exact back (Nest.nil.snoc (.cutR tp))

end PWS.LKStar.Units.Structural.Pass
