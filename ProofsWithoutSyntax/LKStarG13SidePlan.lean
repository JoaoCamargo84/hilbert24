import ProofsWithoutSyntax.LKStarG13SideSlots

/-!
# F1 · A side move passes the calculation, with units

A plan says which places of a row are kept and which blocks are replaced. T relates the old and the
new block. If T respects renaming, addition, slices and balance (`Law`), then a move of
the template passes the whole traversal (`Sweep.template`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound.Side

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

inductive Piece
  | keep (B : Formula)
  | block (Γ Δ : Seq)

abbrev Plan := List Piece

def Piece.dom : Piece → Seq | .keep B => [B] | .block Γ _ => Γ
def Piece.cod : Piece → Seq | .keep B => [B] | .block _ Δ => Δ
def dom (σ : Plan) : Seq := σ.flatMap Piece.dom
def cod (σ : Plan) : Seq := σ.flatMap Piece.cod

@[simp] lemma dom_nil : dom [] = [] := rfl
@[simp] lemma cod_nil : cod [] = [] := rfl
@[simp] lemma dom_cons (s : Piece) (σ : Plan) : dom (s::σ) = s.dom ++ dom σ := rfl
@[simp] lemma cod_cons (s : Piece) (σ : Plan) : cod (s::σ) = s.cod ++ cod σ := rfl
@[simp] lemma dom_app (σ τ : Plan) : dom (σ ++ τ) = dom σ ++ dom τ := List.flatMap_append
@[simp] lemma cod_app (σ τ : Plan) : cod (σ ++ τ) = cod σ ++ cod τ := List.flatMap_append

def keeps (Γ : Seq) : Plan := Γ.map .keep

@[simp] lemma dom_keeps (Γ : Seq) : dom (keeps Γ) = Γ := by
  induction Γ <;> simp_all [keeps,Piece.dom]
@[simp] lemma cod_keeps (Γ : Seq) : cod (keeps Γ) = Γ := by
  induction Γ <;> simp_all [keeps,Piece.cod]

/-- The new row has the blocks of T in place of the old ones. -/
inductive Pt (T : Rows → Rows → Prop) : Plan → Rows → Rows → Prop
  | nil : Pt T [] [] []
  | keep {B : Formula} {x : Slot} {σ : Plan} {l l' : Rows} : x.ty = B → Pt T σ l l' →
      Pt T (.keep B::σ) (x::l) (x::l')
  | block {Γ Δ : Seq} {xs zs : Rows} {σ : Plan} {l l' : Rows} : T xs zs → ctx xs = Γ → ctx zs = Δ →
      Pt T σ l l' → Pt T (.block Γ Δ::σ) (xs ++ l) (zs ++ l')

/-- What a side move has to respect. -/
structure Law (T : Rows → Rows → Prop) : Prop where
  blank : ∀ {xs zs}, T xs zs → T (blanks (ctx xs)) (blanks (ctx zs))
  tag : ∀ {xs zs} (f : ℕ → ℕ), T xs zs → T (tag f xs) (tag f zs)
  fold : ∀ {xs zs ys ws us}, T xs zs → T ys ws → ctx xs = ctx ys → ctx zs = ctx ws →
    Fold xs ys us → ∃ vs, Fold zs ws vs ∧ T us vs
  slice : ∀ {xs zs us} {K : Set ℕ}, T xs zs → Slices K xs us → ∃ vs, Slices K zs vs ∧ T us vs
  balance : ∀ {xs zs} {K : Set ℕ}, T xs zs → ((∀ x ∈ xs, Balanced K x) ↔ ∀ z ∈ zs, Balanced K z)

variable {T : Rows → Rows → Prop} {σ τ δ : Plan} {l l' m m' d d' e e' p q k f f' r r' : Rows}
  {x y z u v : Slot} {R : Cut} {A : Formula} {w : Marks}

lemma Pt.types (h : Pt T σ l l') : ctx l = dom σ ∧ ctx l' = cod σ := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | keep h _ i => simp [Piece.dom,Piece.cod,h,i.1,i.2]
  | block _ a b _ i => simp [Piece.dom,Piece.cod,a,b,i.1,i.2]

lemma Pt.app (h : Pt T σ l l') (k : Pt T τ m m') : Pt T (σ ++ τ) (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact k
  | keep h _ i => exact .keep h i
  | block h a b _ i => rw [List.append_assoc,List.append_assoc]; exact .block h a b i

lemma Pt.split (h : Pt T (σ ++ τ) r r') : ∃ l m l' m', r = l ++ m ∧ r' = l' ++ m' ∧
    Pt T σ l l' ∧ Pt T τ m m' := by
  induction σ generalizing r r' with
  | nil => exact ⟨[],r,[],r',rfl,rfl,.nil,h⟩
  | cons s σ i =>
    cases h with
    | keep a h =>
      obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := i h
      exact ⟨_,_,_,_,rfl,rfl,.keep a p,q⟩
    | block t a b h =>
      obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := i h
      exact ⟨_,_,_,_,(List.append_assoc ..).symm,(List.append_assoc ..).symm,.block t a b p,q⟩

lemma ctx_len (l : Rows) : (ctx l).length = l.length := List.length_map ..

lemma Pt.cut (h : Pt T (σ ++ τ) (l ++ m) r') (e : ctx l = dom σ) :
    ∃ l' m', r' = l' ++ m' ∧ Pt T σ l l' ∧ Pt T τ m m' := by
  obtain ⟨a,b,a',b',e₁,rfl,p,q⟩ := h.split
  obtain ⟨rfl,rfl⟩ := List.append_inj e₁
    (by rw [← ctx_len l,← ctx_len a,e,p.types.1])
  exact ⟨_,_,rfl,p,q⟩

lemma Pt.cut' (h : Pt T (σ ++ τ) l (l' ++ m')) (e : ctx l' = cod σ) :
    ∃ p q, l = p ++ q ∧ Pt T σ p l' ∧ Pt T τ q m' := by
  obtain ⟨a,b,a',b',rfl,e₁,p,q⟩ := h.split
  obtain ⟨rfl,rfl⟩ := List.append_inj e₁
    (by rw [← ctx_len l',← ctx_len a',e,p.types.2])
  exact ⟨_,_,rfl,p,q⟩

lemma Pt.refl (l : Rows) : Pt T (keeps (ctx l)) l l := by
  induction l with
  | nil => exact .nil
  | cons x l i => exact .keep rfl i

lemma Pt.head (h : Pt T (.keep A::σ) (x::l) r) : ∃ l', r = x::l' ∧ x.ty = A ∧ Pt T σ l l' := by
  cases h with | keep a h => exact ⟨_,rfl,a,h⟩

lemma Pt.mono {T' : Rows → Rows → Prop} (h : Pt T σ l l') (i : ∀ xs zs, T xs zs → T' xs zs) :
    Pt T' σ l l' := by
  induction h with
  | nil => exact .nil
  | keep a _ j => exact .keep a j
  | block t a b _ j => exact .block (i _ _ t) a b j

lemma keeps_app (Γ Δ : Seq) : keeps (Γ ++ Δ) = keeps Γ ++ keeps Δ := List.map_append

lemma Pt.same {Γ Δ : Seq} (h : Pt T (keeps Γ ++ keeps Δ) l l') : l = l' := by
  rw [← keeps_app] at h
  generalize Γ ++ Δ = Θ at h
  induction Θ generalizing l l' with
  | nil => cases h; rfl
  | cons A Θ i => cases h with | keep _ h => rw [i h]

/-! ## Types of the calculation -/

/-- The outputs have the types of the inputs. -/
def Typed (R : Cut) : Prop :=
  ∀ x l y m p q, R x l y m p q → y.ty = x.ty.dual → ctx p = ctx l ∧ ctx q = ctx m

lemma Typed.chain (s : Typed R) (h : Chain R x l y m u v d p q e) (a : u.ty = x.ty.dual)
    (b : v.ty = y.ty.dual) : ctx q = ctx m ∧ ctx e = ctx d := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨hf,ht⟩ := s _ _ _ _ _ _ g a
  rw [ctx_cons,ctx_cons] at ht
  obtain ⟨hw,ht⟩ := List.cons.inj ht
  obtain ⟨hq,he⟩ := s _ _ _ _ _ _ r (hw.trans b)
  rw [ctx_app,ctx_app,hf,ht,hp,List.append_cancel_left_eq] at he
  exact ⟨hq,he⟩

lemma rejoin_types (h : Rejoin x l d y m e z p k) :
    z.ty = conj x.ty y.ty ∧ ctx p = ctx (l ++ m) ∧ ctx k = ctx d := by
  obtain ⟨a,b,c,g,s,ha,hb,hc,_,rfl,t⟩ := h
  exact ⟨by simpa using s.types.1,by rw [ctx_app,ctx_app,ha,hc],t.types.1.trans hb⟩

lemma principal_types (s : Typed R) (h : Principal R x l d y m e z f r k)
    (a : z.ty = (conj x.ty y.ty).dual) : ctx r = ctx (l ++ m) ∧ ctx k = ctx f := by
  obtain ⟨u,v,p,q,a₀,b₀,c,g,rfl,O,hp,hq,rfl,F,G⟩ := h
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  refine ⟨by rw [ctx_app,ctx_app,hp,hq],G.types.1.trans (G.types.2.trans ?_)⟩
  rcases O with O|O
  · exact (s.chain O a₁ a₂).2
  · exact (s.chain O a₂ a₁).2

theorem sweep_types (s : Typed R) (a : z.ty = A.dual) (h : Sweep forest R A z f w l d) :
    ctx l = ctx (stay w) ∧ ctx d = ctx f := by
  induction h with
  | one i => exact ⟨rfl,ctx_blanks _⟩
  | ax b i => exact ⟨rfl,ctx_blanks _⟩
  | plugL i e | plugR i e => subst A; exact ⟨congrArg (fun v => [v]) a,rfl⟩
  | perm e _ ih => exact ⟨e.spec.2,ih.2⟩
  | gap B _ ih => exact ⟨congrArg (List.cons B) ih.1,ih.2⟩
  | par _ ih =>
    obtain ⟨h,e⟩ := ih
    simp only [stay_false,ctx_cons,List.cons.injEq] at h
    refine ⟨?_,e⟩
    simp only [forest,stay_false,ctx_cons,par_ty,h.1,h.2.1,h.2.2]
  | @sum x y u b c v w l d e g _ ih =>
    change AddCell x y u at e
    change AddCell b c v at g
    obtain ⟨h,r⟩ := ih
    simp only [stay_false,ctx_cons,List.cons.injEq] at h
    exact ⟨congrArg₂ List.cons (g.types.2.trans (h.1.trans e.types.2.symm)) h.2.2,r⟩
  | split _ _ ih => exact ih
  | mix _ _ g i r =>
    obtain ⟨rfl,F⟩ := g
    exact ⟨by simp [i.1,r.1],F.types.1.trans ((ctx_tag even).trans i.2)⟩
  | tensor _ _ g i r =>
    obtain ⟨hx,hd⟩ := i
    obtain ⟨hy,_⟩ := r
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    obtain ⟨hu,hp,hk⟩ := rejoin_types g
    refine ⟨?_,hk.trans hd⟩
    rw [stay_false,stay_app,ctx_cons,ctx_cons,hu,hx.1,hy.1,hp,ctx_app,ctx_app,hx.2,hy.2]
    rfl
  | fire eq _ _ g i r =>
    obtain ⟨hx,_⟩ := i
    obtain ⟨hy,_⟩ := r
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    obtain ⟨hp,hk⟩ := principal_types s g
      (by rw [hx.1,hy.1]; exact a.trans (congrArg dual eq.symm))
    exact ⟨by rw [stay_true,stay_app,hp,ctx_app,ctx_app,hx.2,hy.2],hk⟩

section
variable (L : Law T)
include L

lemma Pt.tag (g : ℕ → ℕ) (h : Pt T σ l l') : Pt T σ (Compound.tag g l) (Compound.tag g l') := by
  induction h with
  | nil => exact .nil
  | keep a _ i => exact .keep (by simpa using a) i
  | block t a b _ i => rw [tag_app,tag_app]; exact .block (L.tag g t) (by simpa) (by simpa) i

lemma Pt.blank (h : Pt T σ l l') : Pt T σ (blanks (ctx l)) (blanks (ctx l')) := by
  induction h with
  | nil => exact .nil
  | keep a _ i => exact .keep a i
  | block t a b _ i =>
    simp only [ctx_app,blanks,List.map_append]
    exact .block (L.blank t) ((ctx_blanks _).trans a) ((ctx_blanks _).trans b) i

lemma fold_split {a b c r : Rows} (h : Fold (a ++ b) c r) : ∃ c₁ c₂ r₁ r₂, c = c₁ ++ c₂ ∧ r = r₁ ++ r₂ ∧
    Fold a c₁ r₁ ∧ Fold b c₂ r₂ := by
  clear L
  induction a generalizing c r with
  | nil => exact ⟨[],c,[],r,rfl,rfl,.nil,h⟩
  | cons x a i =>
    cases h with | cons s h =>
    obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := i h
    exact ⟨_,_,_,_,rfl,rfl,.cons s p,q⟩

omit L in
lemma fold_app {a b c a' b' c' : Rows} (h : Fold a b c) (h' : Fold a' b' c') :
    Fold (a ++ a') (b ++ b') (c ++ c') := by
  induction h with
  | nil => exact h'
  | cons s _ i => exact .cons s i

lemma Pt.fold (h : Pt T σ l l') (g : Pt T σ m m') (F : Fold l m k) :
    ∃ k', Fold l' m' k' ∧ Pt T σ k k' := by
  induction h generalizing m m' k with
  | nil => cases g; cases F; exact ⟨[],.nil,.nil⟩
  | keep a _ i =>
    cases g with | keep b g =>
    cases F with | cons s F =>
    obtain ⟨k',F',h⟩ := i g F
    exact ⟨_,.cons s F',.keep (s.types.2.trans a) h⟩
  | block t a b _ i =>
    generalize ed : Piece.block _ _ :: _ = ρ at g
    cases g with
    | nil => cases ed
    | keep => cases ed
    | @block Γ' Δ' ys ws _ n n' s c e g =>
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ : (_ ∧ _) ∧ _ := by simpa using ed
      obtain ⟨c₁,c₂,r₁,r₂,e₁,rfl,F₁,F₂⟩ := fold_split L F
      obtain ⟨rfl,rfl⟩ := List.append_inj e₁ (by
        rw [← ctx_len ys,← ctx_len c₁,← F₁.types.2,a,c])
      obtain ⟨vs,G,t'⟩ := L.fold t s (a.trans c.symm) (b.trans e.symm) F₁
      obtain ⟨k',F',h⟩ := i g F₂
      exact ⟨_,fold_app G F',.block t' (F₁.types.1.trans a) (G.types.1.trans b) h⟩

omit L in
lemma slices_split {K : Set ℕ} {a b r : Rows} (h : Slices K (a ++ b) r) :
    ∃ r₁ r₂, r = r₁ ++ r₂ ∧ Slices K a r₁ ∧ Slices K b r₂ := by
  induction a generalizing r with
  | nil => exact ⟨[],r,rfl,.nil,h⟩
  | cons x a i =>
    cases h with | cons s h =>
    obtain ⟨_,_,rfl,p,q⟩ := i h
    exact ⟨_,_,rfl,.cons s p,q⟩

omit L in
lemma slices_app {K : Set ℕ} {a b c e : Rows} (h : Slices K a b) (g : Slices K c e) :
    Slices K (a ++ c) (b ++ e) := by
  induction h with
  | nil => exact g
  | cons s _ i => exact .cons s i

lemma Pt.slices {K : Set ℕ} (h : Pt T σ l l') (s : Slices K l m) :
    ∃ m', Slices K l' m' ∧ Pt T σ m m' := by
  induction h generalizing m with
  | nil => cases s; exact ⟨[],.nil,.nil⟩
  | keep a _ i =>
    cases s with | cons s g =>
    obtain ⟨m',g',h⟩ := i g
    exact ⟨_,.cons s g',.keep (s.spec.1.trans a) h⟩
  | block t a b _ i =>
    obtain ⟨r₁,r₂,rfl,s₁,s₂⟩ := slices_split s
    obtain ⟨vs,g,t'⟩ := L.slice t s₁
    obtain ⟨m',g',h⟩ := i s₂
    exact ⟨_,slices_app g g',.block t' (s₁.types.trans a) (g.types.trans b) h⟩

lemma Pt.balanced {K : Set ℕ} (h : Pt T σ l l') :
    (∀ x ∈ l, Balanced K x) ↔ ∀ x ∈ l', Balanced K x := by
  induction h with
  | nil => rfl
  | keep _ _ i => simp only [List.forall_mem_cons,i]
  | block t _ _ _ i => simp only [List.forall_mem_append,i,L.balance t]

lemma Pt.survive (h : Pt T σ l l') (x : Slot) : survivor x l = survivor x l' := by
  unfold survivor ClosedAway
  simp only [h.balanced L]

lemma spin_move (s : Spin x l y m z p) (h : Pt T σ l l') (g : Pt T τ m m') :
    ∃ p', Spin x l' y m' z p' ∧ Pt T (σ ++ τ) p p' := by
  cases s with
  | join a b => exact ⟨_,.join a b _ _,h.app g⟩
  | left A s =>
    unfold Prune at s
    rw [g.survive L] at s
    obtain ⟨_,s',k⟩ := g.slices L s
    exact ⟨_,.left A s',h.app k⟩
  | right B s =>
    unfold Prune at s
    rw [h.survive L] at s
    obtain ⟨_,s',k⟩ := h.slices L s
    exact ⟨_,.right B s',k.app g⟩

theorem rejoin_move (r : Rejoin x l d y m e z p k) (h : Pt T σ l l') (g : Pt T τ m m')
    (hd : Pt T δ d d') (he : Pt T δ e e') :
    ∃ p' k', Rejoin x l' d' y m' e' z p' k' ∧ Pt T (σ ++ τ) p p' ∧ Pt T δ k k' := by
  obtain ⟨a,b,c,g₀,s,ha,hb,hc,hg,rfl,F⟩ := r
  obtain ⟨r',s',t⟩ := spin_move L s ((h.tag L even).app (hd.tag L even)) ((g.tag L odd).app (he.tag L odd))
  obtain ⟨_,_,rfl,t₁,t₂⟩ := t.cut (by rw [ctx_app,dom_app,ha,hb,h.types.1,hd.types.1])
  obtain ⟨a',b',rfl,ta,tb⟩ := t₁.cut (ha.trans h.types.1)
  obtain ⟨c',g',rfl,tc,tg⟩ := t₂.cut (hc.trans g.types.1)
  obtain ⟨k',F',tk⟩ := tb.fold L tg F
  exact ⟨_,_,⟨a',b',c',g',s',ta.types.2.trans h.types.2.symm,tb.types.2.trans hd.types.2.symm,
    tc.types.2.trans g.types.2.symm,tg.types.2.trans he.types.2.symm,rfl,F'⟩,ta.app tc,tk⟩

theorem parallel_move (r : Parallel l d m e p k) (h : Pt T σ l l') (g : Pt T τ m m')
    (hd : Pt T δ d d') (he : Pt T δ e e') :
    ∃ p' k', Parallel l' d' m' e' p' k' ∧ Pt T (σ ++ τ) p p' ∧ Pt T δ k k' := by
  obtain ⟨rfl,F⟩ := r
  obtain ⟨k',F',t⟩ := (hd.tag L even).fold L (he.tag L odd) F
  exact ⟨_,_,⟨rfl,F'⟩,(h.tag L even).app (g.tag L odd),t⟩

/-- A cut lets side moves on both premises pass. -/
def Pass (T : Rows → Rows → Prop) (R : Cut) : Prop :=
  ∀ (x l y m p q σ τ l' m'), R x l y m p q → y.ty = x.ty.dual → Pt T σ l l' → Pt T τ m m' →
    ∃ p' q', Pt T σ p p' ∧ Pt T τ q q' ∧ R x l' y m' p' q'

omit L in
lemma chain_move (s : Typed R) (P : Pass T R) (h : Chain R x l y m u v d p q e)
    (hu : u.ty = x.ty.dual) (hv : v.ty = y.ty.dual) (a : Pt T σ l l') (b : Pt T τ m m')
    (c : Pt T δ d d') : ∃ p' q' e', Chain R x l' y m' u v d' p' q' e' ∧ Pt T σ p p' ∧
      Pt T τ q q' ∧ Pt T δ e e' := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  have hw := (List.cons.inj (s _ _ _ _ _ _ g hu).2).1
  obtain ⟨f',w',hf,hw',g'⟩ := P _ _ _ _ _ _ _ _ _ _ g hu a (.keep (B:=v.ty) rfl c)
  obtain ⟨t',rfl,-,ht⟩ := hw'.head
  obtain ⟨q',r',hq,hr,k⟩ := P _ _ _ _ _ _ _ _ _ _ r (hw.trans hv) b (hf.app ht)
  obtain ⟨p',e',rfl,h₁,h₂⟩ := hr.cut (hp.trans a.types.1)
  exact ⟨_,_,_,⟨f',w,t',g',k,h₁.types.2.trans a.types.2.symm⟩,h₁,hq,h₂⟩

omit L in
lemma orders_move (s : Typed R) (P : Pass T R) (h : Orders R x l y m u v d p q e)
    (hu : u.ty = x.ty.dual) (hv : v.ty = y.ty.dual) (a : Pt T σ l l') (b : Pt T τ m m')
    (c : Pt T δ d d') : ∃ p' q' e', Orders R x l' y m' u v d' p' q' e' ∧ Pt T σ p p' ∧
      Pt T τ q q' ∧ Pt T δ e e' := by
  rcases h with h|h
  · obtain ⟨p',q',e',h,i⟩ := chain_move s P h hu hv a b c; exact ⟨p',q',e',.inl h,i⟩
  · obtain ⟨q',p',e',h,i,j,k⟩ := chain_move s P h hv hu b a c; exact ⟨p',q',e',.inr h,j,i,k⟩

theorem principal_move (s : Typed R) (P : Pass T R) (h : Principal R x l d y m e z f r k)
    (hz : z.ty = (conj x.ty y.ty).dual) (a : Pt T σ l l')
    (b : Pt T τ m m') (hd : Pt T δ d d') (he : Pt T δ e e') (hf : Pt T δ f f') :
    ∃ r' k', Principal R x l' d' y m' e' z f' r' k' ∧ Pt T (σ ++ τ) r r' ∧ Pt T δ k k' := by
  obtain ⟨u,v,p,q,a₀,b₀,c,g,rfl,O,hp,hq,rfl,F,G⟩ := h
  rw [par_ty,dual] at hz
  obtain ⟨a₁,a₂⟩ := disj.inj hz
  obtain ⟨_,_,c',O',t₁,t₂,tc⟩ := orders_move s P O a₁ a₂ (a.app hd) (b.app he) hf
  obtain ⟨p',a',rfl,tp,ta⟩ := t₁.cut (hp.trans a.types.1)
  obtain ⟨q',b',rfl,tq,tb⟩ := t₂.cut (hq.trans b.types.1)
  obtain ⟨g',F',tg⟩ := ta.fold L tb F
  obtain ⟨k',G',tk⟩ := tg.fold L tc G
  exact ⟨_,_,⟨u,v,p',q',a',b',c',g',rfl,O',tp.types.2.trans a.types.2.symm,
    tq.types.2.trans b.types.2.symm,rfl,F',G'⟩,tp.app tq,tk⟩

/-- A move of the template passes the traversal. -/
theorem template (s₀ : Typed R) (P : Pass T R) (hz : z.ty = A.dual) (h : Sweep forest R A z f w l d) (t : Pt T δ f f') :
    ∃ d', Pt T δ d d' ∧ Sweep forest R A z f' w l d' := by
  induction h with
  | one i => exact ⟨_,t.blank L,.one i⟩
  | ax a i => exact ⟨_,t.blank L,.ax a i⟩
  | plugL i e => exact ⟨_,t,.plugL i e⟩
  | plugR i e => exact ⟨_,t,.plugR i e⟩
  | perm r _ i => obtain ⟨d',t,s⟩ := i; exact ⟨d',t,.perm r s⟩
  | gap B _ i => obtain ⟨d',t,s⟩ := i; exact ⟨d',t,.gap B s⟩
  | par _ i => obtain ⟨d',t,s⟩ := i; exact ⟨d',t,.par s⟩
  | sum a b _ i => obtain ⟨d',t,s⟩ := i; exact ⟨d',t,.sum a b s⟩
  | split a _ i => obtain ⟨d',t,s⟩ := i; exact ⟨d',t,.split a s⟩
  | mix _ _ r i j =>
    obtain ⟨d',t,s⟩ := i
    obtain ⟨e',t',s'⟩ := j
    obtain ⟨p',k',r',tp,tk⟩ := parallel_move L r (.refl _) (.refl _) t t'
    have : p' = _ := r'.1.trans r.1.symm
    subst this
    exact ⟨_,tk,.mix s s' r'⟩
  | @tensor a b x y u w' t' l m d e p k _ _ r i j =>
    obtain ⟨d',t,s⟩ := i
    obtain ⟨e',t',s'⟩ := j
    obtain ⟨p',k',r',tp,tk⟩ := rejoin_move L r (.refl _) (.refl _) t t'
    have : p = p' := tp.same
    subst this
    exact ⟨_,tk,.tensor s s' r'⟩
  | fire e h₁ h₂ r i j =>
    have hx := (List.cons.inj (sweep_types s₀ hz h₁).1).1
    have hy := (List.cons.inj (sweep_types s₀ hz h₂).1).1
    obtain ⟨d',t₁,s⟩ := i
    obtain ⟨e',t₂,s'⟩ := j
    obtain ⟨p',k',r',tp,tk⟩ := principal_move L s₀ P r
      (by rw [hx,hy]; exact hz.trans (congrArg dual e.symm)) (.refl _) (.refl _) t₁ t₂ t
    have := tp.same
    subst this
    exact ⟨_,tk,.fire e s s' r'⟩

end

end PWS.LKStar.Units.Structural.Compound.Side
