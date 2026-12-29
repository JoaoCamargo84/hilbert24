import ProofsWithoutSyntax.LKStarUnitEDamage

/-! G7e. The binary steps of the calculation on forests with the same shade.

Two rows are akin when injective renamings of the literal wires give them
the same shade. Each binary step sends akin rows to akin rows, also after
blanking the same truth leaves outside tensors on one side. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

variable {x y z x' y' z' : Slot} {l m p q d e k l' m' p' q' d' e' k' : Rows}
  {f g f₁ f₂ g₁ g₂ : ℕ → ℕ} {s t τ : List Mask}

/-! ## Joint renamings of tagged rows -/

/-- Rename even and odd wires separately. -/
def blend (f g : ℕ → ℕ) (n : ℕ) : ℕ := if n % 2 = 0 then even (f (n / 2)) else odd (g (n / 2))

lemma blend_even : blend f g ∘ even = even ∘ f := by
  funext i
  have a : even i % 2 = 0 := by unfold even; omega
  have b : even i / 2 = i := by unfold even; omega
  simp [blend,a,b]

lemma blend_odd : blend f g ∘ odd = odd ∘ g := by
  funext i
  have a : odd i % 2 ≠ 0 := by unfold odd; omega
  have b : odd i / 2 = i := by unfold odd; omega
  simp only [blend,Function.comp_apply]
  rw [ite_eq_right a,b]

lemma blend_inj (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (blend f g) := by
  intro a b h
  unfold blend at h
  split at h <;> split at h
  · have := hf (inj_even h); omega
  · unfold even odd at h; omega
  · unfold even odd at h; omega
  · have := hg (inj_odd h); omega

lemma shades_tag (g : ℕ → ℕ) (f : ℕ → ℕ) (l : Rows) : shades g (tag f l) = shades (g ∘ f) l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg₂ List.cons (shade_rename g f x) ih

lemma shades_shades (g f : ℕ → ℕ) (l : Rows) : shades g (shades f l) = shades (g ∘ f) l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg₂ List.cons (shade_shade g f x) ih

lemma wipes_tag (s : List Mask) (f : ℕ → ℕ) (l : Rows) :
    wipes s (tag f l) = tag f (wipes s l) := by
  induction l generalizing s with
  | nil => simp [tag]
  | cons x l ih => cases s with
    | nil => simp
    | cons σ s => exact congrArg₂ List.cons (wipe_rename σ f x) (ih s)

lemma shades_even (h : shades f (wipes s l) = shades f₁ l') :
    shades (blend f g) (wipes s (tag even l)) = shades (blend f₁ g₁) (tag even l') := by
  rw [wipes_tag,shades_tag,shades_tag,blend_even,blend_even,← shades_shades,h,shades_shades]

lemma shades_odd (h : shades g (wipes s l) = shades g₁ l') :
    shades (blend f g) (wipes s (tag odd l)) = shades (blend f₁ g₁) (tag odd l') := by
  rw [wipes_tag,shades_tag,shades_tag,blend_odd,blend_odd,← shades_shades,h,shades_shades]

lemma shade_even (h : shade f x = shade f₁ x') :
    shade (blend f g) (x.rename even) = shade (blend f₁ g₁) (x'.rename even) := by
  rw [shade_rename,shade_rename,blend_even,blend_even,← shade_shade,h,shade_shade]

lemma shade_odd (h : shade g x = shade g₁ x') :
    shade (blend f g) (x.rename odd) = shade (blend f₁ g₁) (x'.rename odd) := by
  rw [shade_rename,shade_rename,blend_odd,blend_odd,← shade_shade,h,shade_shade]

/-! ## Contraction of accumulated copies -/

theorem Fold.shades (h : Fold d e k) (h' : Fold d' e' k')
    (a : Compound.shades f (wipes τ d) = Compound.shades g d')
    (b : Compound.shades f (wipes τ e) = Compound.shades g e') :
    Compound.shades f (wipes τ k) = Compound.shades g k' := by
  induction h generalizing d' e' k' τ with
  | nil =>
    have := h'.types
    rw [wipes_empty] at a ⊢
    cases d' with
    | nil => cases h'; rfl
    | cons => cases a
  | cons c _ ih =>
    cases h' with
    | nil => cases τ <;> cases a
    | cons c' h' =>
      cases τ with
      | nil =>
        obtain ⟨a₁,a₂⟩ := List.cons.inj a
        obtain ⟨b₁,b₂⟩ := List.cons.inj b
        have := ih (τ:=[]) h' (by rw [wipes_nil]; exact a₂) (by rw [wipes_nil]; exact b₂)
        rw [wipes_nil] at this
        exact congrArg₂ List.cons (shade_add c c' a₁ b₁) this
      | cons σ τ =>
        obtain ⟨a₁,a₂⟩ := List.cons.inj a
        obtain ⟨b₁,b₂⟩ := List.cons.inj b
        exact congrArg₂ List.cons (shade_add (c.wipe σ) c' a₁ b₁) (ih h' a₂ b₂)

/-! ## Akin rows -/

/-- The same shade after injective renamings of the literal wires. -/
def Akin (l l' : Rows) : Prop :=
  ∃ f g : ℕ → ℕ, Function.Injective f ∧ Function.Injective g ∧ shades f l = shades g l'

lemma Akin.refl (l : Rows) : Akin l l := ⟨id,id,Function.injective_id,Function.injective_id,rfl⟩

lemma Akin.symm (h : Akin l l') : Akin l' l := by
  obtain ⟨f,g,i,j,e⟩ := h
  exact ⟨g,f,j,i,e.symm⟩

lemma Akin.types (h : Akin l l') : ctx l = ctx l' := by
  obtain ⟨f,g,_,_,e⟩ := h
  exact shades_ctx_eq e

lemma ctx_len {l m : Rows} (h : ctx l = ctx m) : l.length = m.length := by
  simpa [ctx] using congrArg List.length h

lemma shades_split {l d l' d' : Rows} (h : shades f (l ++ d) = shades g (l' ++ d'))
    (i : ctx l = ctx l') : shades f l = shades g l' ∧ shades f d = shades g d' := by
  rw [shades_app,shades_app] at h
  exact List.append_inj h (by simpa [shades] using ctx_len i)

lemma Akin.head {l l' : Rows} (h : Akin (x :: l) (x' :: l')) : x.ty = x'.ty ∧ ctx l = ctx l' :=
  List.cons.inj h.types

lemma Akin.wiped (h : Akin (x :: wipes s l) (x' :: l')) : x.ty = x'.ty ∧ ctx l = ctx l' := by
  simpa using h.head

theorem Parallel.akin (h : Parallel l d m e p k) (h' : Parallel l' d' m' e' p' k')
    (n : s.length = l.length) (a : Akin (wipes s l ++ wipes τ d) (l' ++ d'))
    (b : Akin (wipes t m ++ wipes τ e) (m' ++ e')) (i : ctx l = ctx l') (j : ctx m = ctx m') :
    Akin (wipes (s ++ t) p ++ wipes τ k) (p' ++ k') := by
  obtain ⟨rfl,u⟩ := h
  obtain ⟨rfl,v⟩ := h'
  obtain ⟨f₁,g₁,hf₁,hg₁,a⟩ := a
  obtain ⟨f₂,g₂,hf₂,hg₂,b⟩ := b
  obtain ⟨a₁,a₂⟩ := shades_split a (by simpa using i)
  obtain ⟨b₁,b₂⟩ := shades_split b (by simpa using j)
  refine ⟨blend f₁ f₂,blend g₁ g₂,blend_inj hf₁ hf₂,blend_inj hg₁ hg₂,?_⟩
  rw [wipes_app (by simpa [tag] using n)]
  simp only [shades_app]
  rw [shades_even a₁,shades_odd b₁,u.shades v (shades_even a₂) (shades_odd b₂)]

/-! ## Rebuilding a tensor -/

lemma shade_gap_iff {A : Formula} : shade f x = gap A ↔ x = gap A := by
  cases x <;> simp [shade]

lemma gap_shade {A : Formula} (h : shade f (gap A) = shade g x) : x = gap A :=
  shade_gap_iff.mp h.symm

lemma hit_shade {a : Val ℕ} (h : shade f (hit a) = shade g x) :
    ∃ b, x = hit b ∧ (⟨a.1,dye f a.1 a.2⟩ : Val ℕ) = ⟨b.1,dye g b.1 b.2⟩ := by
  cases x with
  | gap A => cases h
  | hit b => exact ⟨b,rfl,Cell.hit.inj h⟩

theorem Spin.shades (h : Spin x l y m z p) (h' : Spin x' l' y' m' z' p')
    (hf : Function.Injective f) (hg : Function.Injective g) (n : s.length = l.length)
    (i : Sound (x :: l)) (j : Sound (y :: m)) (i' : Sound (x' :: l')) (j' : Sound (y' :: m'))
    (a : shade f x = shade g x') (b : shade f y = shade g y')
    (c : Compound.shades f (wipes s l) = Compound.shades g l')
    (e : Compound.shades f (wipes t m) = Compound.shades g m') :
    shade f z = shade g z' ∧
      Compound.shades f (wipes (s ++ t) p) = Compound.shades g p' := by
  have ty : x.ty = x'.ty := by rw [← shade_ty f,a,shade_ty]
  have ty' : y.ty = y'.ty := by rw [← shade_ty f,b,shade_ty]
  cases h with
  | join v w =>
    obtain ⟨v',rfl,ev⟩ := hit_shade a
    obtain ⟨w',rfl,ew⟩ := hit_shade b
    cases h'
    refine ⟨by rw [shade_and,shade_and,ev,ew],?_⟩
    rw [wipes_app n]
    simp only [shades_app,c,e]
  | left A u =>
    cases gap_shade a
    cases h' with
    | left _ u' =>
      refine ⟨by rw [shade_gap,shade_gap,ty'],?_⟩
      rw [wipes_app n]
      simp only [shades_app,c]
      rw [prune_shade hf hg j j' b e u u']
    | right B u' =>
      cases gap_shade b.symm
      cases prune_gap j.ungap u
      cases prune_gap i'.ungap u'
      refine ⟨rfl,?_⟩
      rw [wipes_app n]
      simp only [shades_app,c,e]
  | right B u =>
    cases gap_shade b
    cases h' with
    | left A u' =>
      cases gap_shade a.symm
      cases prune_gap i.ungap u
      cases prune_gap j'.ungap u'
      refine ⟨rfl,?_⟩
      rw [wipes_app n]
      simp only [shades_app,c,e]
    | right _ u' =>
      refine ⟨by rw [shade_gap,shade_gap,ty],?_⟩
      rw [wipes_app (n.trans (ctx_len u.types).symm)]
      simp only [shades_app,e]
      rw [prune_shade hf hg i i' a c u u']

theorem Rejoin.akin (h : Rejoin x l d y m e z p k) (h' : Rejoin x' l' d' y' m' e' z' p' k')
    (i : Sound (x :: (l ++ d))) (j : Sound (y :: (m ++ e)))
    (i' : Sound (x' :: (l' ++ d'))) (j' : Sound (y' :: (m' ++ e')))
    (n : s.length = l.length) (n' : t.length = m.length) (nd : τ.length = d.length)
    (de : ctx d = ctx e)
    (a : Akin (x :: (wipes s l ++ wipes τ d)) (x' :: (l' ++ d')))
    (b : Akin (y :: (wipes t m ++ wipes τ e)) (y' :: (m' ++ e')))
    (hl : ctx l = ctx l') (hm : ctx m = ctx m') :
    Akin (z :: (wipes (s ++ t) p ++ wipes τ k)) (z' :: (p' ++ k')) := by
  obtain ⟨p₁,p₂,p₃,p₄,u,c₁,c₂,c₃,c₄,rfl,F⟩ := h
  obtain ⟨q₁,q₂,q₃,q₄,u',c₁',c₂',c₃',c₄',rfl,F'⟩ := h'
  have td := a.head.2
  have te := b.head.2
  simp only [ctx_app,wipes_ctx,hl,hm,List.append_cancel_left_eq] at td te
  obtain ⟨f₁,g₁,hf₁,hg₁,a⟩ := a
  obtain ⟨f₂,g₂,hf₂,hg₂,b⟩ := b
  obtain ⟨ax,a⟩ := List.cons.inj a
  obtain ⟨bx,b⟩ := List.cons.inj b
  obtain ⟨a₁,a₂⟩ := shades_split a (by simpa using hl)
  obtain ⟨b₁,b₂⟩ := shades_split b (by simpa using hm)
  have i := i.tagged inj_even
  have j := j.tagged inj_odd
  have i' := i'.tagged inj_even
  have j' := j'.tagged inj_odd
  simp only [tag_cons,tag_app] at i j i' j'
  have ne : τ.length = e.length := nd.trans (ctx_len de)
  obtain ⟨r,w⟩ := u.shades u' (blend_inj hf₁ hf₂) (blend_inj hg₁ hg₂) (s:=s ++ τ) (t:=t ++ τ)
    (by simp [tag,n,nd]) i j i' j' (shade_even ax) (shade_odd bx)
    (by rw [wipes_app (by simpa [tag] using n),shades_app,shades_app,shades_even a₁,shades_even a₂])
    (by rw [wipes_app (by simpa [tag] using n'),shades_app,shades_app,shades_odd b₁,shades_odd b₂])
  have l₁ := ctx_len c₁
  have l₂ := ctx_len c₂
  have l₃ := ctx_len c₃
  rw [wipes_app (by simp [n,nd,l₁,l₂]),wipes_app (by simp [n,l₁]),wipes_app (by simp [n',l₃])] at w
  obtain ⟨w,w'⟩ := shades_split w (by simp [c₁,c₂,c₁',c₂',hl,td])
  obtain ⟨w₁,w₂⟩ := shades_split w (by simp [c₁,c₁',hl])
  obtain ⟨w₃,w₄⟩ := shades_split w' (by simp [c₃,c₃',hm])
  refine ⟨_,_,blend_inj hf₁ hf₂,blend_inj hg₁ hg₂,?_⟩
  rw [wipes_app (n.trans l₁.symm)]
  simp only [shades_cons,shades_app,r,w₁,w₃]
  rw [F.shades F' w₂ w₄]

/-! ## Two smaller cuts -/

/-- A cut calculation is faithful when it can be repeated on akin rows, also
after blanking truth leaves outside tensors in the contexts. -/
def Faithful (R : Cut) : Prop :=
  ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual → Sound (x :: l) → Sound (y :: m) →
    ∀ {s t : List Mask} {x' l' y' m'}, s.length = l.length → t.length = m.length →
      Sound (x' :: l') → Sound (y' :: m') →
      Akin (x :: wipes s l) (x' :: l') → Akin (y :: wipes t m) (y' :: m') →
      ∃ p' q', R x' l' y' m' p' q' ∧ Akin (wipes s p ++ wipes t q) (p' ++ q')

variable {R : Cut} {u v u' v' : Slot} {F F' : Rows}

theorem Chain.akin (r : Faithful R) (sf : Safe R) (h : Chain R x l y m u v F p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x :: l)) (j : Sound (y :: m)) (o : Sound (u :: v :: F))
    (i' : Sound (x' :: l')) (j' : Sound (y' :: m')) (o' : Sound (u' :: v' :: F'))
    (n : s.length = l.length) (n' : t.length = m.length) (nf : τ.length = F.length)
    (kx : Akin (x :: wipes s l) (x' :: l')) (ky : Akin (y :: wipes t m) (y' :: m'))
    (kz : Akin (u :: v :: wipes τ F) (u' :: v' :: F')) :
    ∃ p' q' e', Chain R x' l' y' m' u' v' F' p' q' e' ∧
      Akin (wipes s p ++ (wipes t q ++ wipes τ e)) (p' ++ (q' ++ e')) := by
  obtain ⟨c,w,d,g,g',hp⟩ := h
  obtain ⟨tx,tl⟩ := kx.wiped
  obtain ⟨ty,tm⟩ := ky.wiped
  obtain ⟨tu,tvf⟩ := kz.head
  simp only [ctx_cons,wipes_ctx,List.cons.injEq] at tvf
  obtain ⟨tv,tf⟩ := tvf
  have a' : u'.ty = x'.ty.dual := by rw [← tu,← tx,a]
  have b' : v'.ty = y'.ty.dual := by rw [← tv,← ty,b]
  obtain ⟨hc,hd,ss⟩ := sf g a i o
  rw [ctx_cons,ctx_cons] at hd
  obtain ⟨hw,hd⟩ := List.cons.inj hd
  have ss := ss.perm List.perm_middle
  obtain ⟨c',r₀,G,K⟩ := r g a i o (s:=s) (t:=Mask.none :: τ) n (by simp [nf]) i' o' kx
    (by simpa using kz)
  obtain ⟨hc',hr',ss'⟩ := sf G a' i' o'
  obtain ⟨w',d',rfl,hw',hd'⟩ := cons_ctx hr'
  have ss' := ss'.perm List.perm_middle
  have K₁ : Akin (w :: wipes (s ++ τ) (c ++ d)) (w' :: (c' ++ d')) := by
    obtain ⟨φ,ψ,hφ,hψ,K⟩ := K
    obtain ⟨K₁,K₂⟩ := shades_split K (by simp [hc,hc',tl])
    simp only [wipes_cons,wipe_none,shades_cons] at K₂
    obtain ⟨K₂,K₃⟩ := List.cons.inj K₂
    refine ⟨φ,ψ,hφ,hψ,?_⟩
    rw [wipes_app (n.trans (ctx_len hc).symm)]
    simp only [shades_cons,shades_app,K₁,K₂,K₃]
  obtain ⟨q',r₁,G',K'⟩ := r g' (hw.trans b) j ss (s:=t) (t:=s ++ τ) n'
    (by simp [n,nf,ctx_len hc,ctx_len hd]) j' ss' ky K₁
  obtain ⟨hq',hr₁,_⟩ := sf G' (hw'.trans b') j' ss'
  obtain ⟨hq,hpe,_⟩ := sf g' (hw.trans b) j ss
  rw [ctx_app,hc'] at hr₁
  obtain ⟨p',e',rfl,hp',_⟩ := split_ctx hr₁
  refine ⟨p',q',e',⟨c',w',d',G,G',hp'⟩,?_⟩
  obtain ⟨φ,ψ,hφ,hψ,K⟩ := K'
  obtain ⟨K₁,K₂⟩ := shades_split K (by simp [hq,hq',tm])
  rw [wipes_app (n.trans (ctx_len hp).symm)] at K₂
  obtain ⟨K₂,K₃⟩ := shades_split K₂ (by simp [hp,hp',tl])
  exact ⟨φ,ψ,hφ,hψ,by simp only [shades_app,K₁,K₂,K₃]⟩

theorem Orders.akin (r : Faithful R) (sf : Safe R) (h : Orders R x l y m u v F p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x :: l)) (j : Sound (y :: m)) (o : Sound (u :: v :: F))
    (i' : Sound (x' :: l')) (j' : Sound (y' :: m')) (o' : Sound (u' :: v' :: F'))
    (n : s.length = l.length) (n' : t.length = m.length) (nf : τ.length = F.length)
    (kx : Akin (x :: wipes s l) (x' :: l')) (ky : Akin (y :: wipes t m) (y' :: m'))
    (kz : Akin (u :: v :: wipes τ F) (u' :: v' :: F')) :
    ∃ p' q' e', Orders R x' l' y' m' u' v' F' p' q' e' ∧
      Akin (wipes s p ++ (wipes t q ++ wipes τ e)) (p' ++ (q' ++ e')) := by
  rcases h with h|h
  · obtain ⟨p',q',e',g,K⟩ := h.akin r sf a b i j o i' j' o' n n' nf kx ky kz
    exact ⟨p',q',e',.inl g,K⟩
  · have kz' : Akin (v :: u :: wipes τ F) (v' :: u' :: F') := by
      obtain ⟨φ,ψ,hφ,hψ,K⟩ := kz
      obtain ⟨K₁,K₂⟩ := List.cons.inj K
      obtain ⟨K₂,K₃⟩ := List.cons.inj K₂
      exact ⟨φ,ψ,hφ,hψ,congrArg₂ List.cons K₂ (congrArg₂ List.cons K₁ K₃)⟩
    obtain ⟨tx,tl⟩ := kx.wiped
    obtain ⟨ty,tm⟩ := ky.wiped
    have ab : u'.ty = x'.ty.dual := by rw [← kz.head.1,← tx,a]
    have bb : v'.ty = y'.ty.dual := by rw [← kz'.head.1,← ty,b]
    obtain ⟨q',p',e',g,K⟩ := h.akin r sf b a j i (o.perm (.swap ..)) j' i' (o'.perm (.swap ..))
      n' n nf ky kx kz'
    refine ⟨p',q',e',.inr g,?_⟩
    obtain ⟨hq,hp,_⟩ := h.safe sf b a j i (o.perm (.swap ..))
    obtain ⟨hq',hp',_⟩ := g.safe sf bb ab j' i' (o'.perm (.swap ..))
    obtain ⟨φ,ψ,hφ,hψ,K⟩ := K
    obtain ⟨K₁,K₂⟩ := shades_split K (by simp [hq,hq',tm])
    obtain ⟨K₂,K₃⟩ := shades_split K₂ (by simp [hp,hp',tl])
    exact ⟨φ,ψ,hφ,hψ,by simp only [shades_app,K₁,K₂,K₃]⟩

theorem Principal.akin {out : Rows} (r : Faithful R) (sf : Safe R)
    (h : Principal R x l d y m e z F out k) (a : z.ty = (conj x.ty y.ty).dual)
    (i : Sound (x :: (l ++ d))) (j : Sound (y :: (m ++ e))) (o : Sound (z :: F))
    (i' : Sound (x' :: (l' ++ d'))) (j' : Sound (y' :: (m' ++ e'))) (o' : Sound (z' :: F'))
    (n : s.length = l.length) (n' : t.length = m.length) (nf : τ.length = F.length)
    (hd : ctx d = ctx F) (he : ctx e = ctx F) (hl : ctx l = ctx l') (hm : ctx m = ctx m')
    (kx : Akin (x :: (wipes s l ++ wipes τ d)) (x' :: (l' ++ d')))
    (ky : Akin (y :: (wipes t m ++ wipes τ e)) (y' :: (m' ++ e')))
    (kz : Akin (z :: wipes τ F) (z' :: F')) :
    ∃ out' k', Principal R x' l' d' y' m' e' z' F' out' k' ∧
      Akin (wipes (s ++ t) out ++ wipes τ k) (out' ++ k') := by
  obtain ⟨u,v,p,q,c₁,c₂,c₃,g,rfl,h,hp,hq,rfl,G,H⟩ := h
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  obtain ⟨tx,tl⟩ := kx.head
  obtain ⟨ty,tm⟩ := ky.head
  obtain ⟨tz,tf⟩ := kz.wiped
  simp only [ctx_app,wipes_ctx,hl,hm,List.append_cancel_left_eq] at tl tm
  rw [par_ty] at tz
  obtain ⟨u',v',tu,tv,rfl⟩ := split_par tz.symm
  have kz' : Akin (u :: v :: wipes τ F) (u' :: v' :: F') := by
    obtain ⟨φ,ψ,hφ,hψ,K⟩ := kz
    obtain ⟨K₁,K₂⟩ := List.cons.inj K
    rw [shade_par,shade_par] at K₁
    obtain ⟨K₁,K₃⟩ := par_inj.mp K₁
    exact ⟨φ,ψ,hφ,hψ,congrArg₂ List.cons K₁ (congrArg₂ List.cons K₃ K₂)⟩
  have ld := ctx_len hd
  have le := ctx_len he
  obtain ⟨P,Q,E,h',K⟩ := h.akin r sf a₁ a₂ i j o.openPar i' j' o'.openPar
    (s:=s ++ τ) (t:=t ++ τ) (by simp [n,nf,ld]) (by simp [n',nf,le]) nf
    (by rw [wipes_app n]; exact kx) (by rw [wipes_app n']; exact ky) kz'
  obtain ⟨hP,hQ,hE,_⟩ := h.safe sf a₁ a₂ i j o.openPar
  obtain ⟨hP',hQ',hE',_⟩ := h'.safe sf (tu.trans (a₁.trans (congrArg dual tx)))
    (tv.trans (a₂.trans (congrArg dual ty))) i' j' o'.openPar
  rw [ctx_app] at hP' hQ'
  obtain ⟨p',c₁',rfl,hp',hc₁'⟩ := split_ctx hP'
  obtain ⟨q',c₂',rfl,hq',hc₂'⟩ := split_ctx hQ'
  simp only [ctx_app,hp,hq,List.append_cancel_left_eq] at hP hQ
  obtain ⟨g',G'⟩ := Fold.exists (l:=c₁') (m:=c₂') (by rw [hc₁',hc₂',← tl,← tm,hd,he])
  obtain ⟨k',H'⟩ := Fold.exists (l:=g') (m:=E) (by rw [G'.types.1,hc₁',hE',← tl,hd,tf])
  refine ⟨_,_,⟨u',v',p',q',c₁',c₂',E,g',rfl,h',hp',hq',rfl,G',H'⟩,?_⟩
  obtain ⟨φ,ψ,hφ,hψ,K⟩ := K
  obtain ⟨K₁,K₂⟩ := shades_split K (by simp [hp,hp',hP,hc₁',hl,tl])
  obtain ⟨K₂,K₃⟩ := shades_split K₂ (by simp [hq,hq',hQ,hc₂',hm,tm])
  rw [wipes_app (n.trans (ctx_len hp).symm)] at K₁
  rw [wipes_app (n'.trans (ctx_len hq).symm)] at K₂
  obtain ⟨K₁,K₄⟩ := shades_split K₁ (by simp [hp,hp',hl])
  obtain ⟨K₂,K₅⟩ := shades_split K₂ (by simp [hq,hq',hm])
  refine ⟨φ,ψ,hφ,hψ,?_⟩
  rw [wipes_app (n.trans (ctx_len hp).symm)]
  simp only [shades_app,K₁,K₂]
  rw [H.shades H' (G.shades G' K₄ K₅) K₃]

end PWS.LKStar.Units.Structural.Compound
