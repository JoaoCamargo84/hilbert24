import ProofsWithoutSyntax.LKStarAgreementSix
import ProofsWithoutSyntax.LKStarAgreementTwin
import ProofsWithoutSyntax.LKStarDerivationCut

/-!
# Example 15: the results of G8b

Every result of G8b on the two proofs of Example 15 is the net with six links.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Example15

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks left right
open PWS.LKStar.Compound
open PWS.LKStar.McKinley.Colour (Ty Has HasS Keep Keeps Cuts Of)
open Perm (Val andVal Addr ASeq NetAt)
open Compound.Cell
open Gentzen (Shuffle)

/-! ## Colours of the inputs -/

/-- The colours of the first net and the two colourings of the second. -/
def κX : ℕ → ℕ | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 3 | _ => 2
def κY (b : Bool) : ℕ → ℕ | 5 => cond b 5 0 | 6 => cond b 1 6 | 7 => cond b 3 2 | _ => 4

abbrev one (c : ℕ) : Ty := .lit {c}

def tyIn (b : Bool) : Ty := .fork (one (cond b 5 0)) (one (cond b 1 6))
def tyX : Ty := .tens (fun _ => .tens tyIn (fun b => one (cond b 3 2))) (fun _ => one 4)
def tyY (b : Bool) : Ty := .fork (.fork (.tens (fun _ => one (cond b 5 0)) (fun _ => one (cond b 1 6)))
  (one (cond b 3 2))) (one 4)
def tyL : Ty := .lit {0,1,4}
def tyT : Ty := .tens (fun _ => one 2) (fun _ => one 3)
def tyD : Ty := .tens tyIn (fun b => .tens (fun _ => one (cond b 3 2)) (fun _ => one 4))

lemma has_one {χ : ℕ → ℕ} {a c i : ℕ} {s : Bool} (h : χ i = c) :
    Has χ (lit a s) (one c) (atom a s i).2 := fun j m => by
  cases Multiset.mem_singleton.mp m; exact h

/-- The cut keeps the colours. -/
theorem main_cuts (n : ℕ) : Cuts (run forest n) {tyX} (Set.range tyY) := by
  refine Colour.cuts_conj rfl (fun _ => ⟨Set.range fun b => .fork (.tens (fun _ => one (cond b 5 0))
    (fun _ => one (cond b 1 6))) (one (cond b 3 2)),{one 4},Set.range_nonempty _,⟨_,rfl⟩,?_,
    Colour.cuts_lit 4,?_⟩) n
  · refine Colour.cuts_conj rfl fun b => ⟨{.tens (fun _ => one (cond b 5 0)) (fun _ => one (cond b 1 6))},
      {one (cond b 3 2)},⟨_,rfl⟩,⟨_,rfl⟩,?_,Colour.cuts_lit _,?_⟩
    · refine Colour.cuts_swap (Colour.cuts_conj rfl fun _ => ⟨{one (cond b 5 0)},{one (cond b 1 6)},
        ⟨_,rfl⟩,⟨_,rfl⟩,Colour.cuts_lit _,Colour.cuts_lit _,?_⟩)
      rintro _ rfl _ rfl; rfl
    · rintro _ rfl _ rfl; exact ⟨b,rfl⟩
  · rintro _ ⟨b,rfl⟩ _ rfl; exact ⟨b,rfl⟩

lemma has_and {χ : ℕ → ℕ} {v w : Val ℕ} {f g : Bool → Ty} (b : Bool) (h : Has χ v.1 (f b) v.2)
    (k : Has χ w.1 (g b) w.2) : Has χ (conj v.1 w.1) (.tens f g) (andVal v w).2 := fun x m => by
  cases Multiset.mem_singleton.mp m; exact ⟨b,h,k⟩

lemma typed_cutX : HasS κX tyX (.hit (cutX 0 1 2 3 4)) := by
  refine .of_hit (fun _ => ⟨fun _ => ⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩) ?_
  refine has_and (v:=inner 0 1 3 4) (w:=atom 0 true 2) true ?_ (has_one rfl)
  intro w m
  rcases Multiset.mem_add.mp m with m|m <;> cases Multiset.mem_singleton.mp m
  · exact ⟨true,has_one (a:=0) (s:=true) (i:=0) rfl,has_one (a:=1) (s:=true) (i:=3) rfl⟩
  · exact ⟨false,has_one (a:=0) (s:=true) (i:=1) rfl,has_one (a:=1) (s:=true) (i:=4) rfl⟩

lemma typed_three : HasS κX tyL (.hit (three 0 1 2)) := by
  refine .of_hit trivial fun i m => ?_
  have : i = 0 ∨ i = 1 ∨ i = 2 := by simpa [three,contract,Expansion.plus,Expansion.one] using m
  rcases this with rfl|rfl|rfl <;> simp [κX]

lemma typed_twin : HasS κX tyT (.hit (twin 4 3)) :=
  .of_hit (fun _ => ⟨trivial,trivial⟩) (has_and (v:=atom 1 false 4) (w:=atom 1 false 3) true
    (has_one rfl) (has_one rfl))

lemma typed_cutY (b : Bool) : HasS (κY b) (tyY b) (.hit (cutY 5 6 7 8)) :=
  .of_hit ⟨⟨fun _ => ⟨trivial,trivial⟩,trivial⟩,trivial⟩
    ⟨⟨has_and (v:=atom 0 false 5) (w:=atom 0 false 6) true (has_one rfl) (has_one rfl),has_one rfl⟩,
      has_one rfl⟩

lemma of_tyD : Of (conj PP QP) tyD := fun _ => ⟨⟨trivial,trivial⟩,fun _ => ⟨trivial,trivial⟩⟩

lemma typed_dee (b : Bool) : HasS (κY b) tyD (.hit (dee 5 6 7 8)) :=
  .of_hit of_tyD (has_and (v:=both (atom 0 true 5) (atom 0 true 6))
    (w:=andVal (atom 1 true 7) (atom 0 true 8)) b ⟨has_one rfl,has_one rfl⟩
    (has_and (v:=atom 1 true 7) (w:=atom 0 true 8) true (has_one rfl) (has_one rfl)))

/-! ## Two presentations of one proof -/

lemma has_unname {ι : Type} {χ : ℕ → ℕ} (r : ι → ℕ) {A : Formula} {τ : Ty} {t : Tree ι A}
    (h : Has χ A τ (Tree.rename r A t)) : Has (χ ∘ r) A τ t := by
  induction A generalizing τ with
  | lit =>
    cases τ <;> try exact h.elim
    exact fun i m => h (r i) (Multiset.mem_map_of_mem r m)
  | conj A B i j =>
    cases τ <;> try exact h.elim
    intro w m
    obtain ⟨b,p,q⟩ := h _ (Multiset.mem_map_of_mem _ m)
    exact ⟨b,i p,j q⟩
  | disj A B i j =>
    cases τ <;> cases t <;> try exact h.elim
    · exact i h
    · exact j h
    · exact ⟨i h.1,j h.2⟩

lemma has_unnamed {ι : Type} {χ : ℕ → ℕ} (r : ι → ℕ) {τ : Ty} {x : Cell ι} (h : HasS χ τ (x.rename r)) :
    HasS (χ ∘ r) τ x := by
  cases x with
  | gap => exact .empty h.shape
  | hit v => exact .of_hit h.shape (has_unname r (h.has _ rfl))

lemma fit_unnamed (g : ℕ → ℕ) (x : Slot) : Fit (x.rename g) x := by
  cases x with
  | gap => exact .refl _
  | hit v => exact .on (fitTree_named _ _)

lemma girth_rename (g : ℕ → ℕ) (x : Slot) : girth (x.rename g) = girth x := by
  cases x with
  | gap => rfl
  | hit v =>
    obtain ⟨A,t⟩ := v
    cases A with
    | lit | conj => exact Multiset.card_map _ _
    | disj => rfl

theorem presented {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l₀ l : Rows} (v₀ : View X zs l₀)
    (v : View X zs l) (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (s₀ : Sound l₀) (s : Sound l) :
    (Fitted l₀ l ∧ List.Forall₂ (fun a b => girth b = girth a) l₀ l) ∧ ∀ κ, ∃ κ', Keeps {κ} κ' l₀ l := by
  obtain ⟨φ,ψ,-,iψ,h⟩ := view_names v v₀ hi e s s₀
  have base : List.Forall₂ (fun x y => Cell.rename φ y = Cell.rename ψ x) l₀ l := by
    clear * - h
    induction l₀ generalizing l with
    | nil => cases l <;> [exact .nil; cases h]
    | cons x l₀ ih =>
      cases l with
      | nil => cases h
      | cons y l =>
        obtain ⟨a,b⟩ := List.cons.inj h
        exact .cons a (ih b)
  refine ⟨⟨base.imp fun x y e => ((Fit.refl x).rename ψ).trans (e ▸ fit_unnamed φ y),
    base.imp fun x y e => by rw [← girth_rename φ y,e,girth_rename]⟩,fun κ => ?_⟩
  obtain ⟨g,hg⟩ := iψ.hasLeftInverse
  refine ⟨(κ ∘ g) ∘ φ,base.imp fun x y e => ⟨?_,fun τ k => ?_⟩⟩
  · rw [← ty_rename φ y,e,ty_rename]
  · refine has_unnamed φ (e ▸ HasS.rename ψ ?_)
    have : (κ ∘ g) ∘ ψ = κ := funext fun i => congrArg κ (hg i)
    rw [this]; exact k κ rfl

/-! ## Coloured rows -/

/-- Each positive leaf of the third root has at most one wire. -/
def Lean : (A : Formula) → Tree ℕ A → Prop
  | .lit _ s, t => s = true → (Expansion.terms t).card ≤ 1
  | .conj A B, t => ∀ w ∈ Expansion.terms t, Lean A w.1 ∧ Lean B w.2
  | .disj A _, .left s => Lean A s
  | .disj _ B, .right s => Lean B s
  | .disj A B, .both s t => Lean A s ∧ Lean B t

lemma lean_tight {A : Formula} {t : Tree ℕ A} (h : TightTree A t) : Lean A t := by
  induction A with
  | lit => exact fun _ => h
  | conj A B i j => exact fun w m => ⟨i (h.1 w m).1,j (h.1 w m).2⟩
  | disj A B i j =>
    cases t with
    | left => exact i h
    | right => exact j h
    | both => exact ⟨i h.1,j h.2⟩

lemma in_lit {a : ℕ} {b : Bool} {T : Tree ℕ (lit a b)} {u : Token ℕ} :
    u ∈ supp (lit a b) T ↔ ∃ i ∈ Expansion.terms T, u = (i,b) := by
  rw [supp_lit,Multiset.mem_map]
  exact exists_congr fun i => and_congr_right' eq_comm

lemma in_conj {A B : Formula} {T : Tree ℕ (conj A B)} {u : Token ℕ} :
    u ∈ supp (conj A B) T ↔ ∃ w ∈ Expansion.terms T, u ∈ supp A w.1 ∨ u ∈ supp B w.2 := by
  rw [supp_conj,Multiset.mem_bind]
  exact exists_congr fun w => and_congr_right' Multiset.mem_add

lemma toks_neg {a : ℕ} {T : Expansion ℕ} {u : Token ℕ}
    (h : u ∈ (Cell.hit ⟨lit a false,T⟩ : Slot).draw.support) : ∃ i ∈ T.terms, u = (i,false) :=
  in_lit (a:=a).mp h

lemma toks_two {T : Expansion (Leaf × Leaf)} {u : Token ℕ}
    (h : u ∈ (Cell.hit ⟨conj (lit 1 false) (lit 1 false),T⟩ : Slot).draw.support) :
    ∃ w ∈ T.terms, u.2 = false ∧ (u.1 ∈ w.1.terms ∨ u.1 ∈ w.2.terms) := by
  obtain ⟨w,m,h⟩ := in_conj.mp h
  rcases h with h|h <;> obtain ⟨i,k,rfl⟩ := in_lit.mp h
  · exact ⟨w,m,rfl,.inl k⟩
  · exact ⟨w,m,rfl,.inr k⟩

/-- A sound row with these colours is the net with six links. -/
theorem six_of {χ : ℕ → ℕ} {x₁ x₂ x₃ : Slot} (s : Sound [x₁,x₂,x₃]) (t₁ : x₁.ty = lit 0 false)
    (t₂ : x₂.ty = conj (lit 1 false) (lit 1 false)) (t₃ : x₃.ty = conj PP QP)
    (h₁ : HasS χ tyL x₁) (h₂ : HasS χ tyT x₂) (h₃ : HasS χ tyD x₃) (f : Fit (.hit (twin 4 3)) x₂)
    (o : ∀ v, x₃ = .hit v → Lean v.1 v.2) :
    ∃ t : ℕ → ℕ, Function.Injective t ∧ [x₁,x₂,x₃] = tag t six := by
  have pr : ∀ u ∈ ends [x₁,x₂,x₃], Ports.flip u ∈ ends [x₁,x₂,x₃] := s.raw.choose_spec.paired
  have none₁ : ∀ {i}, (i,true) ∉ x₁.draw.support := by
    intro i h
    cases x₁ with
    | gap => exact Multiset.notMem_zero _ h
    | hit v =>
      obtain ⟨A,T⟩ := v
      obtain rfl : A = _ := t₁
      obtain ⟨_,_,e⟩ := toks_neg h; cases e
  have none₂ : ∀ {i}, (i,true) ∉ x₂.draw.support := by
    intro i h
    cases x₂ with
    | gap => exact Multiset.notMem_zero _ h
    | hit v =>
      obtain ⟨A,T⟩ := v
      obtain rfl : A = _ := t₂
      obtain ⟨_,_,e,_⟩ := toks_two h; cases e
  have mem {u} : u ∈ ends [x₁,x₂,x₃] ↔ u ∈ x₁.draw.support ∨ u ∈ x₂.draw.support ∨ u ∈ x₃.draw.support := by
    rw [Twin.mem_row]; simp
  cases x₃ with
  | gap =>
    exfalso
    obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ s.ne
    obtain ⟨⟨i,b⟩,hu⟩ := Twin.draw_live (v:=v)
    have m : (i,b) ∈ ends _ := Twin.mem_row.mpr ⟨_,live_mem.mp m,hu⟩
    have m' := pr _ m
    have n₃ : ∀ {A} {u : Token ℕ}, u ∉ (Cell.gap A : Slot).draw.support := fun h => Multiset.notMem_zero _ h
    cases b
    · exact (mem.mp m').elim none₁ fun h => h.elim none₂ n₃
    · exact (mem.mp m).elim none₁ fun h => h.elim none₂ n₃
  | hit D =>
  obtain ⟨A,D⟩ := D
  obtain rfl : A = _ := t₃
  have hD : Has χ (conj PP QP) tyD D := h₃.has _ rfl
  have tight : Lean (conj PP QP) D := o _ rfl
  obtain ⟨w,mw⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty D)
  obtain ⟨v,mv⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty w.2)
  obtain ⟨b,-,hw⟩ := hD w mw
  obtain ⟨_,hq,hp⟩ := hw v mv
  have inside {i : ℕ} (h : i ∈ v.1.terms ∨ i ∈ v.2.terms) :
      (i,true) ∈ (Cell.hit ⟨conj PP QP,D⟩ : Slot).draw.support :=
    in_conj.mpr ⟨w,mw,.inr (in_conj.mpr ⟨v,mv,h.imp (fun h => in_lit.mpr ⟨i,h,rfl⟩)
      fun h => in_lit.mpr ⟨i,h,rfl⟩⟩)⟩
  have pos₃ : ∀ {i}, (i,false) ∉ (Cell.hit ⟨conj PP QP,D⟩ : Slot).draw.support := by
    intro i h
    obtain ⟨w,_,h|h⟩ := in_conj.mp h
    · rw [supp_pick] at h
      obtain ⟨_,_,e⟩ := Multiset.mem_map.mp h; cases e
    · obtain ⟨v,_,h|h⟩ := in_conj.mp h <;> obtain ⟨_,_,e⟩ := in_lit.mp h <;> cases e
  have mate {i} (h : i ∈ v.1.terms ∨ i ∈ v.2.terms) :
      (i,false) ∈ x₁.draw.support ∨ (i,false) ∈ x₂.draw.support :=
    (mem.mp (pr (i,true) (mem.mpr (.inr (.inr (inside h)))))).imp id fun h => h.resolve_right pos₃
  have col₁ {i} (h : (i,false) ∈ x₁.draw.support) : χ i = 0 ∨ χ i = 1 ∨ χ i = 4 := by
    cases x₁ with
    | gap => exact (Multiset.notMem_zero _ h).elim
    | hit u =>
      obtain ⟨A,T⟩ := u
      obtain rfl : A = _ := t₁
      obtain ⟨_,m,e⟩ := toks_neg h
      cases e
      exact h₁.has _ rfl i m
  have col₂ {i} (h : (i,false) ∈ x₂.draw.support) : χ i = 2 ∨ χ i = 3 := by
    cases x₂ with
    | gap => exact (Multiset.notMem_zero _ h).elim
    | hit u =>
      obtain ⟨A,T⟩ := u
      obtain rfl : A = _ := t₂
      obtain ⟨w,m,-,e⟩ := toks_two h
      obtain ⟨_,a,b⟩ := h₂.has _ rfl w m
      exact e.imp (a i) (b i)
  obtain ⟨q,mq⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty v.1)
  obtain ⟨p,mp⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty v.2)
  have cq : χ q = cond b 3 2 := hq q mq
  have cp : χ p = 4 := hp p mp
  have l₂ : (q,false) ∈ x₂.draw.support := (mate (.inl mq)).resolve_left fun h => by
    have := col₁ h; cases b <;> simp_all
  have l₁ : (p,false) ∈ x₁.draw.support := (mate (.inr mp)).resolve_right fun h => by
    have := col₂ h; omega
  cases x₁ with
  | gap => exact (Multiset.notMem_zero _ l₁).elim
  | hit L =>
  cases x₂ with
  | gap => exact (Multiset.notMem_zero _ l₂).elim
  | hit T =>
  obtain ⟨A,L⟩ := L
  obtain rfl : A = _ := t₁
  cases f with | on f =>
  rename_i T
  obtain ⟨bound,few⟩ := f
  have few : (Expansion.terms T).card ≤ 1 := few ⟨rfl,rfl⟩
  obtain ⟨⟨a,c⟩,hT⟩ := Multiset.card_eq_one.mp (le_antisymm few (Multiset.card_pos.mpr (Expansion.nonempty T)))
  obtain ⟨u,mu,fa,fc⟩ := bound (a,c) (by rw [hT]; exact Multiset.mem_singleton_self _)
  cases Multiset.mem_singleton.mp mu
  obtain ⟨α,rfl⟩ := one_of (S:=a) fa
  obtain ⟨γ,rfl⟩ := one_of (S:=c) fc
  obtain rfl : T = Expansion.one (Expansion.one α,Expansion.one γ) := by cases T; cases hT; rfl
  refine Dyed.six (χ:=χ) (L:=L) (D:=D) ⟨?_,?_,?_,?_⟩ s
  · exact fun i m => h₁.has _ rfl i m
  · intro w m
    obtain ⟨_,a,b⟩ := h₂.has _ rfl w m
    exact ⟨a,b⟩
  · intro w m
    obtain ⟨b,a,k⟩ := hD w m
    refine ⟨b,a,fun v n => ?_⟩
    obtain ⟨_,c,d⟩ := k v n
    exact ⟨c,d⟩
  · intro w m
    obtain ⟨a,b⟩ := tight w m
    refine ⟨fun c e => ?_,fun c e => ?_,fun v n => ⟨(b v n).1 rfl,(b v n).2 rfl⟩⟩
    · rw [e] at a; exact a rfl
    · rw [e] at a; exact a rfl

end PWS.LKStar.McKinley.Example15
