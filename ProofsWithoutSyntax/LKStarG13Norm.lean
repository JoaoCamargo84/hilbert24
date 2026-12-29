import ProofsWithoutSyntax.LKStarG12Traverse

/-!
# G13 E2: the traversal of G8b in normal form

The rules of `Sweep` admit loops: a blank row can be added and then merged with another row. `Norm`
adds blank rows freely and lets the other rules act on rows in use. Every such rule makes the marks
smaller (`load`), so `Norm` is a recursion of bounded depth. `norm_iff` says that nothing is lost.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound.Side

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Val Val.toks)
open Cell

variable {σ τ δ : Plan} {l l' m m' d e p q k f r v xs zs : Rows} {x y z u a b c : Slot} {R : Cut}
  {A B : Formula} {w w' t t' : Marks} {s : Piece} {n : ℕ}

/-! ## Blank rows can be deleted -/

/-- A blank row is deleted. -/
def Gone (xs zs : Rows) : Prop := ∃ B, xs = [gap B] ∧ zs = []

lemma sum_gaps {B C : Formula} (h : AddCell (gap B) (gap C) (x : Slot)) : x = gap B := by
  obtain rfl : B = C := h.types.1
  exact add_unique h (AddCell.left (gap B))

theorem gone_law : Law Gone where
  blank := by rintro _ _ ⟨B,rfl,rfl⟩; exact ⟨B,rfl,rfl⟩
  tag := by rintro _ _ f ⟨B,rfl,rfl⟩; exact ⟨B,rfl,rfl⟩
  fold := by
    rintro _ _ ys ws us ⟨B,rfl,rfl⟩ ⟨C,rfl,rfl⟩ _ _ F
    cases F with | cons a F =>
    cases F
    exact ⟨[],.nil,B,by rw [sum_gaps a],rfl⟩
  slice := by
    rintro _ _ us K ⟨B,rfl,rfl⟩ s
    cases s with | cons a s =>
    cases s
    exact ⟨[],.nil,B,by rw [slice_gap a],rfl⟩
  balance := by rintro _ _ K ⟨B,rfl,rfl⟩; simp [Balanced,Cell.need]

lemma gone_one : ∀ xs zs, Gone xs zs → ∃ c, xs = [c] := by rintro _ _ ⟨B,rfl,_⟩; exact ⟨_,rfl⟩

lemma gone_cases (h : Pt Gone [s] [x] v) :
    (s = .keep x.ty ∧ v = [x]) ∨ s = .block [x.ty] [] ∧ v = [] ∧ x = gap x.ty := by
  rcases h.cases_one gone_one with h|⟨Δ,rfl,rfl,B,e,rfl⟩
  · exact .inl h
  · obtain rfl := (List.cons.inj e).1
    exact .inr ⟨rfl,rfl,rfl⟩

lemma gone_block (B : Formula) : Pt Gone [.block [B] []] [gap B] [] :=
  block_one ⟨B,rfl,rfl⟩ rfl rfl

lemma block_gone {Δ : Seq} (h : Pt Gone [.block [B] Δ] [x] v) : x = gap B ∧ v = [] := by
  rcases gone_cases h with ⟨e,_⟩|⟨e,h',k⟩
  · cases e
  · obtain ⟨e,_⟩ := Piece.block.inj e
    obtain rfl := (List.cons.inj e).1
    exact ⟨k,h'⟩

theorem gone_reverse : Reverse Gone where
  one := gone_one _ _
  prime := by
    rintro c c' zs h ⟨B,e,_⟩ _
    obtain rfl := (List.cons.inj e).1
    rcases h with ⟨_,_,_,h⟩|⟨_,_,h⟩ <;> cases h
  gap := by rintro B zs ⟨C,e,rfl⟩ R A z f w l d h; exact h
  par := by
    rintro x y zs ⟨B,e,rfl⟩
    obtain ⟨C,D,rfl,rfl,rfl⟩ := par_gap (List.cons.inj e).1
    refine ⟨_,_,[],[],gone_block C,gone_block D,fun {x' y' xs' ys'} hx hy => ?_⟩
    obtain ⟨rfl,rfl⟩ := block_gone hx
    obtain ⟨rfl,rfl⟩ := block_gone hy
    exact ⟨[],⟨_,rfl,rfl⟩,rfl,fun _ h => h⟩
  sum := by
    rintro x y u zs h ⟨B,e,rfl⟩
    obtain rfl := (List.cons.inj e).1
    obtain ⟨rfl,rfl⟩ := add_gap h
    refine ⟨_,_,[],[],gone_block B,gone_block B,fun {x' y' u' xs' ys'} h' hx hy => ?_⟩
    obtain ⟨rfl,rfl⟩ := block_gone hx
    obtain ⟨rfl,rfl⟩ := block_gone hy
    exact ⟨[],⟨B,by rw [sum_gaps h'],rfl⟩,rfl,fun _ h => h⟩

/-- The calculation does not see blank rows. -/
theorem gone_pass (n : ℕ) : Pass Gone (run forest n) := Moves.run (.inl gone_reverse) gone_law n

/-! ## The size of the marks -/

/-- A row in use weighs more than any parts it can be divided into. -/
def bulk : Slot → ℕ
  | gap _ => 0
  | hit v => Image.weight v

def load (w : Marks) : ℕ := (w.map fun x => bulk x.1).sum

@[simp] lemma bulk_gap : bulk (gap B) = 0 := rfl
@[simp] lemma load_nil : load [] = 0 := rfl
@[simp] lemma load_cons {o : Bool} : load ((x,o)::w) = bulk x + load w := List.sum_cons
@[simp] lemma load_app : load (w ++ t) = load w + load t := by simp [load]
lemma load_perm (h : w.Perm t) : load w = load t := (h.map _).sum_eq

@[simp] lemma load_blanks (Δ : Seq) : load (quiet (blanks Δ)) = 0 := by
  induction Δ with
  | nil => rfl
  | cons B Δ i => exact (load_cons (o:=false)).trans (by rw [bulk_gap,zero_add]; exact i)

lemma bulk_pos (h : x.val ≠ none) : 0 < bulk x := by
  cases x with
  | gap => exact (h rfl).elim
  | hit v => exact weight_pos v

lemma bulk_par (h : x.val ≠ none ∨ y.val ≠ none) : bulk x + bulk y < bulk (par x y) := by
  cases x with
  | gap A =>
    cases y with
    | gap B => exact (h.elim (· rfl) (· rfl)).elim
    | hit b => simpa [bulk,par] using weight_right A b
  | hit a =>
    cases y with
    | gap B => simpa [bulk,par] using weight_left a B
    | hit b => exact weight_both a b

lemma bulk_add (hx : x.val ≠ none) (hy : y.val ≠ none) (h : AddCell x y u) :
    bulk x + bulk y < bulk u ∧ u.val ≠ none := by
  cases h with
  | left => exact (hx rfl).elim
  | right => exact (hy rfl).elim
  | plus A s t =>
    refine ⟨?_,by simp [Cell.val]⟩
    have hs := toks_pos (⟨A,s⟩ : Val ℕ)
    have ht := toks_pos (⟨A,t⟩ : Val ℕ)
    have e : Val.toks (⟨A,Atomic.glue A s t⟩ : Val ℕ) = Val.toks (⟨A,s⟩ : Val ℕ) +
        Val.toks (⟨A,t⟩ : Val ℕ) := by
      have := Atomic.extract_glue A s t
      simp only [Val.toks,this,support_merge]
    simp only [bulk,Image.weight,e,Multiset.card_add,Nat.add_mul]
    omega

lemma bulk_join (a b : Val ℕ) : bulk (hit a) + bulk (hit b) < bulk (hit (Perm.andVal a b)) := by
  have := cost_and a b [] []
  simpa [bulk,cost] using this

/-! ## The normal form -/

/-- One rule other than the blank rows, with premises in S. -/
inductive Step (S : Marks → Rows → Rows → Prop) (R : Cut) (A : Formula) (z : Slot) (f : Rows) :
    Marks → Rows → Rows → Prop
  | ax (a i : ℕ) : Step S R A z f [(hit (atom a false i),false),(hit (atom a true i),false)]
      [hit (atom a false i),hit (atom a true i)] (blanks (ctx f))
  | plugL {a : ℕ} (i : ℕ) : lit a false = A →
      Step S R A z f [(hit (atom a false i),true),(hit (atom a true i),false)] [z] f
  | plugR {a : ℕ} (i : ℕ) : lit a true = A →
      Step S R A z f [(hit (atom a false i),false),(hit (atom a true i),true)] [z] f
  | par {x y a b : Slot} {w : Marks} {l d : Rows} : x.val ≠ none ∨ y.val ≠ none →
      S ((x,false)::(y,false)::w) (a::b::l) d →
      Step S R A z f ((par x y,false)::w) (par a b::l) d
  | sum {x y u a b c : Slot} {w : Marks} {l d : Rows} : x.val ≠ none → y.val ≠ none →
      AddCell x y u → AddCell a b c → S ((x,false)::(y,false)::w) (a::b::l) d →
      Step S R A z f ((u,false)::w) (c::l) d
  | split {x y u : Slot} {w : Marks} {l d : Rows} : x.val ≠ none → y.val ≠ none →
      AddCell x y u → S ((x,true)::(y,true)::w) l d → Step S R A z f ((u,true)::w) l d
  | mix {w t : Marks} {l m d e p k : Rows} : S w l d → S t m e → Parallel l d m e p k →
      Step S R A z f (w ++ t) p k
  | tensor {a b : Val ℕ} {x y u : Slot} {w t : Marks} {l m d e p k : Rows} :
      S ((hit a,false)::w) (x::l) d → S ((hit b,false)::t) (y::m) e → Rejoin x l d y m e u p k →
      Step S R A z f ((hit (Perm.andVal a b),false)::(w ++ t)) (u::p) k
  | fire {a b : Val ℕ} {x y : Slot} {w t : Marks} {l m d e p k : Rows} : conj a.1 b.1 = A →
      S ((hit a,false)::w) (x::l) d → S ((hit b,false)::t) (y::m) e → Principal R x l d y m e z f p k →
      Step S R A z f ((hit (Perm.andVal a b),true)::(w ++ t)) p k

/-- At most n rules above each other. Between two rules rows are permuted and blank rows added. -/
def Norm (R : Cut) (A : Formula) (z : Slot) (f : Rows) : ℕ → Marks → Rows → Rows → Prop
  | 0 => fun _ _ _ => False
  | n+1 => fun w p k => ∃ (t : Marks) (l : Rows) (Δ : Seq),
      Route (t ++ quiet (blanks Δ)) w (l ++ blanks Δ) p ∧ Step (Norm R A z f n) R A z f t l k

lemma Step.mono {S S' : Marks → Rows → Rows → Prop} (h : Step S R A z f w p k)
    (i : ∀ w p k, S w p k → S' w p k) : Step S' R A z f w p k := by
  cases h with
  | ax a j => exact .ax a j
  | plugL j e => exact .plugL j e
  | plugR j e => exact .plugR j e
  | par o h => exact .par o (i _ _ _ h)
  | sum o o' a b h => exact .sum o o' a b (i _ _ _ h)
  | split o o' a h => exact .split o o' a (i _ _ _ h)
  | mix h h' r => exact .mix (i _ _ _ h) (i _ _ _ h') r
  | tensor h h' r => exact .tensor (i _ _ _ h) (i _ _ _ h') r
  | fire e h h' r => exact .fire e (i _ _ _ h) (i _ _ _ h') r

lemma Norm.succ : ∀ {n w p k}, Norm R A z f n w p k → Norm R A z f (n+1) w p k
  | 0,_,_,_,h => h.elim
  | n+1,_,_,_,⟨t,l,Δ,r,h⟩ => ⟨t,l,Δ,r,h.mono fun _ _ _ => Norm.succ (n:=n)⟩

lemma Norm.le {n n' : ℕ} (h : Norm R A z f n w p k) (i : n ≤ n') : Norm R A z f n' w p k := by
  induction i with
  | refl => exact h
  | step _ j => exact j.succ

/-! ## Nothing new -/

lemma sweep_blanks (s : Typed R) (hz : z.ty = A.dual) (h : Sweep forest R A z f w p k) (Δ : Seq) :
    Sweep forest R A z f (w ++ quiet (blanks Δ)) (p ++ blanks Δ) k := by
  have g : Sweep forest R A z f (quiet (blanks Δ) ++ w) (blanks Δ ++ p) k := by
    induction Δ with
    | nil => exact h
    | cons B Δ i => exact .gap B i
  exact .perm (route_comm (by simp) (sweep_types s hz h).1) g

theorem Norm.sweep (s : Typed R) (hz : z.ty = A.dual) (h : Norm R A z f n w p k) :
    Sweep forest R A z f w p k := by
  induction n generalizing w p k with
  | zero => exact h.elim
  | succ n i =>
    obtain ⟨t,l,Δ,r,h⟩ := h
    refine .perm r (sweep_blanks s hz ?_ Δ)
    cases h with
    | ax a j => exact .ax a j
    | plugL j e => exact .plugL j e
    | plugR j e => exact .plugR j e
    | par o h => exact .par (i h)
    | sum o o' a b h => exact .sum a b (i h)
    | split o o' a h => exact .split a (i h)
    | mix h h' r => exact .mix (i h) (i h') r
    | tensor h h' r => exact .tensor (i h) (i h') r
    | fire e h h' r => exact .fire e (i h) (i h') r

lemma Norm.types (s : Typed R) (hz : z.ty = A.dual) (h : Norm R A z f n w p k) :
    ctx p = ctx (stay w) := (sweep_types s hz (h.sweep s hz)).1

/-! ## Closure -/

lemma route_perm (h : Route w t l m) : w.Perm t := by
  obtain ⟨a,b,p,_,rfl,rfl,_,_⟩ := h; exact p.map _

lemma Norm.route (h : Norm R A z f n w p k) (r : Route w t p q) : Norm R A z f n t q k := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    obtain ⟨t',l,Δ,r',h⟩ := h
    exact ⟨t',l,Δ,route_trans r' r,h⟩

lemma Norm.step (s : Typed R) (hz : z.ty = A.dual) (h : Step (Norm R A z f n) R A z f w p k) :
    Norm R A z f (n+1) w p k := by
  -- first the types of the conclusion
  have key : Sweep forest R A z f w p k := by
    have i := fun {w p k} (h : Norm R A z f n w p k) => h.sweep s hz
    cases h with
    | ax a j => exact .ax a j
    | plugL j e => exact .plugL j e
    | plugR j e => exact .plugR j e
    | par o h => exact .par (i h)
    | sum o o' a b h => exact .sum a b (i h)
    | split o o' a h => exact .split a (i h)
    | mix h h' r => exact .mix (i h) (i h') r
    | tensor h h' r => exact .tensor (i h) (i h') r
    | fire e h h' r => exact .fire e (i h) (i h') r
  exact ⟨w,p,[],by simpa [quiet,blanks] using route_refl (sweep_types s hz key).1,h⟩

lemma Norm.blank (s : Typed R) (hz : z.ty = A.dual) (h : Norm R A z f n w p k) (B : Formula) :
    Norm R A z f n ((gap B,false)::w) (gap B::p) k := by
  have e := h.types s hz
  cases n with
  | zero => exact h.elim
  | succ n =>
    obtain ⟨t,l,Δ,r,h⟩ := h
    refine ⟨t,l,Δ ++ [B],?_,h⟩
    have r₁ := route_app r (route_refl (w:=[(gap B,false)]) (l:=[gap B]) rfl)
    have r₂ := route_comm (w:=w) (l:=p) (t:=[(gap B,false)]) (m:=[gap B]) e rfl
    have := route_trans r₁ r₂
    simpa [quiet,blanks,List.append_assoc] using this

/-- Marked rows are in use. -/
lemma Norm.marked (h : Norm R A z f n w p k) : ∀ x, (x,true) ∈ w → x.val ≠ none := by
  induction n generalizing w p k with
  | zero => exact h.elim
  | succ n i =>
    obtain ⟨t,l,Δ,r,h⟩ := h
    intro x m
    have m := (route_perm r).mem_iff.mpr m
    rcases List.mem_append.mp m with m|m
    swap
    · obtain ⟨_,_,e⟩ := List.mem_map.mp m; cases e
    cases h with
    | ax => simp at m
    | plugL => simp at m; subst m; simp [Cell.val]
    | plugR => simp at m; subst m; simp [Cell.val]
    | par o h => exact i h x (by simpa using m)
    | sum o o' a b h => exact i h x (by simpa using m)
    | split o o' a h =>
      rcases List.mem_cons.mp m with e|m
      · obtain rfl := (Prod.mk.inj e).1; exact (bulk_add o o' a).2
      · exact i h x (by simp [m])
    | mix h h' =>
      rcases List.mem_append.mp m with m|m
      · exact i h x m
      · exact i h' x m
    | tensor h h' =>
      rcases List.mem_append.mp (by simpa using m) with m|m
      · exact i h x (by simp [m])
      · exact i h' x (by simp [m])
    | fire e h h' =>
      rcases List.mem_cons.mp m with e|m
      · obtain rfl := (Prod.mk.inj e).1; simp [Cell.val]
      · rcases List.mem_append.mp m with m|m
        · exact i h x (by simp [m])
        · exact i h' x (by simp [m])

/-- There is a row in use. -/
lemma Norm.pos (h : Norm R A z f n w p k) : 0 < load w := by
  induction n generalizing w p k with
  | zero => exact h.elim
  | succ n i =>
    obtain ⟨t,l,Δ,r,h⟩ := h
    rw [← load_perm (route_perm r),load_app,load_blanks,add_zero]
    have atom_ (a s j) : 0 < bulk (hit (atom a s j)) := bulk_pos (by simp [Cell.val])
    cases h with
    | ax a j => rw [load_cons]; exact Nat.add_pos_left (atom_ ..) _
    | plugL => rw [load_cons]; exact Nat.add_pos_left (atom_ ..) _
    | plugR => rw [load_cons]; exact Nat.add_pos_left (atom_ ..) _
    | par o h => rw [load_cons]; exact Nat.add_pos_left (Nat.zero_lt_of_lt (bulk_par o)) _
    | sum o o' a b h => rw [load_cons]; exact Nat.add_pos_left (bulk_pos (bulk_add o o' a).2) _
    | split o o' a h => rw [load_cons]; exact Nat.add_pos_left (bulk_pos (bulk_add o o' a).2) _
    | mix h h' => rw [load_app]; exact Nat.add_pos_left (i h) _
    | tensor h h' => rw [load_cons]; exact Nat.add_pos_left (bulk_pos (by simp [Cell.val])) _
    | fire e h h' => rw [load_cons]; exact Nat.add_pos_left (bulk_pos (by simp [Cell.val])) _

/-! ## Nothing is lost -/

lemma gone_keep (h : Pt Gone [s] [x] v) (o : x.val ≠ none) : s = .keep x.ty ∧ v = [x] := by
  rcases gone_cases h with h|⟨_,_,e⟩
  · exact h
  · rw [e] at o; exact (o rfl).elim

/-- **Every traversal has a normal form**, also after the deletion of blank rows. -/
theorem norm_of (s₀ : Typed R) (P : Pass Gone R) (hz : z.ty = A.dual)
    (h : Sweep forest R A z f w l d) (g : Mk Gone σ w w') :
    ∃ l', Pt Gone σ l l' ∧ Norm R A z f (load w') w' l' d := by
  have up {n w w₁ l d} (h : Step (Norm R A z f n) R A z f w l d) (e : n < load w₁) (e' : w = w₁) :
      Norm R A z f (load w₁) w₁ l d := by
    subst e'
    exact (Norm.step s₀ hz h).le e
  induction h generalizing σ w' with
  | ax a i =>
    cases g with | un p g =>
    cases g with | un p' g =>
    cases g
    obtain ⟨rfl,rfl⟩ := gone_keep p (by simp [forest,Cell.val])
    obtain ⟨rfl,rfl⟩ := gone_keep p' (by simp [forest,Cell.val])
    refine ⟨_,.keep rfl (.keep rfl .nil),up (n:=0) (.ax a i) ?_ rfl⟩
    exact Nat.add_pos_left (bulk_pos (by simp [forest,Cell.val])) _
  | plugL i e =>
    cases g with | mark g =>
    cases g with | un p g =>
    cases g
    obtain ⟨rfl,rfl⟩ := gone_keep p (by simp [forest,Cell.val])
    subst A
    refine ⟨_,.keep hz .nil,up (n:=0) (.plugL i rfl) ?_ rfl⟩
    exact Nat.add_pos_left (bulk_pos (by simp [forest,Cell.val])) _
  | plugR i e =>
    cases g with | un p g =>
    cases g with | mark g =>
    cases g
    obtain ⟨rfl,rfl⟩ := gone_keep p (by simp [forest,Cell.val])
    subst A
    refine ⟨_,.keep hz .nil,up (n:=0) (.plugR i rfl) ?_ rfl⟩
    exact Nat.add_pos_left (bulk_pos (by simp [forest,Cell.val])) _
  | perm r _ i =>
    obtain ⟨a,b,p,h,rfl,rfl,rfl,rfl⟩ := r
    obtain ⟨σ₀,w₀,g₀,k⟩ := perm_mk p h g
    obtain ⟨l₀,h₀,j⟩ := i g₀
    obtain ⟨m',h₁,r⟩ := k _ h₀
    exact ⟨m',h₁,load_perm (route_perm r) ▸ j.route r⟩
  | gap B _ i =>
    cases g with | un p g =>
    obtain ⟨l',h',j⟩ := i g
    rcases gone_cases p with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩
    · refine ⟨_,.keep rfl h',?_⟩
      have := j.blank s₀ hz B
      simpa [quiet] using this
    · exact ⟨_,Pt.app (gone_block B) h',j⟩
  | @par x y a b w l d j i =>
    have ty := (sweep_types s₀ hz j).1
    simp only [stay_false,ctx_cons,List.cons.injEq] at ty
    cases g with | @un _ s σ v _ w₁ p g =>
    change Pt Gone [s] [Compound.par x y] v at p
    by_cases o : x.val ≠ none ∨ y.val ≠ none
    · have o' : (Compound.par x y).val ≠ none := by
        cases x <;> cases y <;> simp_all [Compound.par,Cell.val]
      obtain ⟨rfl,rfl⟩ := gone_keep p o'
      obtain ⟨r,h',j⟩ := i (.un (keep_one x) (.un (keep_one y) g))
      rw [← ty.1] at h'
      obtain ⟨r,rfl,-,h'⟩ := h'.head
      rw [← ty.2.1] at h'
      obtain ⟨r,rfl,-,h'⟩ := h'.head
      refine ⟨_,.keep (by rw [par_ty]; change (Compound.par a b).ty = _; rw [par_ty,ty.1,ty.2.1]) h',
        up (.par o j) ?_ rfl⟩
      have := bulk_par o
      simp [quiet]; omega
    · push Not at o
      obtain ⟨B,rfl⟩ : ∃ B, x = gap B := by cases x with | gap B => exact ⟨B,rfl⟩ | hit => cases o.1
      obtain ⟨C,rfl⟩ : ∃ C, y = gap C := by cases y with | gap B => exact ⟨B,rfl⟩ | hit => cases o.2
      obtain ⟨r,h',j'⟩ := i (.un (gone_block B) (.un (gone_block C) g))
      obtain ⟨r₁,r',e₁,h₁,h₂⟩ := h'.one_cons (by rw [ty.1]; rfl)
      obtain ⟨r₂,r'',e₂,h₃,h₄⟩ := h₂.one_cons (by rw [ty.2.1]; rfl)
      obtain ⟨rfl,rfl⟩ := block_gone h₁
      obtain ⟨rfl,rfl⟩ := block_gone h₃
      obtain rfl : r = r'' := by rw [e₁,e₂]; rfl
      change Norm R A z f (load w₁) w₁ r d at j'
      rcases gone_cases p with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩
      · refine ⟨_,.keep rfl h₄,?_⟩
        have := j'.blank s₀ hz (disj B C)
        rwa [← show load (quiet [(gap (disj B C) : Slot)] ++ w₁) = load w₁ by simp [quiet]] at this
      · exact ⟨_,Pt.app (gone_block (disj B C)) h₄,j'⟩
  | @sum x y u a b c w l d e₁ e₂ j i =>
    have ty := (sweep_types s₀ hz j).1
    simp only [stay_false,ctx_cons,List.cons.injEq] at ty
    cases g with | @un _ s σ v _ w₁ p g =>
    change AddCell x y u at e₁
    change AddCell a b c at e₂
    have e : c.ty = u.ty := by rw [e₂.types.2,e₁.types.2,ty.1]
    by_cases ox : x.val = none
    · obtain ⟨B,rfl⟩ : ∃ B, x = gap B := by cases x with | gap B => exact ⟨B,rfl⟩ | hit => cases ox
      obtain rfl : u = y := add_unique e₁ (by rw [show B = y.ty from e₁.types.1]; exact .left y)
      obtain ⟨r,h',j'⟩ := i (.un (gone_block B) (.un p g))
      obtain ⟨r₁,r',e₃,h₁,h₂⟩ := h'.one_cons (by rw [ty.1]; rfl)
      obtain ⟨rfl,rfl⟩ := block_gone h₁
      obtain rfl : r = r' := e₃
      obtain rfl : c = b := add_unique e₂ (by rw [show B = b.ty from e₂.types.1]; exact .left b)
      exact ⟨r,h₂,j'⟩
    by_cases oy : y.val = none
    · obtain ⟨B,rfl⟩ : ∃ B, y = gap B := by cases y with | gap B => exact ⟨B,rfl⟩ | hit => cases oy
      obtain rfl : u = x := add_unique e₁ (by rw [← show x.ty = B from e₁.types.1]; exact .right x)
      obtain ⟨r,h',j'⟩ := i (.un p (.un (gone_block B) g))
      obtain ⟨r₁,r',e₃,h₁,h₂⟩ := h'.one_cons (by rw [ty.1]; exact p.dom)
      obtain ⟨r₂,r'',e₄,h₃,h₄⟩ := h₂.one_cons (by rw [ty.2.1]; rfl)
      obtain ⟨rfl,rfl⟩ := block_gone h₃
      obtain rfl : c = a := add_unique e₂ (by rw [← show a.ty = B from e₂.types.1]; exact .right a)
      obtain rfl : r = r₁ ++ r'' := by rw [e₃,e₄]; rfl
      exact ⟨_,h₁.app h₄,j'⟩
    · obtain ⟨rfl,rfl⟩ := gone_keep p (bulk_add ox oy e₁).2
      obtain ⟨r,h',j⟩ := i (.un (keep_one x) (.un (keep_one y) g))
      rw [← ty.1] at h'
      obtain ⟨r,rfl,-,h'⟩ := h'.head
      rw [← ty.2.1] at h'
      obtain ⟨r,rfl,-,h'⟩ := h'.head
      refine ⟨_,.keep e h',up (.sum ox oy e₁ e₂ j) ?_ rfl⟩
      have := (bulk_add ox oy e₁).1
      simp [quiet]; omega
  | @split x y u w l d a _ i =>
    cases g with | mark g =>
    obtain ⟨l',h',j⟩ := i (.mark (.mark g))
    change AddCell x y u at a
    have ox := j.marked x (by simp)
    have oy := j.marked y (by simp)
    refine ⟨l',h',up (.split ox oy a j) ?_ rfl⟩
    have := (bulk_add ox oy a).1
    simp; omega
  | mix _ _ r i j =>
    obtain ⟨σ₁,σ₂,w₁,w₂,rfl,rfl,g₁,g₂⟩ := g.split
    obtain ⟨l',h₁,j₁⟩ := i g₁
    obtain ⟨m',h₂,j₂⟩ := j g₂
    have td := (sweep_types s₀ hz (j₁.sweep s₀ hz)).2.trans (sweep_types s₀ hz (j₂.sweep s₀ hz)).2.symm
    obtain ⟨p',k',r',hp,hk⟩ := parallel_move gone_law r h₁ h₂ (.refl _) (refl_of td)
    cases hk.same_one
    have a₁ := j₁.pos
    have a₂ := j₂.pos
    refine ⟨p',hp,up (n:=load w₁ + load w₂ - 1) (.mix (j₁.le (by omega)) (j₂.le (by omega)) r') ?_ rfl⟩
    simp; omega
  | @tensor a b x y u w t l m d e p k h₁ h₂ r i j =>
    have tx := (List.cons.inj (sweep_types s₀ hz h₁).1).1
    have ty := (List.cons.inj (sweep_types s₀ hz h₂).1).1
    have tu := (rejoin_types r).1
    cases g with | @un _ s σ v _ w₁ q g =>
    obtain ⟨rfl,rfl⟩ := gone_keep q (by simp [forest,Cell.val])
    obtain ⟨σ₁,σ₂,w₁,w₂,rfl,rfl,g₁,g₂⟩ := g.split
    obtain ⟨l',h₁',j₁⟩ := i (.un (keep_one _) g₁)
    obtain ⟨m',h₂',j₂⟩ := j (.un (keep_one _) g₂)
    rw [← show x.ty = (hit a : Slot).ty from tx] at h₁'
    rw [← show y.ty = (hit b : Slot).ty from ty] at h₂'
    obtain ⟨l',rfl,-,h₁'⟩ := h₁'.head
    obtain ⟨m',rfl,-,h₂'⟩ := h₂'.head
    have td := (sweep_types s₀ hz (j₁.sweep s₀ hz)).2.trans (sweep_types s₀ hz (j₂.sweep s₀ hz)).2.symm
    obtain ⟨p',k',r',hp,hk⟩ := rejoin_move gone_law r h₁' h₂' (.refl _) (refl_of td)
    cases hk.same_one
    have q := bulk_join a b
    have e₁ : load (quiet [hit a] ++ w₁) = bulk (hit a) + load w₁ := by simp [quiet]
    have e₂ : load (quiet [hit b] ++ w₂) = bulk (hit b) + load w₂ := by simp [quiet]
    rw [e₁] at j₁
    rw [e₂] at j₂
    refine ⟨u::p',.keep (by rw [tu,show x.ty = (hit a : Slot).ty from tx,
      show y.ty = (hit b : Slot).ty from ty]; rfl) hp,
      up (n:=bulk (hit a) + load w₁ + (bulk (hit b) + load w₂))
        (.tensor (j₁.le (by omega)) (j₂.le (by omega)) r') ?_ rfl⟩
    simp [quiet,forest]; omega
  | @fire a b x y w t l m d e p k eq h₁ h₂ r i j =>
    have tx := (List.cons.inj (sweep_types s₀ hz h₁).1).1
    have ty := (List.cons.inj (sweep_types s₀ hz h₂).1).1
    cases g with | mark g =>
    obtain ⟨σ₁,σ₂,w₁,w₂,rfl,rfl,g₁,g₂⟩ := g.split
    obtain ⟨l',h₁',j₁⟩ := i (.un (keep_one _) g₁)
    obtain ⟨m',h₂',j₂⟩ := j (.un (keep_one _) g₂)
    rw [← show x.ty = (hit a : Slot).ty from tx] at h₁'
    rw [← show y.ty = (hit b : Slot).ty from ty] at h₂'
    obtain ⟨l',rfl,-,h₁'⟩ := h₁'.head
    obtain ⟨m',rfl,-,h₂'⟩ := h₂'.head
    have td := (sweep_types s₀ hz (j₁.sweep s₀ hz)).2.symm
    have te := (sweep_types s₀ hz (j₂.sweep s₀ hz)).2.symm
    obtain ⟨p',k',r',hp,hk⟩ := principal_move gone_law s₀ P r
      (by rw [tx,ty]; exact hz.trans (congrArg dual eq.symm)) h₁' h₂'
      (refl_of td) (refl_of te) (.refl f)
    cases hk.same_one
    have q := bulk_join a b
    have e₁ : load (quiet [hit a] ++ w₁) = bulk (hit a) + load w₁ := by simp [quiet]
    have e₂ : load (quiet [hit b] ++ w₂) = bulk (hit b) + load w₂ := by simp [quiet]
    rw [e₁] at j₁
    rw [e₂] at j₂
    refine ⟨p',hp,up (n:=bulk (hit a) + load w₁ + (bulk (hit b) + load w₂))
      (.fire eq (j₁.le (by omega)) (j₂.le (by omega)) r') ?_ rfl⟩
    simp [forest]; omega

lemma mk_refl (w : Marks) : ∃ σ, Mk Gone σ w w ∧ σ = keeps (ctx (stay w)) := by
  induction w with
  | nil => exact ⟨_,.nil,rfl⟩
  | cons x w i =>
    obtain ⟨_,h,rfl⟩ := i
    obtain ⟨x,_|_⟩ := x
    · exact ⟨_,.un (keep_one x) h,rfl⟩
    · exact ⟨_,.mark h,rfl⟩

/-- **The traversal is the recursion `Norm`.** -/
theorem norm_iff (s₀ : Typed R) (P : Pass Gone R) (hz : z.ty = A.dual) :
    Sweep forest R A z f w l d ↔ Norm R A z f (load w) w l d := by
  refine ⟨fun h => ?_,fun h => h.sweep s₀ hz⟩
  obtain ⟨σ,g,rfl⟩ := mk_refl w
  obtain ⟨l',h',j⟩ := norm_of s₀ P hz h g
  rwa [h'.same_one]

end PWS.LKStar.Compound.Side
