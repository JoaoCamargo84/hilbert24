import ProofsWithoutSyntax.LKStarG12Cutting

/-!
# b4 · Blank rows

Blank rows can be added to both premises of a calculation. They stay blank and nothing else changes.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units (Formula Seq)
open PWS.LKStar.Units.Formula (conj dual)
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Compound.Cell (hit gap)
open PWS.LKStar.Units.Structural.Derivation (Moves beside beside_act after_act ctx_length run_moves)

variable {R : Cut} {A : Formula} {x y z u v : Slot} {l m d e f k p q a b c out : Rows} {w : Marks} {n : ℕ}

lemma blanks_app (D E : Seq) : (blanks (D ++ E) : Rows) = blanks D ++ blanks E := List.map_append

lemma tag_pad (h : ℕ → ℕ) (l : Rows) (E : Seq) : tag h (l ++ blanks E) = tag h l ++ blanks E := by
  rw [tag_app,tag_blanks]

lemma fold_pad (h : Fold l m k) (E : Seq) : Fold (l ++ blanks E) (m ++ blanks E) (k ++ blanks E) := by
  induction h with
  | nil => exact fold_blanks E
  | cons a _ i => exact .cons a i

lemma survivor_pad (E : Seq) : survivor x (l ++ blanks E) = survivor x l := by
  have key (K : Set ℕ) : ClosedAway x (l ++ blanks E) K ↔ ClosedAway x l K := by
    refine and_congr_right fun _ => ⟨fun h y m => h y (List.mem_append_left _ m),fun h y m => ?_⟩
    rcases List.mem_append.mp m with m|m
    · exact h y m
    · obtain ⟨B,_,rfl⟩ := List.mem_map.mp m
      intro p i; cases i
  ext i
  exact exists_congr fun K => and_congr_left fun _ => key K

lemma prune_pad (h : Prune x l m) (E : Seq) : Prune x (l ++ blanks E) (m ++ blanks E) := by
  unfold Prune at h ⊢
  rw [survivor_pad]
  generalize survivor x l = K at h
  induction h with
  | nil =>
    change Slices K (blanks E) (blanks E)
    induction E with
    | nil => exact .nil
    | cons B E i => exact .cons (.gap B) i
  | cons a _ i => exact .cons a i

lemma spin_pad (h : Spin x l y m z (p ++ q)) (hp : ctx p = ctx l) (D E : Seq) :
    Spin x (l ++ blanks D) y (m ++ blanks E) z (p ++ blanks D ++ (q ++ blanks E)) := by
  have n := ctx_length hp
  generalize e : p ++ q = o at h
  cases h with
  | join a b =>
    obtain ⟨rfl,rfl⟩ := List.append_inj e n
    exact .join ..
  | left A h =>
    obtain ⟨rfl,rfl⟩ := List.append_inj e n
    exact .left A (prune_pad h E)
  | @right _ _ _ p' B h =>
    obtain ⟨rfl,rfl⟩ := List.append_inj e (n.trans (ctx_length h.types).symm)
    exact .right B (prune_pad h D)

lemma rejoin_pad (h : Rejoin x l d y m e z p k) (E : Seq) :
    Rejoin x l (d ++ blanks E) y m (e ++ blanks E) z p (k ++ blanks E) := by
  obtain ⟨a,b,c,g,s,ha,hb,hc,hg,rfl,F⟩ := h
  refine ⟨a,b ++ blanks E,c,g ++ blanks E,?_,ha,by rw [ctx_app,ctx_app,hb],hc,by rw [ctx_app,ctx_app,hg],
    rfl,fold_pad F E⟩
  have j := spin_pad s (by simp [ha,hb]) E E
  rw [tag_pad,tag_pad]
  simpa only [List.append_assoc] using j

lemma parallel_pad (h : Parallel l d m e p k) (E : Seq) :
    Parallel l (d ++ blanks E) m (e ++ blanks E) p (k ++ blanks E) :=
  ⟨h.1,by rw [tag_pad,tag_pad]; exact fold_pad h.2 E⟩

/-! ## The smaller cuts -/

/-- Both premises of a cut may get blank rows. -/
def PadCut (R : Cut) : Prop := ∀ {x y : Slot} {l m p q : Rows}, R x l y m p q → y.ty = x.ty.dual →
  Sound (x::l) → Sound (y::m) → ∀ D E : Seq,
    R x (l ++ blanks D) y (m ++ blanks E) (p ++ blanks D) (q ++ blanks E)

lemma chain_pad (safe : Safe R) (move : Moves R) (pad : PadCut R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x::l)) (j : Sound (y::m)) (k : Sound (u::v::d)) (D E F : Seq) :
    Chain R x (l ++ blanks D) y (m ++ blanks E) u v (d ++ blanks F) (p ++ blanks D) (q ++ blanks E)
      (e ++ blanks F) := by
  obtain ⟨f,w,g,h,h',hp⟩ := h
  obtain ⟨hf,hg,o⟩ := safe h a i k
  rw [ctx_cons,ctx_cons] at hg
  obtain ⟨hw,hg⟩ := List.cons.inj hg
  have o' := o.perm List.perm_middle
  obtain ⟨_,he,_⟩ := safe h' (hw.trans b) j o'
  have len : e.length = g.length := by
    have := ctx_length he
    have := ctx_length hp
    have := ctx_length hf
    simp only [List.length_append] at *; omega
  refine ⟨f ++ blanks D,w,g ++ blanks F,?_,?_,by rw [ctx_app,ctx_app,hp]⟩
  · have := pad h a i k D F
    rwa [List.cons_append,List.cons_append] at this
  have z := pad h' (hw.trans b) j o' E (D ++ F)
  have s₁ : Sound (y::(m ++ blanks E)) := Sound.pad j E
  have s₂ : Sound (w::(f ++ g ++ blanks (D ++ F))) := Sound.pad o' (D ++ F)
  have z := move z (hw.trans b) s₁ s₂ .nil (beside .nil f.length (.roll g.length D.length))
  have lb : (blanks D : Rows).length = D.length := List.length_map ..
  have act {t s : Rows} (h₁ : t.length = f.length) (h₂ : s.length = g.length) :
      (beside .nil f.length (.roll g.length D.length)).act (t ++ s ++ blanks (D ++ F)) =
        t ++ blanks D ++ (s ++ blanks F) := by
    rw [blanks_app,List.append_assoc,beside_act _ _ _ _ h₁,← h₂,← lb,← List.append_assoc,
      Shuffle.roll_append]
    simp [Shuffle.act]
  rwa [act rfl rfl,act ((ctx_length hp).trans (ctx_length hf).symm) len] at z

lemma orders_pad (safe : Safe R) (move : Moves R) (pad : PadCut R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x::l)) (j : Sound (y::m)) (k : Sound (u::v::d)) (D E F : Seq) :
    Orders R x (l ++ blanks D) y (m ++ blanks E) u v (d ++ blanks F) (p ++ blanks D) (q ++ blanks E)
      (e ++ blanks F) := by
  rcases h with h|h
  · exact .inl (chain_pad safe move pad h a b i j k D E F)
  · exact .inr (chain_pad safe move pad h b a j i (k.perm (.swap ..)) E D F)

lemma principal_pad (safe : Safe R) (move : Moves R) (pad : PadCut R) (h : Principal R x l d y m e z f out k)
    (a : z.ty = (conj x.ty y.ty).dual) (i : Sound (x :: (l ++ d)))
    (j : Sound (y :: (m ++ e))) (o : Sound (z :: f)) (E : Seq) :
    Principal R x l (d ++ blanks E) y m (e ++ blanks E) z (f ++ blanks E) out (k ++ blanks E) := by
  obtain ⟨u,v,p,q,b,c,r,g,rfl,h,hp,hq,rfl,F,G⟩ := h
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := Formula.disj.inj a
  have w := orders_pad safe move pad h a₁ a₂ i j o.openPar E E E
  simp only [List.append_assoc] at w
  exact ⟨u,v,p,q,_,_,_,_,rfl,w,hp,hq,rfl,fold_pad F E,fold_pad G E⟩

/-! ## The traversal -/

lemma sweep_pad (safe : Safe R) (move : Moves R) (pad : PadCut R) (h : Sweep forest R A z f w p k)
    (a : z.ty = A.dual) (j : Sound (z :: f)) (E : Seq) :
    Sweep forest R A z (f ++ blanks E) w p (k ++ blanks E) := by
  have key : (blanks (ctx (f ++ blanks E)) : Rows) = blanks (ctx f) ++ blanks E := by
    rw [ctx_app,ctx_blanks,blanks_app]
  induction h with
  | one i => rw [← key]; exact .one i
  | ax b i => rw [← key]; exact .ax b i
  | plugL i e => exact .plugL i e
  | plugR i e => exact .plugR i e
  | perm e _ ih => exact .perm e ih
  | gap B _ ih => exact .gap B ih
  | par _ ih => exact .par ih
  | sum e g _ ih => exact .sum e g ih
  | split e _ ih => exact .split e ih
  | mix _ _ g i r => exact .mix i r (parallel_pad g E)
  | tensor _ _ g i r => exact .tensor i r (rejoin_pad g E)
  | fire e h h' g i r =>
    obtain ⟨hx,_,o⟩ := h.safe safe a j
    obtain ⟨hy,_,o'⟩ := h'.safe safe a j
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    refine .fire e i r (principal_pad safe move pad g ?_ o o' j E)
    rw [hx.1,hy.1]
    exact a.trans (congrArg dual e.symm)

lemma sweep_side (safe : Safe R) (h : Sweep forest R A z f w p k)
    (a : z.ty = A.dual) (j : Sound (z :: f)) (D : Seq) :
    Sweep forest R A z f (w ++ quiet (blanks D)) (p ++ blanks D) k := by
  have t := (h.safe safe a j).1
  have g : Sweep forest R A z f (quiet (blanks D) ++ w) (blanks D ++ p) k := by
    induction D with
    | nil => exact h
    | cons B D i => exact .gap B i
  obtain ⟨o,f₁,f₂,f₃⟩ := get_tickets t
  obtain ⟨o',g₁,g₂,g₃⟩ := get_tickets (w:=quiet (blanks D)) (l:=blanks D) (by simp)
  refine .perm ⟨o' ++ o,o ++ o',List.perm_append_comm,fun p m => ?_,?_,?_,?_,?_⟩ g
  · exact (List.mem_append.mp m).elim (g₁ p) (f₁ p)
  · rw [List.map_append,f₂,g₂]
  · rw [List.map_append,f₂,g₂]
  · rw [List.filterMap_append,f₃,g₃]
  · rw [List.filterMap_append,f₃,g₃]

lemma receive_pad (safe : Safe R) (move : Moves R) (pad : PadCut R) (h : Receive forest R x l y m p q)
    (a : y.ty = x.ty.dual) (j : Sound (y::m)) (D E : Seq) :
    Receive forest R x (l ++ blanks D) y (m ++ blanks E) (p ++ blanks D) (q ++ blanks E) := by
  refine ⟨h.1,?_⟩
  have s := sweep_side safe (sweep_pad safe move pad h.2 a j E) a (Sound.pad j E) D
  have e : quiet (l ++ blanks D) = quiet l ++ quiet (blanks D) := List.map_append
  rwa [e]

theorem round_pad (safe : Safe R) (move : Moves R) (pad : PadCut R) : PadCut (Round forest R) := by
  intro x y l m p q h a i j D E
  cases h with
  | erase g =>
    cases g with
    | left A =>
      have := Erase.left A (l ++ blanks D) y (m ++ blanks E)
      rw [ctx_app,ctx_blanks,blanks_app] at this
      exact .erase this
    | right _ _ B =>
      have := Erase.right x (l ++ blanks D) B (m ++ blanks E)
      rw [ctx_app,ctx_blanks,blanks_app] at this
      exact .erase this
  | left o o' g => exact .left o o' (receive_pad safe move pad g a j D E)
  | right o o' g => exact .right o o' (receive_pad safe move pad g (turn a) i E D)

theorem run_pad (n : ℕ) : PadCut (Compound.run forest n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact False.elim h
  | succ n i => exact round_pad (run_correct n).1 (run_moves n) i

/-- Blank rows pass a calculation. -/
theorem calculate_pad (h : Calculate forest x l y m p q) (a : y.ty = x.ty.dual) (i : Sound (x::l))
    (j : Sound (y::m)) (D E : Seq) :
    Calculate forest x (l ++ blanks D) y (m ++ blanks E) (p ++ blanks D) (q ++ blanks E) :=
  run_pad _ h a i j D E

end PWS.LKStar.Units.Structural.Program.Check
