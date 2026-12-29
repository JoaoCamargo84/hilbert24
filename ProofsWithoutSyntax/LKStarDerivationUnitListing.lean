import ProofsWithoutSyntax.LKStarDerivationUnitNorm

/-! # The listing of the side formulas does not matter

The calculation of G8b reads two rows, so it sees the side formulas in a
listed order. In a derivation this order is given by the rules above the
cut. A permutation of a side context carries every calculation to a
calculation in which the output is permuted in the same way. Formula
values play no role, only positions. -/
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

variable {A B : Formula} {R : Cut} {x y z u v : Slot} {l m d e f k p q a b c out : Rows}
  {s t r : Shuffle} {w : Marks} {n : ℕ}

/-! ## Shuffles of an appended list -/

/-- Use s on the first n places and t on the others. -/
def beside (s : Shuffle) (n : ℕ) (t : Shuffle) : Shuffle := .seq (s.front n) (t.after n)

lemma beside_act {α : Type} (s t : Shuffle) (l m : List α) (e : l.length = n) :
    (beside s n t).act (l ++ m) = s.act l ++ t.act m := by
  subst e
  rw [beside,Shuffle.act,Shuffle.front_append]
  simpa using Shuffle.after_append t (s.act l) m

lemma after_act {α : Type} (t : Shuffle) (l m : List α) (e : l.length = n) :
    (t.after n).act (l ++ m) = l ++ t.act m := by
  subst e; exact Shuffle.after_append t l m

lemma ctx_length (h : ctx p = ctx l) : p.length = l.length := by
  simpa using congrArg List.length h

/-! ## Contraction, restriction and the context tensor -/

lemma forall₂_act {α β : Type} {S : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ S l m) (s : Shuffle) : List.Forall₂ S (s.act l) (s.act m) := by
  induction s generalizing l m with
  | nil => exact h
  | swap =>
    rcases h with _|⟨a,_|⟨b,h⟩⟩
    · exact .nil
    · exact .cons a .nil
    · exact .cons b (.cons a h)
  | keep s i =>
    cases h with
    | nil => exact .nil
    | cons a h => exact .cons a (i h)
  | seq s t i j => exact j (i h)

lemma fold_act (h : Fold l m k) (s : Shuffle) : Fold (s.act l) (s.act m) (s.act k) := by
  induction s generalizing l m k with
  | nil => exact h
  | swap =>
    rcases h with _|⟨a,_|⟨b,h⟩⟩
    · exact .nil
    · exact .cons a .nil
    · exact .cons b (.cons a h)
  | keep s i =>
    cases h with
    | nil => exact .nil
    | cons a h => exact .cons a (i h)
  | seq s t i j => exact j (i h)

lemma survivor_perm (e : l.Perm m) : survivor x l = survivor x m := by
  have k (K : Set ℕ) : ClosedAway x l K ↔ ClosedAway x m K :=
    and_congr_right fun _ => forall_congr' fun y => by rw [e.mem_iff]
  ext i
  exact exists_congr fun K => and_congr_left fun _ => k K

lemma blanks_act (l : Rows) (s : Shuffle) :
    s.act (blanks (ctx l) : Rows) = blanks (ctx (s.act l)) := by
  rw [ctx_ex]; exact (Shuffle.map s _ _).symm

lemma prune_act (h : Prune x l p) (s : Shuffle) : Prune x (s.act l) (s.act p) := by
  have e := survivor_perm (x:=x) (s.perm l)
  rw [Prune,← e]
  exact forall₂_act h s

lemma spin_act (h : Spin x l y m z (p ++ q)) (hp : ctx p = ctx l) (s t : Shuffle) :
    Spin x (s.act l) y (t.act m) z (s.act p ++ t.act q) := by
  have n := ctx_length hp
  generalize e : p ++ q = o at h
  cases h with
  | join a b =>
    obtain ⟨rfl,rfl⟩ := List.append_inj e n
    exact .join ..
  | left A h =>
    obtain ⟨rfl,rfl⟩ := List.append_inj e n
    exact .left A (prune_act h t)
  | @right _ _ _ p' B h =>
    obtain ⟨rfl,rfl⟩ := List.append_inj e (n.trans (ctx_length h.types).symm)
    exact .right B (prune_act h s)

lemma rejoin_act (h : Rejoin x l d y m e z p k) (t : Shuffle) :
    Rejoin x l (t.act d) y m (t.act e) z p (t.act k) := by
  obtain ⟨a,b,c,g,s,ha,hb,hc,hg,rfl,F⟩ := h
  refine ⟨a,t.act b,c,t.act g,?_,ha,by rw [ctx_ex,hb,ctx_ex],hc,by rw [ctx_ex,hg,ctx_ex],
    rfl,fold_act F t⟩
  have j := spin_act s (by simp [ha,hb]) (t.after l.length) (t.after m.length)
  rw [after_act _ _ _ (by simp [tag]),after_act _ _ _ (by simp [tag]),
    after_act _ _ _ (ctx_length ha),after_act _ _ _ (ctx_length hc)] at j
  simpa [tag] using j

lemma parallel_act (h : Parallel l d m e p k) (t : Shuffle) :
    Parallel l (t.act d) m (t.act e) p (t.act k) :=
  ⟨h.1,by simpa [tag] using fold_act h.2 t⟩

/-! ## The smaller cuts -/

/-- Permute both side contexts of a cut and its two outputs. -/
def Moves (R : Cut) : Prop := ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual →
  Sound (x::l) → Sound (y::m) → ∀ s t : Shuffle, R x (s.act l) y (t.act m) (s.act p) (t.act q)

lemma chain_act (safe : Safe R) (move : Moves R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x::l)) (j : Sound (y::m)) (k : Sound (u::v::d)) (s t r : Shuffle) :
    Chain R x (s.act l) y (t.act m) u v (r.act d) (s.act p) (t.act q) (r.act e) := by
  obtain ⟨f,w,g,h,h',hp⟩ := h
  obtain ⟨hf,hg,o⟩ := safe h a i k
  rw [ctx_cons,ctx_cons] at hg
  obtain ⟨hw,hg⟩ := List.cons.inj hg
  refine ⟨s.act f,w,r.act g,move h a i k s (.keep r),?_,by rw [ctx_ex,hp,ctx_ex]⟩
  have z := move h' (hw.trans b) j (o.perm List.perm_middle) t (beside s l.length r)
  rwa [beside_act _ _ _ _ (ctx_length hf),beside_act _ _ _ _ (ctx_length hp)] at z

lemma orders_act (safe : Safe R) (move : Moves R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual)
    (i : Sound (x::l)) (j : Sound (y::m)) (k : Sound (u::v::d)) (s t r : Shuffle) :
    Orders R x (s.act l) y (t.act m) u v (r.act d) (s.act p) (t.act q) (r.act e) := by
  rcases h with h|h
  · exact .inl (chain_act safe move h a b i j k s t r)
  · exact .inr (chain_act safe move h b a j i (k.perm (.swap ..)) t s r)

lemma principal_act (safe : Safe R) (move : Moves R) (h : Principal R x l d y m e z f out k)
    (a : z.ty = (conj x.ty y.ty).dual) (i : Sound (x :: (l ++ d)))
    (j : Sound (y :: (m ++ e))) (o : Sound (z :: f)) (t : Shuffle) :
    Principal R x l (t.act d) y m (t.act e) z (t.act f) out (t.act k) := by
  obtain ⟨u,v,p,q,b,c,r,g,rfl,h,hp,hq,rfl,F,G⟩ := h
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  have w := orders_act safe move h a₁ a₂ i j o.openPar (t.after l.length) (t.after m.length) t
  rw [after_act _ _ _ rfl,after_act _ _ _ rfl,after_act _ _ _ (ctx_length hp),
    after_act _ _ _ (ctx_length hq)] at w
  exact ⟨u,v,p,q,_,_,_,_,rfl,w,hp,hq,rfl,fold_act F t,fold_act G t⟩

/-! ## The traversal -/

lemma sweep_act (safe : Safe R) (move : Moves R) (h : Sweep forest R A z f w p k)
    (a : z.ty = A.dual) (j : Sound (z :: f)) (t : Shuffle) :
    Sweep forest R A z (t.act f) w p (t.act k) := by
  induction h with
  | one i =>
    rw [blanks_act]
    exact .one i
  | ax b i =>
    rw [blanks_act]
    exact .ax b i
  | plugL i e => exact .plugL i e
  | plugR i e => exact .plugR i e
  | perm e _ ih => exact .perm e ih
  | gap B _ ih => exact .gap B ih
  | par _ ih => exact .par ih
  | sum e g _ ih => exact .sum e g ih
  | split e _ ih => exact .split e ih
  | mix _ _ g i r => exact .mix i r (parallel_act g t)
  | tensor _ _ g i r => exact .tensor i r (rejoin_act g t)
  | fire e h h' g i r =>
    obtain ⟨hx,_,o⟩ := h.safe safe a j
    obtain ⟨hy,_,o'⟩ := h'.safe safe a j
    simp only [stay_false,ctx_cons,List.cons.injEq] at hx hy
    refine .fire e i r (principal_act safe move g ?_ o o' j t)
    rw [hx.1,hy.1]
    exact a.trans (congrArg dual e.symm)

lemma route_act (h : ctx p = ctx l) (s : Shuffle) :
    Route ((x,true)::quiet l) ((x,true)::quiet (s.act l)) p (s.act p) := by
  obtain ⟨a,f,g,o⟩ := get_tickets (w:=quiet l) (l:=p) (by simpa using h)
  refine ⟨((x,true),none)::a,((x,true),none)::s.act a,(s.perm a).cons _,
    List.forall_mem_cons.mpr ⟨rfl,f⟩,?_,?_,?_,?_⟩
  · rw [List.map_cons,g]
  · rw [List.map_cons,Shuffle.map,g]
    exact congrArg _ (Shuffle.map s _ l).symm
  · rw [List.filterMap_cons_none (by rfl),o]
  · rw [List.filterMap_cons_none (by rfl)]
    have n : ∀ b : List Ticket, (∀ c ∈ b, Fits c) → (∀ c ∈ b, c.1.2 = false) →
        ∃ e : List Slot, b.map Prod.snd = e.map some ∧ b.filterMap Prod.snd = e := by
      intro b
      induction b with
      | nil => exact fun _ _ => ⟨[],rfl,rfl⟩
      | cons c b i =>
        intro u v
        obtain ⟨u,u'⟩ := List.forall_mem_cons.mp u
        obtain ⟨v,v'⟩ := List.forall_mem_cons.mp v
        obtain ⟨e,h,h'⟩ := i u' v'
        rcases c with ⟨⟨c,_⟩,_|w⟩
        · change _ = true at u; rw [u] at v; cases v
        · exact ⟨w::e,by simp [h],by simp [h']⟩
    have q : ∀ c ∈ a, c.1.2 = false := by
      intro c m
      have k : c.1 ∈ quiet l := g ▸ List.mem_map_of_mem m
      obtain ⟨y,_,e⟩ := List.mem_map.mp k
      rw [← e]
    obtain ⟨e,h,h'⟩ := n a f q
    obtain ⟨e',i,i'⟩ := n (s.act a) (fun c m => f c ((s.perm a).mem_iff.mpr m))
      fun c m => q c ((s.perm a).mem_iff.mpr m)
    rw [i',← o,h']
    rw [Shuffle.map,h,← Shuffle.map] at i
    exact ((List.map_injective_iff.mpr (Option.some_injective _)) i).symm

lemma receive_act (safe : Safe R) (move : Moves R) (h : Receive forest R x l y m p q)
    (a : y.ty = x.ty.dual) (j : Sound (y::m)) (s t : Shuffle) :
    Receive forest R x (s.act l) y (t.act m) (s.act p) (t.act q) := by
  refine ⟨h.1,.perm (route_act ?_ s) (sweep_act safe move h.2 a j t)⟩
  simpa using (h.2.safe safe a j).1

theorem round_moves (safe : Safe R) (move : Moves R) : Moves (Round forest R) := by
  intro x l y m p q h a i j s t
  cases h with
  | erase g =>
    cases g with
    | left => rw [blanks_act]; exact .erase (.left ..)
    | right => rw [blanks_act]; exact .erase (.right ..)
  | left o o' g => exact .left o o' (receive_act safe move g a j s t)
  | right o o' g => exact .right o o' (receive_act safe move g (turn a) i t s)

theorem run_moves (n : ℕ) : Moves (Compound.run forest n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact False.elim h
  | succ n i => exact round_moves (run_correct n).1 i

/-- Every calculation can be repeated with both side contexts permuted.
The outputs are permuted in the same way. -/
theorem calculate_moves : Moves (Calculate forest) :=
  fun {x _ _ _ _ _} => run_moves (rank x.ty)

theorem calculate_act (a : y.ty = x.ty.dual) (i : Sound (x::l)) (j : Sound (y::m))
    (s t : Shuffle) : Calculate forest x (s.act l) y (t.act m) (s.act p) (t.act q) ↔
      Calculate forest x l y m p q := by
  refine ⟨fun h => ?_,fun h => calculate_moves h a i j s t⟩
  have i' : Sound (x::s.act l) := i.perm ((s.perm l).cons x)
  have j' : Sound (y::t.act m) := j.perm ((t.perm m).cons y)
  simpa using calculate_moves h a i' j' s.rev t.rev

end PWS.LKStar.Units.Structural.Derivation
