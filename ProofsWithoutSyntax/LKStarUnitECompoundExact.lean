import ProofsWithoutSyntax.LKStarUnitECompoundLinear
import ProofsWithoutSyntax.LKStarUnitEShade

/-! G7e. Exact numbers of copies.

The bound for linear ports becomes an equation in two situations.
Below a literal cut every hit brings one copy of the receiving context,
because the wire it replaces is hit once and no tensor loses a side.
The second situation is a cut on ⊤ ∧ a against ⊥ ∨ ¬a. Its receiving port
can only hit ¬a. Each marked tensor then brings one copy, provided that the
marked premise has no Mix or that a single tensor is marked. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

/-! ## Counting a row -/

section
variable {ι κ : Type} {x y z : Cell ι} {l m k : Row ι}

/-- The numbers of copies in every slot. -/
def counts (l : Row ι) : List (Path → ℕ) := l.map Cell.tally

/-- n copies of a row, seen by its numbers. -/
def times (n : ℕ) (T : List (Path → ℕ)) : List (Path → ℕ) := T.map (n • ·)

lemma counts_cons (x : Cell ι) (l : Row ι) : counts (x :: l) = x.tally :: counts l := rfl
@[simp] lemma counts_app (l m : Row ι) : counts (l ++ m) = counts l ++ counts m := List.map_append
@[simp] lemma counts_length (l : Row ι) : (counts l).length = l.length := List.length_map _
@[simp] lemma times_length (n : ℕ) (T : List (Path → ℕ)) : (times n T).length = T.length :=
  List.length_map _

@[simp] lemma counts_tag (f : ι → κ) (l : Row ι) : counts (tag f l) = counts l := by
  rw [counts,tag,List.map_map]
  exact List.map_congr_left fun x _ => funext (tally_rename f x)

@[simp] lemma times_one (T : List (Path → ℕ)) : times 1 T = T := by simp [times]

lemma times_app (n : ℕ) (S T : List (Path → ℕ)) : times n (S ++ T) = times n S ++ times n T :=
  List.map_append

lemma times_zero {S T : List (Path → ℕ)} (h : S.length = T.length) : times 0 S = times 0 T := by
  induction S generalizing T with
  | nil => cases T <;> [rfl; cases h]
  | cons s S ih => cases T with
    | nil => cases h
    | cons t T => exact congrArg₂ List.cons (by simp) (ih (Nat.succ.inj h))

lemma counts_blanks (l : Row ι) : counts (blanks (ι:=κ) (ctx l)) = times 0 (counts l) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg₂ List.cons (by funext π; simp) ih

lemma len_ctx {l : Row ι} {m : Row κ} (h : ctx l = ctx m) : l.length = m.length := by
  simpa [ctx] using congrArg List.length h

lemma zip_times (a b : ℕ) (T : List (Path → ℕ)) :
    List.zipWith (· + ·) (times a T) (times b T) = times (a+b) T := by
  induction T with
  | nil => rfl
  | cons t T ih => exact congrArg₂ List.cons (add_smul a b t).symm ih

lemma Fold.counts (h : Fold l m k) :
    Compound.counts k = List.zipWith (· + ·) (Compound.counts l) (Compound.counts m) := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons (funext fun π => a.tally π) ih

lemma Fold.times {a b : ℕ} {T : List (Path → ℕ)} (h : Fold l m k)
    (i : Compound.counts l = Compound.times a T) (j : Compound.counts m = Compound.times b T) :
    Compound.counts k = Compound.times (a+b) T := by rw [h.counts,i,j,zip_times]

lemma split_counts {p q : Row ι} {S T : List (Path → ℕ)} (h : counts (p ++ q) = S ++ T)
    (e : p.length = S.length) : counts p = S ∧ counts q = T := by
  rw [counts_app] at h
  exact List.append_inj h (by simpa using e)

/-- Some node of a tree is present. -/
lemma tally_ne (A : Formula) (t : Tree ι A) : ∃ π, Compound.tally A t π ≠ 0 := by
  induction A with
  | lit | top => exact ⟨[],(Multiset.card_pos.mpr t.nonempty).ne'⟩
  | bot => exact Empty.elim t
  | conj => exact ⟨[],(Multiset.card_pos.mpr t.nonempty).ne'⟩
  | disj A B i j =>
    cases t with
    | left a => obtain ⟨π,h⟩ := i a; exact ⟨false :: π,h⟩
    | right b => obtain ⟨π,h⟩ := j b; exact ⟨true :: π,h⟩
    | both a b => obtain ⟨π,h⟩ := i a; exact ⟨false :: π,h⟩

lemma tally_zero : x.tally = 0 ↔ x.val = none := by
  cases x with
  | gap => exact iff_of_true rfl rfl
  | hit v =>
    refine iff_of_false (fun h => ?_) (by simp [Cell.val])
    obtain ⟨π,k⟩ := tally_ne v.1 v.2
    exact k (congrFun h π)

lemma hit_of {v : Val κ} (h : x.tally = (hit v).tally) : ∃ u, x = hit u := by
  cases x with
  | gap A => exact absurd (tally_zero.mp (h.symm.trans rfl)) (by simp [Cell.val])
  | hit u => exact ⟨u,rfl⟩

/-- A literal hit once has the numbers of one wire. -/
lemma tally_wire {a : ℕ} {b : Bool} (e : x.ty = lit a b) (o : x.tally [] = 1) (i : κ) :
    x.tally = (hit (atom a b i)).tally := by
  funext π
  rw [tally_atom]
  by_cases n : π = []
  · subst n; rw [o]; rfl
  · rw [tally_lit e n,ite_eq_right n]

end

/-! ## Rows of a traversal -/

variable {R : Cut} {A : Formula} {x y z u v : Slot} {l m d e f p q k : Rows} {w t : Marks}
  {T : List (Path → ℕ)} {n N : ℕ}

lemma ticket_counts (a : List Ticket) (h : ∀ v ∈ a, Fits v) :
    counts (a.filterMap Prod.snd) = counts (stay (a.map Prod.fst)) ↔
      ∀ v ∈ a, ∀ x ∈ v.2, x.tally = v.1.1.tally := by
  induction a with
  | nil => simp [stay]
  | cons p a ih =>
    obtain ⟨g,h⟩ := List.forall_mem_cons.mp h
    specialize ih h
    rcases p with ⟨⟨x,b⟩,_|y⟩
    · change b = true at g
      subst b
      simpa using ih
    · obtain ⟨g,_⟩ := g
      change b = false at g
      subst b
      simp only [List.filterMap_cons,List.map_cons,stay_false,counts_cons,List.cons.injEq,
        List.forall_mem_cons,Option.mem_some_iff,forall_eq',ih]

lemma Route.counts (h : Route w t l m) (b : Compound.counts l = Compound.counts (stay w)) :
    Compound.counts m = Compound.counts (stay t) := by
  obtain ⟨a,c,p,g,rfl,rfl,rfl,rfl⟩ := h
  rw [ticket_counts _ g] at b
  exact (ticket_counts _ (fun v n => g v (p.mem_iff.mpr n))).mpr
    fun v n => b v (p.mem_iff.mpr n)

lemma Below.zero (h : Below p l) (e : counts l = times 0 T) : counts p = times 0 T := by
  induction h generalizing T with
  | nil => exact e
  | @cons a b p l i _ ih => cases T with
    | nil => cases e
    | cons s T =>
      obtain ⟨g,e⟩ := List.cons.inj e
      refine congrArg₂ List.cons (funext fun π => ?_) (ih e)
      have := i π
      rw [g] at this
      simpa using this

lemma Rejoin.pieces {a b : Val ℕ} (h : Rejoin (hit a) l d (hit b) m e u p k) :
    u.tally = (hit (Perm.andVal a b)).tally ∧ counts p = counts l ++ counts m ∧
      Fold (tag even d) (tag odd e) k := by
  obtain ⟨a',b',c,g,s,i,j,n,o,rfl,F⟩ := h
  generalize hr : a' ++ b' ++ (c ++ g) = r at s
  change Spin (hit (a.rename even)) _ (hit (b.rename odd)) _ _ _ at s
  cases s
  have la := len_ctx i
  have lb := len_ctx j
  have lc := len_ctx n
  obtain ⟨h₁,h₂⟩ := List.append_inj hr (by simp [tag,la,lb])
  obtain ⟨rfl,rfl⟩ := List.append_inj h₁ (by simp [tag,la])
  obtain ⟨rfl,rfl⟩ := List.append_inj h₂ (by simp [tag,lc])
  refine ⟨funext fun π => ?_,by simp,F⟩
  rw [tally_join,tally_join]
  rcases π with _|⟨_|_,π⟩
  · rfl
  · exact tally_rename even (hit a) π
  · exact tally_rename odd (hit b) π

/-- A tensor keeps the copies which meet a live side. -/
lemma Rejoin.first {b : Val ℕ} (h : Rejoin x l d (hit b) m e u p k)
    (hd : counts d = times N T) (he : counts e = times 0 T) : counts k = times N T := by
  cases x with
  | hit a =>
    have := (h.pieces.2.2).times (a:=N) (b:=0) (T:=T) (by rw [counts_tag,hd]) (by rw [counts_tag,he])
    rwa [add_zero] at this
  | gap A =>
    obtain ⟨a',b',c,g,s,i,j,n,o,rfl,F⟩ := h
    generalize hr : a' ++ b' ++ (c ++ g) = r at s
    change Spin (gap A) _ (hit (b.rename odd)) _ _ _ at s
    cases s with
    | left _ s =>
      have la := len_ctx i
      have lb := len_ctx j
      obtain ⟨h₁,rfl⟩ := List.append_inj hr (by simp [tag,la,lb])
      obtain ⟨rfl,rfl⟩ := List.append_inj h₁ (by simp [tag,la])
      obtain ⟨_,g₂⟩ := (Slices.below s).split (by simp [n])
      have := F.times (a:=N) (b:=0) (T:=T) (by rw [counts_tag,hd]) (g₂.zero (by rw [counts_tag,he]))
      rwa [add_zero] at this

lemma Rejoin.second {a : Val ℕ} (h : Rejoin (hit a) l d y m e u p k)
    (hd : counts d = times 0 T) (he : counts e = times N T) : counts k = times N T := by
  cases y with
  | hit b =>
    have := (h.pieces.2.2).times (a:=0) (b:=N) (T:=T) (by rw [counts_tag,hd]) (by rw [counts_tag,he])
    rwa [zero_add] at this
  | gap B =>
    obtain ⟨a',b',c,g,s,i,j,n,o,rfl,F⟩ := h
    generalize hr : a' ++ b' ++ (c ++ g) = r at s
    change Spin (hit (a.rename even)) _ (gap B) _ _ _ at s
    cases s with
    | right _ s =>
      have lp := s.length_eq
      have la := len_ctx i
      have lb := len_ctx j
      have lc := len_ctx n
      obtain ⟨rfl,h₂⟩ := List.append_inj hr (by rw [← lp]; simp [tag,la,lb])
      obtain ⟨rfl,rfl⟩ := List.append_inj h₂ (by simp [tag,lc])
      obtain ⟨_,g₂⟩ := (Slices.below s).split (by simp [i])
      have := F.times (a:=0) (b:=N) (T:=T) (g₂.zero (by rw [counts_tag,hd])) (by rw [counts_tag,he])
      rwa [zero_add] at this

/-! ## Below a literal -/

lemma load_plug (a i : ℕ) (b c : Bool) :
    load [(hit (atom a b i),true),(hit (atom a c i),false)] [] = 1 := by
  rw [load_true,tally_atom]; rfl

/-- Every hit on a literal brings one copy of the receiving context, and
nothing else is copied or lost. The same holds when nothing is hit. -/
theorem Sweep.exact (h : Sweep forest R A z f w p k)
    (c : (∃ a b, A = lit a b) ∧ z.ty = A.dual ∧ z.tally [] = 1 ∨ load w [] = 0) :
    counts p = counts (stay w) ∧ counts k = times (load w []) (counts f) := by
  induction h with
  | one | ax => exact ⟨rfl,counts_blanks _⟩
  | @plugL a i r =>
    have o := load_plug a i false true
    rcases c with ⟨_,e,s⟩|c
    · subst A
      refine ⟨congrArg (fun v => [v]) (tally_wire e s i),?_⟩
      exact (times_one _).symm.trans (congrArg (fun n => times n (counts f)) o.symm)
    · exact absurd (o.symm.trans c) one_ne_zero
  | @plugR a i r =>
    have o : load [(hit (atom a false i),false),(hit (atom a true i),true)] [] = 1 := by
      rw [load_false,load_true,tally_atom]; rfl
    rcases c with ⟨_,e,s⟩|c
    · subst A
      refine ⟨congrArg (fun v => [v]) (tally_wire e s i),?_⟩
      exact (times_one _).symm.trans (congrArg (fun n => times n (counts f)) o.symm)
    · exact absurd (o.symm.trans c) one_ne_zero
  | perm r _ ih =>
    rw [← load_perm r.perm] at c ⊢
    exact (ih c).imp_left r.counts
  | gap B _ ih => exact (ih c).imp_left (congrArg (List.cons _))
  | par _ ih =>
    refine (ih c).imp_left fun h => ?_
    obtain ⟨i,h⟩ := List.cons.inj h
    obtain ⟨j,h⟩ := List.cons.inj h
    refine congrArg₂ List.cons (funext fun π => ?_) h
    change (Compound.par _ _).tally π = (Compound.par _ _).tally π
    rw [tally_par,tally_par]
    rcases π with _|⟨_|_,π⟩ <;> [rfl; exact congrFun i π; exact congrFun j π]
  | sum u v _ ih =>
    change AddCell _ _ _ at u
    change AddCell _ _ _ at v
    refine (ih c).imp_left fun h => ?_
    obtain ⟨i,h⟩ := List.cons.inj h
    obtain ⟨j,h⟩ := List.cons.inj h
    refine congrArg₂ List.cons (funext fun π => ?_) h
    rw [u.tally,v.tally,congrFun i π,congrFun j π]
  | @split x y v w l d u _ ih =>
    change AddCell _ _ _ at u
    have g : load ((v,true) :: w) [] = load ((x,true) :: (y,true) :: w) [] := by
      rw [load_true,load_true,load_true,u.tally [],add_assoc]
    rw [g] at c ⊢
    exact ih c
  | @mix w t l m d e p k _ _ g i j =>
    obtain ⟨rfl,F⟩ := g
    rw [load_app] at c ⊢
    obtain ⟨a,b⟩ := i (c.imp_right fun h => by omega)
    obtain ⟨a',b'⟩ := j (c.imp_right fun h => by omega)
    exact ⟨by simp [a,a'],F.times (by rw [counts_tag,b]) (by rw [counts_tag,b'])⟩
  | @tensor b c' x y u w t l m d e p k _ _ g i j =>
    rw [load_false,load_app] at c ⊢
    obtain ⟨a₁,a₂⟩ := i (c.imp_right fun h => by rw [load_false]; omega)
    obtain ⟨b₁,b₂⟩ := j (c.imp_right fun h => by rw [load_false]; omega)
    obtain ⟨a₀,a₃⟩ := List.cons.inj a₁
    obtain ⟨b₀,b₃⟩ := List.cons.inj b₁
    have a₃ : counts l = counts (stay w) := a₃
    have b₃ : counts m = counts (stay t) := b₃
    obtain ⟨x,rfl⟩ := hit_of a₀
    obtain ⟨y,rfl⟩ := hit_of b₀
    obtain ⟨g₁,g₂,F⟩ := Rejoin.pieces g
    refine ⟨congrArg₂ List.cons ?_ ?_,F.times (by rw [counts_tag,a₂,load_false])
      (by rw [counts_tag,b₂,load_false])⟩
    · rw [g₁]
      change _ = (hit (Perm.andVal b c')).tally
      funext π
      rw [tally_join,tally_join]
      rcases π with _|⟨_|_,π⟩ <;> [rfl; exact congrFun a₀ π; exact congrFun b₀ π]
    · change counts p = counts (stay (w ++ t))
      rw [g₂,a₃,b₃,stay_app,counts_app]
  | @fire b c' x y w t l m d e p k q hb hc g i j =>
    rcases c with ⟨⟨_,_,e⟩,_⟩|c
    · cases q.trans e
    · change (hit (Perm.andVal b c')).tally [] + _ = 0 at c
      rw [tally_join] at c
      simp at c

/-- A cut on a literal with one wire on each side copies nothing and loses
nothing. -/
theorem run_literal {a : ℕ} {s : Bool} (h : run forest n x l y m p q) (tx : x.ty = lit a s)
    (ty : y.ty = lit a (!s)) (hx : x.tally [] = 1) (hy : y.tally [] = 1) :
    counts p = counts l ∧ counts q = counts m := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    cases h with
    | erase g => cases g with
      | left => simp at hx
      | right => simp at hy
    | left _ _ g =>
      obtain ⟨u,v⟩ := g.2.exact (.inl ⟨⟨a,s,tx⟩,by rw [tx,ty]; rfl,hy⟩)
      rw [stay_true,quiet_stay] at u
      rw [load_true,load_quiet,hx,add_zero,times_one] at v
      exact ⟨u,v⟩
    | right _ _ g =>
      obtain ⟨u,v⟩ := g.2.exact (.inl ⟨⟨a,!s,ty⟩,by rw [tx,ty]; simp [dual],hx⟩)
      rw [stay_true,quiet_stay] at u
      rw [load_true,load_quiet,hy,add_zero,times_one] at v
      exact ⟨v,u⟩

/-- A blank receiving port erases the other premise. -/
lemma run_blank (h : run forest n x l y m p q) (hx : x.val ≠ none) (hy : y.val = none) :
    p = blanks (ctx l) ∧ q = m := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    cases h with
    | erase g => cases g with
      | left => exact (hx rfl).elim
      | right => exact ⟨rfl,rfl⟩
    | left _ g | right _ g => exact (g hy).elim

/-! ## ⊤ ∧ a against ⊥ ∨ ¬a -/

/-- The principal step. The premise at ⊤ is erased, and the other one meets
one copy of the receiving context. -/
lemma Principal.guard {a : ℕ} {s : Bool}
    (h : Principal (run forest n) x l d y m e (par (gap bot) v) f p k)
    (ty : y.ty = lit a s) (tv : v.ty = lit a (!s)) (hx : x.val ≠ none) (hy : y.tally [] = 1)
    (hv : v.tally [] = 1) (hd : ctx d = ctx f) (he : counts e = times N (counts f)) :
    counts p = times 0 (counts l) ++ counts m ∧ counts k = times (N+1) (counts f) := by
  obtain ⟨u,v',p₀,q₀,a',b',c',g',j,o,i₁,i₂,rfl,F,G⟩ := h
  obtain ⟨rfl,rfl⟩ := par_inj.mp j
  have key : counts p₀ = times 0 (counts l) ∧ counts q₀ = counts m ∧
      counts a' = times 0 (counts d) ∧ counts b' = counts e ∧ counts c' = counts f := by
    rcases o with ⟨α,w,β,h₁,h₂,o⟩|⟨α,w,β,h₁,h₂,o⟩
    · obtain ⟨rfl,e₂⟩ := run_blank h₁ hx rfl
      obtain ⟨rfl,rfl⟩ := List.cons.inj e₂
      obtain ⟨c₁,c₂⟩ := run_literal h₂ ty tv hy hv
      rw [counts_app m] at c₁
      obtain ⟨q₁,q₂⟩ := split_counts c₁ (by simpa using len_ctx i₂)
      rw [counts_app (blanks _),counts_blanks] at c₂
      obtain ⟨r₁,r₂⟩ := split_counts c₂ (by simpa using len_ctx o)
      rw [counts_app l,times_app] at r₁
      obtain ⟨s₁,s₂⟩ := split_counts r₁ (by simpa using len_ctx i₁)
      exact ⟨s₁,q₁,s₂,q₂,r₂⟩
    · obtain ⟨c₁,c₂⟩ := run_literal h₁ ty tv hy hv
      obtain ⟨w₀,c₃⟩ := List.cons.inj c₂
      have c₃ : counts β = counts f := c₃
      obtain ⟨r₁,r₂⟩ := run_blank h₂ hx (tally_zero.mp w₀)
      have r₁ := congrArg counts r₁
      rw [counts_blanks,counts_app l,times_app] at r₁
      obtain ⟨s₁,s₂⟩ := split_counts r₁ (by simpa using len_ctx i₁)
      have r₂ := congrArg counts r₂
      rw [counts_app α,c₁,c₃] at r₂
      obtain ⟨t₁,t₂⟩ := split_counts r₂ (by simpa using len_ctx o)
      rw [counts_app m] at t₁
      obtain ⟨q₁,q₂⟩ := split_counts t₁ (by simpa using len_ctx i₂)
      exact ⟨s₁,q₁,s₂,q₂,t₂⟩
  obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := key
  refine ⟨by rw [counts_app,k₁,k₂],?_⟩
  have g := F.times (T:=counts f) (a:=0) (b:=N)
    (k₃.trans (times_zero (by simpa using len_ctx hd))) (k₄.trans he)
  rw [zero_add] at g
  exact G.times g (by rw [k₅,times_one])

end PWS.LKStar.Units.Structural.Compound
