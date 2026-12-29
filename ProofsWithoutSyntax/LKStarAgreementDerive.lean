import ProofsWithoutSyntax.LKStarHughesExact

/-!
# Tables of derivations with default rules

`Eval.table` and `Eval.check` stop at the rules ∨₀ and ∨₁. A proof in which two components of a
conjunction use different disjuncts needs these rules. `sheet` and `probe` are the same functions
for all derivations without Mix.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq PT)
open Image (Annals strongProof)

variable {ι κ μ : Type} {x a b z : Addr} {s t : Path} {G H : Ctx} {c d i j : ℕ} {A B C : Formula}

/-- A rule with one input, which moves the root a to the root x. -/
lemma Draws.move {N N' : Weak.Drawing ι} {U : Table κ} {e : κ → ι} (d : Draws N U e)
    (ax : a ≠ x) (free : N x = none) {g m : Graph ι}
    (ga : N a = some g) (at_ : N' x = some m) (na : N' a = none)
    (off : ∀ z, z ≠ x → z ≠ a → N' z = N z)
    (vert : ∀ u q, (u,q) ∈ m.vertices ↔ ∃ r, s ++ r = q ∧ (u,r) ∈ g.vertices)
    (link : ∀ u v, m.Linked u v ↔ g.Linked u v) :
    Draws N' ⟨fun v => gather x a a s s (U.loc v),U.adj⟩ e := by
  have rec_a (u q) : (u,q) ∈ g.vertices ↔ Weak.Record N u a q :=
    ⟨fun h => ⟨g,ga,h⟩,fun ⟨_,h,m⟩ => Option.some.inj (ga.symm.trans h) ▸ m⟩
  have not_x (v : Token κ) : (U.loc v).1 ≠ x := by
    intro h
    obtain ⟨_,l,_⟩ := (d.place _ x (U.loc v).2).mpr ⟨v,rfl,Prod.ext h rfl⟩
    rw [free] at l; cases l
  constructor
  · intro u z q
    by_cases zx : z = x
    · subst zx
      have : Weak.Record N' u z q ↔ (u,q) ∈ m.vertices :=
        ⟨fun ⟨_,h,l⟩ => Option.some.inj (at_.symm.trans h) ▸ l,fun h => ⟨m,at_,h⟩⟩
      rw [this,vert]
      simp only [rec_a,d.place]
      constructor
      · rintro ⟨r,rfl,v,e',l⟩
        exact ⟨v,e',by simp [gather,l]⟩
      · rintro ⟨v,e',l⟩
        simp only [gather] at l
        split_ifs at l with h
        · exact ⟨_,congrArg Prod.snd l,v,e',Prod.ext h rfl⟩
        · exact (not_x v (congrArg Prod.fst l)).elim
    · constructor
      · rintro ⟨g',h,l⟩
        have za : z ≠ a := fun e => by rw [e,na] at h; cases h
        rw [off z zx za] at h
        obtain ⟨v,e',l⟩ := (d.place u z q).mp ⟨g',h,l⟩
        exact ⟨v,e',by simp [gather,l,za]⟩
      · rintro ⟨v,e',l⟩
        simp only [gather] at l
        split_ifs at l with h
        · exact (zx (congrArg Prod.fst l).symm).elim
        · obtain ⟨g',i,j⟩ := (d.place u z q).mpr ⟨v,e',l⟩
          have za : z ≠ a := fun e => h ((congrArg Prod.fst l).trans e)
          exact ⟨g',(off z zx za).trans i,j⟩
  · intro u w
    refine Iff.trans ⟨?_,?_⟩ (d.edge u w)
    · rintro ⟨z,g',h,l⟩
      by_cases zx : z = x
      · subst zx
        obtain rfl := Option.some.inj (at_.symm.trans h)
        exact ⟨a,g,ga,(link u w).mp l⟩
      · have za : z ≠ a := fun e => by rw [e,na] at h; cases h
        exact ⟨z,g',(off z zx za).symm.trans h,l⟩
    · rintro ⟨z,g',h,l⟩
      by_cases zx : z = x
      · rw [zx,free] at h; cases h
      by_cases za : z = a
      · subst za
        obtain rfl := Option.some.inj (ga.symm.trans h)
        exact ⟨x,m,at_,(link u w).mpr l⟩
      · exact ⟨z,g',(off z zx za).trans h,l⟩

lemma single_or₀ {g : Graph ι} {u : Token ι} {q : Path} :
    (u,q) ∈ (fork false g .empty).vertices ↔ ∃ r, [false] ++ r = q ∧ (u,r) ∈ g.vertices := by
  rw [fork_record]
  constructor
  · rintro (⟨r,rfl,m⟩|⟨r,_,m⟩)
    · exact ⟨r,rfl,m⟩
    · exact (Multiset.notMem_zero _ m).elim
  · rintro ⟨r,rfl,m⟩; exact .inl ⟨r,rfl,m⟩

lemma single_or₁ {g : Graph ι} {u : Token ι} {q : Path} :
    (u,q) ∈ (fork false .empty g).vertices ↔ ∃ r, [true] ++ r = q ∧ (u,r) ∈ g.vertices := by
  rw [fork_record]
  constructor
  · rintro (⟨r,_,m⟩|⟨r,rfl,m⟩)
    · exact (Multiset.notMem_zero _ m).elim
    · exact ⟨r,rfl,m⟩
  · rintro ⟨r,rfl,m⟩; exact .inr ⟨r,rfl,m⟩

/-- A derivation without Mix. -/
def Loose : PT → Prop
  | .ax .. => True
  | .un _ _ t => Loose t
  | .and _ t u => Loose t ∧ Loose u
  | _ => False

lemma Loose.free {t : PT} (h : Loose t) : MixFree.mixes t = 0 := by
  induction t with
  | ax => rfl
  | un r x t ih => exact ih h
  | and x t u i j =>
    change MixFree.mixes t + MixFree.mixes u = 0
    rw [i h.1,j h.2]
  | mix => exact h.elim

/-- The coded table of a derivation without Mix. -/
def sheet : PT → Tab
  | .ax p q _ => [(⟨code p,[],0⟩,⟨code q,[],0⟩)]
  | .un (.or₀ _) x t => relocate (settle (code x) (low (code x)) (low (code x)) [false] [false]) (sheet t)
  | .un (.or₁ _) x t => relocate (settle (code x) (high (code x)) (high (code x)) [true] [true]) (sheet t)
  | .un .or₂ x t => relocate (settle (code x) (low (code x)) (high (code x)) [false] [true]) (sheet t)
  | .un .ctr x t => relocate (settle (code x) (two (code x)) (three (code x)) [] []) (sheet t)
  | .and x t u => join (code x) (low (code x)) (high (code x)) (sheet t) (sheet u)
  | _ => []

/-- The computed table draws the derivation. -/
theorem draws_sheet {t : PT} (h : t.WF) (k : Loose t) : ∃ e : Fin (sheet t).length ≃ t.Wire,
    ∀ {ι : Type} (f : t.Wire → ι), Draws (Perm.direct t f) (sheet t).table (f ∘ e) := by
  induction t with
  | ax p q a =>
    let e : Fin (sheet (.ax p q a)).length ≃ (PT.ax p q a).Wire :=
      ⟨fun _ => (),fun _ => ⟨0,Nat.one_pos⟩,fun k => Fin.ext (by
        have := k.isLt; change k.val < 1 at this; change 0 = k.val; omega),fun _ => rfl⟩
    refine ⟨e,fun {ι} f => ⟨fun u z s => ?_,fun u w => ?_⟩⟩
    · constructor
      · rintro ⟨g,l,m⟩
        change (if z = p then _ else if z = q then _ else _) = _ at l
        split_ifs at l with zp zq
        · cases l
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp m)
          exact ⟨(⟨0,Nat.one_pos⟩,false),rfl,Prod.ext ((dec_code p).trans zp.symm) rfl⟩
        · cases l
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp m)
          exact ⟨(⟨0,Nat.one_pos⟩,true),rfl,Prod.ext ((dec_code q).trans zq.symm) rfl⟩
      · rintro ⟨⟨⟨v,l⟩,b⟩,rfl,m⟩
        obtain rfl : v = 0 := Nat.lt_one_iff.mp l
        cases b with
        | false =>
          have zp : z = p := (congrArg Prod.fst m).symm.trans (dec_code p)
          have zs : s = [] := (congrArg Prod.snd m).symm
          subst zp zs
          exact ⟨Graph.point (f ()) false,ite_eq_left rfl,Multiset.mem_singleton_self _⟩
        | true =>
          have zq : z = q := (congrArg Prod.fst m).symm.trans (dec_code q)
          have zs : s = [] := (congrArg Prod.snd m).symm
          subst zq zs
          exact ⟨Graph.point (f ()) true,(ite_eq_right (Ne.symm h)).trans (ite_eq_left rfl),
            Multiset.mem_singleton_self _⟩
    · constructor
      · rintro ⟨z,g,l,m⟩
        change (if z = p then _ else if z = q then _ else _) = _ at l
        split_ifs at l with zp zq <;> cases l <;>
          exact (m.elim (Multiset.notMem_zero _) (Multiset.notMem_zero _)).elim
      · rintro ⟨⟨⟨v,l⟩,b⟩,⟨⟨v',l'⟩,b'⟩,_,_,m⟩
        obtain rfl : v = 0 := Nat.lt_one_iff.mp l
        have : bit 0 (pos v' b') = true := by cases b <;> exact m
        rw [bit_none] at this; cases this
  | un r x t ih =>
    obtain ⟨w,s,free⟩ := h
    cases r with
    | or₀ C =>
      obtain ⟨e,d⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=low (code x)) (j:=low (code x))
        (s:=[false]) (t:=[false]) (sheet t)
      rw [dec_low,dec_code] at same
      obtain ⟨e',p,q⟩ := same.symm
      refine ⟨e'.trans e,fun {ι} f => ?_⟩
      obtain ⟨g,ga⟩ : ∃ g, Perm.direct t f (0 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by simp only [Perm.URule.seq,(direct_none w f _).mp n]; rfl)
      refine ((d f).move (x:=x) (s:=[false]) (N':=Perm.direct (.un (.or₀ C) x t) f)
        (m:=fork false g .empty) (digit_ne 0 x) ((direct_none w f x).mpr free) ga ?_ ?_
        (fun z zx za => ?_) (fun u q => ?_) fun u v => ?_).same e' p q
      · change (if x = x then _ else _) = _
        rw [ite_eq_left rfl]
        simp only [Perm.URule.graph,ga]; rfl
      · change (if 0 :: x = x then _ else if 0 :: x ∈ [0].map (· :: x) then none else _) = _
        rw [ite_eq_right (digit_ne 0 x),ite_eq_left (by simp)]
      · change (if z = x then _ else if z ∈ [0].map (· :: x) then none else _) = _
        rw [ite_eq_right zx,ite_eq_right (by simp [za])]
      · exact single_or₀
      · rw [linked_fork]; simp [Graph.Linked,Graph.empty]
    | or₁ C =>
      obtain ⟨e,d⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=high (code x)) (j:=high (code x))
        (s:=[true]) (t:=[true]) (sheet t)
      rw [dec_high,dec_code] at same
      obtain ⟨e',p,q⟩ := same.symm
      refine ⟨e'.trans e,fun {ι} f => ?_⟩
      obtain ⟨g,ga⟩ : ∃ g, Perm.direct t f (1 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by simp only [Perm.URule.seq,(direct_none w f _).mp n]; rfl)
      refine ((d f).move (x:=x) (s:=[true]) (N':=Perm.direct (.un (.or₁ C) x t) f)
        (m:=fork false .empty g) (digit_ne 1 x) ((direct_none w f x).mpr free) ga ?_ ?_
        (fun z zx za => ?_) (fun u q => ?_) fun u v => ?_).same e' p q
      · change (if x = x then _ else _) = _
        rw [ite_eq_left rfl]
        simp only [Perm.URule.graph,ga]; rfl
      · change (if 1 :: x = x then _ else if 1 :: x ∈ [1].map (· :: x) then none else _) = _
        rw [ite_eq_right (digit_ne 1 x),ite_eq_left (by simp)]
      · change (if z = x then _ else if z ∈ [1].map (· :: x) then none else _) = _
        rw [ite_eq_right zx,ite_eq_right (by simp [za])]
      · exact single_or₁
      · rw [linked_fork]; simp [Graph.Linked,Graph.empty]
    | or₂ =>
      obtain ⟨e,d⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=low (code x)) (j:=high (code x)) (s:=[false])
        (t:=[true]) (sheet t)
      rw [dec_low,dec_high,dec_code] at same
      obtain ⟨e',p,q⟩ := same.symm
      refine ⟨e'.trans e,fun {ι} f => ?_⟩
      obtain ⟨g,ga⟩ : ∃ g, Perm.direct t f (0 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by simp only [Perm.URule.seq,(direct_none w f _).mp n])
      obtain ⟨k',gb⟩ : ∃ g, Perm.direct t f (1 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by
          simp only [Perm.URule.seq,(direct_none w f _).mp n]
          cases t.concl (0 :: x) <;> rfl)
      refine (un_drawn w (r:=.or₂) rfl Nat.zero_ne_one free (d f) ga gb (m:=fork false g k')
        (by simp only [Perm.URule.graph,ga,gb]) (fun u q => ?_)
        fun u v => by rw [linked_fork]; simp).same e' p q
      change (u,q) ∈ Multiset.map _ _ + Multiset.map _ _ ↔ _
      rw [Multiset.mem_add,Multiset.mem_map,Multiset.mem_map]
      refine or_congr ?_ ?_ <;>
      · constructor
        · rintro ⟨⟨u',r⟩,m,n⟩
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj n
          exact ⟨r,rfl,m⟩
        · rintro ⟨r,rfl,m⟩
          exact ⟨(u,r),m,rfl⟩
    | ctr =>
      obtain ⟨e,d⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=two (code x)) (j:=three (code x)) (s:=[])
        (t:=[]) (sheet t)
      rw [dec_two,dec_three,dec_code] at same
      obtain ⟨e',p,q⟩ := same.symm
      refine ⟨e'.trans e,fun {ι} f => ?_⟩
      obtain ⟨g,ga⟩ : ∃ g, Perm.direct t f (2 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by simp only [Perm.URule.seq,(direct_none w f _).mp n])
      obtain ⟨k',gb⟩ : ∃ g, Perm.direct t f (3 :: x) = some g := Option.ne_none_iff_exists'.mp
        fun n => s (by
          simp only [Perm.URule.seq,(direct_none w f _).mp n]
          cases t.concl (2 :: x) <;> rfl)
      refine (un_drawn w (r:=.ctr) rfl (by decide) free (d f) ga gb (m:=merge g k')
        (by simp only [Perm.URule.graph,ga,gb]) (fun u q => ?_)
        fun u v => linked_merge).same e' p q
      change (u,q) ∈ g.vertices + k'.vertices ↔ _
      simp [Multiset.mem_add]
  | and x t u i j =>
    obtain ⟨w,w',s,s',free,free',dis⟩ := h
    obtain ⟨e,d⟩ := i w k.1
    obtain ⟨e₁,d'⟩ := j w' k.2
    have same := same_join (c:=code x) (i:=low (code x)) (j:=high (code x)) (T:=sheet t)
      (S:=sheet u)
    rw [dec_low,dec_high,dec_code] at same
    obtain ⟨e',p,q⟩ := same.symm
    refine ⟨e'.trans (Equiv.sumCongr e e₁),fun {ι} f => ?_⟩
    let f₀ : t.Wire → ι := f ∘ Sum.inl
    let f₁ : u.Wire → ι := f ∘ Sum.inr
    obtain ⟨g,ga⟩ : ∃ g, Perm.direct t f₀ (0 :: x) = some g := Option.ne_none_iff_exists'.mp
      fun n => s ((direct_none w f₀ _).mp n)
    obtain ⟨k',gb⟩ : ∃ g, Perm.direct u f₁ (1 :: x) = some g := Option.ne_none_iff_exists'.mp
      fun n => s' ((direct_none w' f₁ _).mp n)
    have eq : (Sum.elim (f₀ ∘ e) (f₁ ∘ e₁)) = f ∘ Equiv.sumCongr e e₁ := by
      funext k; cases k <;> rfl
    have := ((d f₀).binary (d' f₁) (N':=Perm.direct (.and x t u) f) (x:=x) (by simp)
      (digit_ne 0 x) (digit_ne 1 x) ((direct_none w f₀ x).mpr free)
      ((direct_none w' f₁ x).mpr free') (fun z => (dis z).imp (direct_none w f₀ z).mpr
        (direct_none w' f₁ z).mpr) ga gb ?_ ?_ ?_ fun z zx za zb => ?_).same e' p q
    · rw [eq] at this; exact this
    · change (if x = x then _ else _) = _
      rw [ite_eq_left rfl]
      change Perm.andV _ x (Perm.direct t f₀) (Perm.direct u f₁) = _
      simp only [Perm.andV,ga,gb]
    · change (if 0 :: x = x then _ else if 0 :: x = 0 :: x then none else _) = _
      rw [ite_eq_right (digit_ne 0 x),ite_eq_left rfl]
    · change (if 1 :: x = x then _ else if 1 :: x = 0 :: x then none else
        if 1 :: x = 1 :: x then none else _) = _
      rw [ite_eq_right (digit_ne 1 x),ite_eq_right (by simp),ite_eq_left rfl]
    · change (if z = x then _ else if z = 0 :: x then none else
        if z = 1 :: x then none else _) = _
      rw [ite_eq_right zx,ite_eq_right za,ite_eq_right zb]
  | mix => exact k.elim

/-- The labels of the computed table. -/
theorem named_sheet {t : PT} (h : t.WF) (k : Loose t) : Named t.concl (sheet t).table := by
  induction t with
  | ax p q a =>
    refine ⟨fun _ => a,fun ⟨⟨v,l⟩,b⟩ => ?_⟩
    obtain rfl : v = 0 := Nat.lt_one_iff.mp l
    cases b with
    | false => exact ⟨lit a false,(ite_eq_left (dec_code p)),rfl⟩
    | true =>
      exact ⟨lit a true,(ite_eq_right fun e => h ((dec_code q).symm.trans e).symm).trans
        (ite_eq_left (dec_code q)),rfl⟩
  | un r x t ih =>
    obtain ⟨w,s,free⟩ := h
    have off (a b : ℕ) (dig : r.digits = [a,b]) (z : Addr) (zx : z ≠ x) (za : z ≠ a :: x)
        (zb : z ≠ b :: x) : (PT.un r x t).concl z = t.concl z := by
      change (if z = x then _ else if z ∈ r.digits.map (· :: x) then none else _) = _
      rw [ite_eq_right zx,ite_eq_right (by rw [dig]; simp [za,zb])]
    have at_ : (PT.un r x t).concl x = r.seq x t.concl := ite_eq_left rfl
    cases r with
    | or₀ C =>
      obtain ⟨n,l⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=low (code x)) (j:=low (code x))
        (s:=[false]) (t:=[false]) (sheet t)
      rw [dec_low,dec_code] at same
      refine Named.like (U:=⟨fun v => gather x (0 :: x) (0 :: x) [false] [false]
        ((sheet t).table.loc v),(sheet t).table.adj⟩) ⟨n,fun v => ?_⟩ same.symm
      cases ha : t.concl (0 :: x) with
      | none => exact (s (by simp only [Perm.URule.seq,ha]; rfl)).elim
      | some A =>
        exact leaf_gather ha ha (at_.trans (by simp only [Perm.URule.seq,ha]; rfl)) free
          (fun z zx za _ => (ite_eq_right zx).trans (ite_eq_right (by simp [Perm.URule.digits,za])))
          (C:=disj A C) (s:=[false]) (t:=[false]) (fun _ _ h => h) (fun _ _ h => h) (l v)
    | or₁ C =>
      obtain ⟨n,l⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=high (code x)) (j:=high (code x))
        (s:=[true]) (t:=[true]) (sheet t)
      rw [dec_high,dec_code] at same
      refine Named.like (U:=⟨fun v => gather x (1 :: x) (1 :: x) [true] [true]
        ((sheet t).table.loc v),(sheet t).table.adj⟩) ⟨n,fun v => ?_⟩ same.symm
      cases ha : t.concl (1 :: x) with
      | none => exact (s (by simp only [Perm.URule.seq,ha]; rfl)).elim
      | some A =>
        exact leaf_gather ha ha (at_.trans (by simp only [Perm.URule.seq,ha]; rfl)) free
          (fun z zx za _ => (ite_eq_right zx).trans (ite_eq_right (by simp [Perm.URule.digits,za])))
          (C:=disj C A) (s:=[true]) (t:=[true]) (fun _ _ h => h) (fun _ _ h => h) (l v)
    | or₂ =>
      obtain ⟨n,l⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=low (code x)) (j:=high (code x)) (s:=[false])
        (t:=[true]) (sheet t)
      rw [dec_low,dec_high,dec_code] at same
      refine Named.like (U:=⟨fun v => gather x (0 :: x) (1 :: x) [false] [true]
        ((sheet t).table.loc v),(sheet t).table.adj⟩) ⟨n,fun v => ?_⟩ same.symm
      cases ha : t.concl (0 :: x) with
      | none => exact (s (by simp only [Perm.URule.seq,ha])).elim
      | some A =>
        cases hb : t.concl (1 :: x) with
        | none => exact (s (by simp only [Perm.URule.seq,ha,hb])).elim
        | some B =>
          exact leaf_gather ha hb (at_.trans (by simp only [Perm.URule.seq,ha,hb])) free
            (off 0 1 rfl) (C:=disj A B) (s:=[false]) (t:=[true]) (fun _ _ h => h) (fun _ _ h => h) (l v)
    | ctr =>
      obtain ⟨n,l⟩ := ih w k
      have same := same_relocate (c:=code x) (i:=two (code x)) (j:=three (code x)) (s:=[])
        (t:=[]) (sheet t)
      rw [dec_two,dec_three,dec_code] at same
      refine Named.like (U:=⟨fun v => gather x (2 :: x) (3 :: x) [] []
        ((sheet t).table.loc v),(sheet t).table.adj⟩) ⟨n,fun v => ?_⟩ same.symm
      cases ha : t.concl (2 :: x) with
      | none => exact (s (by simp only [Perm.URule.seq,ha])).elim
      | some A =>
        cases hb : t.concl (3 :: x) with
        | none => exact (s (by simp only [Perm.URule.seq,ha,hb])).elim
        | some B =>
          by_cases e : B = A ∧ Perm.contractible A = true
          · obtain ⟨rfl,c⟩ := e
            exact leaf_gather ha hb (at_.trans (by simp only [Perm.URule.seq,ha,hb]; simp [c]))
              free (off 2 3 rfl) (C:=B) (s:=[]) (t:=[]) (fun _ _ h => h)
              (fun _ _ h => h) (l v)
          · exact (s (by simp only [Perm.URule.seq,ha,hb]; exact ite_eq_right e)).elim
  | and x t u i j =>
    obtain ⟨w,w',s,s',free,free',dis⟩ := h
    obtain ⟨n,l⟩ := i w k.1
    obtain ⟨n',l'⟩ := j w' k.2
    have same := same_join (c:=code x) (i:=low (code x)) (j:=high (code x)) (T:=sheet t)
      (S:=sheet u)
    rw [dec_low,dec_high,dec_code] at same
    refine Named.like ⟨Sum.elim n n',?_⟩ same.symm
    obtain ⟨A,ha⟩ := Option.ne_none_iff_exists'.mp s
    obtain ⟨B,hb⟩ := Option.ne_none_iff_exists'.mp s'
    have at_ : (PT.and x t u).concl x = some (conj A B) := (ite_eq_left rfl).trans (by
      simp only [Perm.andSeq,Perm.andV,ha,hb])
    have off (z : Addr) (zx : z ≠ x) (za : z ≠ 0 :: x) (zb : z ≠ 1 :: x) :
        (PT.and x t u).concl z = (t.concl z).or (u.concl z) :=
      (ite_eq_right zx).trans ((ite_eq_right za).trans (ite_eq_right zb))
    rintro ⟨v|v,c⟩
    · obtain ⟨D,p,q⟩ := l (v,c)
      change Leaf _ (if ((sheet t).table.loc (v,c)).1 = 0 :: x then _ else _) _
      split_ifs with h
      · rw [h,ha] at p; cases p
        exact ⟨_,at_,q⟩
      · have n := (dis ((sheet t).table.loc (v,c)).1).resolve_left (by rw [p]; simp)
        refine ⟨D,(off _ (fun e => ?_) h fun e => ?_).trans (by rw [p]; rfl),q⟩
        · rw [e,free] at p; cases p
        · rw [e] at n; exact s' n
    · obtain ⟨D,p,q⟩ := l' (v,c)
      change Leaf _ (if ((sheet u).table.loc (v,c)).1 = 1 :: x then _ else _) _
      split_ifs with h
      · rw [h,hb] at p; cases p
        exact ⟨_,at_,q⟩
      · have n := (dis ((sheet u).table.loc (v,c)).1).resolve_right (by rw [p]; simp)
        refine ⟨D,(off _ (fun e => ?_) (fun e => ?_) h).trans (by rw [n,p]; rfl),q⟩
        · rw [e,free'] at p; cases p
        · rw [e] at n; exact s n
  | mix => exact k.elim

/-- The coupling of a derivation has the computed table. -/
theorem loose_shows {t : PT} {Γ : ASeq} (h : Perm.Proves t Γ) (k : Loose t) :
    (ofAnnals (strongProof h)).Shows (sheet t).table := by
  obtain ⟨e,d⟩ := draws_sheet h.1 k
  have d := d id
  obtain ⟨n,named⟩ := named_sheet h.1 k
  rw [h.2.1] at named
  let X := strongProof h
  obtain ⟨φ,adj,col,rec⟩ := Image.strong_data h
  obtain ⟨ψ,adj',col',over⟩ := ofAnnals_data X
  let ψ' : X.W ≃ Token (ofAnnals X).ι := ψ.symm
  let χ : Token t.Wire ≃ Token (ofAnnals X).ι := φ.trans ψ'
  have back (u) : ψ (χ u) = φ u := ψ.apply_symm_apply _
  have key (w : X.W) : (ofAnnals X).loc (ψ' w) = Hughes.loc (X.h w) := by
    rw [← (ofAnnals X).site_loc]
    refine congrArg Hughes.loc ((over (ψ' w)).symm.trans (congrArg X.h ?_))
    exact ψ.apply_symm_apply w
  have edge (u v) : (ofAnnals X).C.Adj (χ u) (χ v) ↔ Weak.Edge (Perm.I t) u v := by
    refine Iff.trans ?_ (adj u v).symm
    rw [← back u,← back v]
    exact adj' _ _
  have link (u v) : (χ u).1 = (χ v).1 ↔ u.1 = v.1 := by
    refine Iff.trans ?_ (col u v).symm
    rw [← back u,← back v]
    exact col' _ _
  have place (v : Token (Fin (sheet t).length)) :
      (ofAnnals X).loc (χ (e v.1,v.2)) = (sheet t).table.loc v := by
    have r := (rec _ _ _).mp ((d.place (e v.1,v.2) _ _).mpr ⟨v,rfl,rfl⟩)
    exact (key _).trans (Prod.ext r.1 r.2)
  have sign (v : Token (Fin (sheet t).length)) : (χ (e v.1,v.2)).2 = v.2 := by
    have a := (ofAnnals X).leaf (χ (e v.1,v.2))
    rw [place] at a
    have := leaf_unique a (named v)
    generalize χ (e v.1,v.2) = u at this ⊢
    obtain ⟨u,b⟩ := u
    obtain ⟨v,c⟩ := v
    cases b <;> cases c <;> first | rfl | cases this
  let E (k : Fin (sheet t).length) : (ofAnnals X).ι := (χ (e k,false)).1
  have tok (v : Token (Fin (sheet t).length)) : (E v.1,v.2) = χ (e v.1,v.2) :=
    Prod.ext ((link _ _).mpr rfl) (sign v).symm
  have bij : Function.Bijective E := by
    refine ⟨fun k l q => e.injective ((link _ _).mp q),fun i => ?_⟩
    obtain ⟨⟨w,b⟩,q⟩ := χ.surjective (i,false)
    obtain ⟨k,rfl⟩ := e.surjective w
    exact ⟨k,((link (e k,false) (e k,b)).mpr rfl).trans (congrArg Prod.fst q)⟩
  refine ⟨Equiv.ofBijective E bij,fun u v => ?_,fun u => ?_⟩
  · change (ofAnnals X).C.Adj (E u.1,u.2) (E v.1,v.2) ↔ _
    rw [tok,tok,edge]
    refine (d.edge _ _).trans ⟨?_,fun a => ⟨u,v,rfl,rfl,a⟩⟩
    rintro ⟨u',v',p,q,a⟩
    have inj {u v : Token (Fin (sheet t).length)} (h : (e u.1,u.2) = (e v.1,v.2)) : u = v :=
      Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
    exact inj p ▸ inj q ▸ a
  · change (ofAnnals X).loc (E u.1,u.2) = _
    rw [tok,place]

/-- A rule with one input. -/
def lonely (f : Formula → Formula) (c i : ℕ) (G : Ctx) : Option Ctx :=
  match find i G, find c G with
  | some A, none => some ((c,f A) :: drop i G)
  | _, _ => none

lemma lonely_spec {f : Formula → Formula} (h : lonely f c i G = some H) :
    ∃ A, find i G = some A ∧ find c G = none ∧ H = (c,f A) :: drop i G := by
  unfold lonely at h
  split at h
  · exact ⟨_,‹_›,‹_›,(Option.some.inj h).symm⟩
  · cases h

/-- The conclusion of a derivation without Mix, if it is well-formed. -/
def probe : PT → Option Ctx
  | .ax p q a => cond (Nat.beq (code p) (code q)) none
      (some [(code p,lit a false),(code q,lit a true)])
  | .un (.or₀ C) x t => (probe t).bind (lonely (fun A => disj A C) (code x) (low (code x)))
  | .un (.or₁ C) x t => (probe t).bind (lonely (fun A => disj C A) (code x) (high (code x)))
  | .un .or₂ x t => (probe t).bind (unary (fun A B => some (disj A B)) (code x) (low (code x))
      (high (code x)))
  | .un .ctr x t => (probe t).bind (unary (fun A B => cond (eqv B A)
      (cond (Perm.contractible A) (some A) none) none) (code x) (two (code x)) (three (code x)))
  | .and x t u => (probe t).bind fun G => (probe u).bind fun H => binary (code x) G H
  | _ => none

/-- A checked derivation is well-formed, and its conclusion is the computed one. -/
theorem probe_spec {t : PT} (h : probe t = some G) : t.WF ∧ Loose t ∧ t.concl = seqOf G := by
  induction t generalizing G with
  | ax p q a =>
    change cond (Nat.beq (code p) (code q)) _ _ = _ at h
    by_cases e : code p = code q
    · rw [beq_iff.mpr e] at h; cases h
    · rw [beq_false.mpr e] at h
      obtain rfl := Option.some.inj h
      refine ⟨fun k => e (congrArg code k),trivial,funext fun z => ?_⟩
      change (if z = p then _ else if z = q then _ else _) = find (code z) _
      rw [find_cons,find_cons]
      simp only [code_iff,eq_comm (a:=p),eq_comm (a:=q)]
      rfl
  | un r x t ih =>
    cases r with
    | or₀ C =>
      obtain ⟨K,k,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,b,e⟩ := ih k
      obtain ⟨A,ha,hc,rfl⟩ := lonely_spec h
      rw [code_low] at *
      have ha : seqOf K (0 :: x) = some A := ha
      have s : (Perm.URule.or₀ C).seq x t.concl = some (disj A C) := by
        rw [e]; simp only [Perm.URule.seq,ha]; rfl
      refine ⟨⟨w,by rw [s]; simp,by rw [e]; exact hc⟩,b,funext fun z => ?_⟩
      change (if z = x then (Perm.URule.or₀ C).seq x t.concl else if z ∈ [0].map (· :: x)
        then none else t.concl z) = find (code z) _
      rw [s,e,find_cons,find_drop]
      simp only [code_iff,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
        eq_comm (a:=x)]
      rfl
    | or₁ C =>
      obtain ⟨K,k,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,b,e⟩ := ih k
      obtain ⟨A,ha,hc,rfl⟩ := lonely_spec h
      rw [code_high] at *
      have ha : seqOf K (1 :: x) = some A := ha
      have s : (Perm.URule.or₁ C).seq x t.concl = some (disj C A) := by
        rw [e]; simp only [Perm.URule.seq,ha]; rfl
      refine ⟨⟨w,by rw [s]; simp,by rw [e]; exact hc⟩,b,funext fun z => ?_⟩
      change (if z = x then (Perm.URule.or₁ C).seq x t.concl else if z ∈ [1].map (· :: x)
        then none else t.concl z) = find (code z) _
      rw [s,e,find_cons,find_drop]
      simp only [code_iff,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
        eq_comm (a:=x)]
      rfl
    | or₂ =>
      obtain ⟨K,k,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,b,e⟩ := ih k
      obtain ⟨A,B,C,ha,hb,hc,s,rfl⟩ := unary_spec h
      obtain rfl := Option.some.inj s
      rw [code_low,code_high] at *
      have s : Perm.URule.or₂.seq x t.concl = some (disj A B) := by
        rw [e]
        have ha : seqOf K (0 :: x) = some A := ha
        have hb : seqOf K (1 :: x) = some B := hb
        simp only [Perm.URule.seq,ha,hb]
      exact ⟨⟨w,by rw [s]; simp,by rw [e]; exact hc⟩,b,concl_unary rfl e s⟩
    | ctr =>
      obtain ⟨K,k,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,b,e⟩ := ih k
      obtain ⟨A,B,C,ha,hb,hc,s,rfl⟩ := unary_spec h
      rw [code_two,code_three] at *
      have s : Perm.URule.ctr.seq x t.concl = some C := by
        rw [e]
        have ha : seqOf K (2 :: x) = some A := ha
        have hb : seqOf K (3 :: x) = some B := hb
        simp only [Perm.URule.seq,ha,hb]
        cases e₁ : eqv B A <;> rw [e₁] at s
        · cases s
        cases e₂ : Perm.contractible A <;> rw [e₂] at s
        · cases s
        rw [ite_eq_left ⟨eqv_iff.mp e₁,rfl⟩]
        exact s
      exact ⟨⟨w,by rw [s]; simp,by rw [e]; exact hc⟩,b,concl_unary rfl e s⟩
  | and x t u i j =>
    obtain ⟨K,k,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨L,l,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,b,e⟩ := i k
    obtain ⟨w',b',e'⟩ := j l
    obtain ⟨A,B,ha,hb,hc,hc',s,rfl⟩ := binary_spec h
    rw [code_low,code_high] at *
    have dis : Perm.Disj (seqOf K) (seqOf L) := fun z => separate_spec s (code z)
    have ha : seqOf K (0 :: x) = some A := ha
    have hb : seqOf L (1 :: x) = some B := hb
    have na : seqOf L (0 :: x) = none := (dis _).resolve_left (by rw [ha]; simp)
    have nb : seqOf K (1 :: x) = none := (dis _).resolve_right (by rw [hb]; simp)
    refine ⟨⟨w,w',?_,?_,?_,?_,?_⟩,⟨b,b'⟩,funext fun z => ?_⟩
    · rw [e,ha]; simp
    · rw [e',hb]; simp
    · rw [e]; exact hc
    · rw [e']; exact hc'
    · rw [e,e']; exact dis
    · change (if z = x then Perm.andV conj x t.concl u.concl else if z = 0 :: x then none else
        if z = 1 :: x then none else (t.concl z).or (u.concl z)) = find (code z) _
      rw [e,e',find_cons,find_app,find_drop,find_drop]
      simp only [code_iff,eq_comm (a:=x)]
      by_cases zx : z = x
      · rw [ite_eq_left zx,ite_eq_left zx]
        simp only [Perm.andV,ha,hb]
      rw [ite_eq_right zx,ite_eq_right zx]
      by_cases za : z = 0 :: x
      · rw [ite_eq_left za,ite_eq_left za,ite_eq_right (by rw [za]; simp)]
        exact (congrArg (fun z => seqOf L z) za ▸ na).symm
      by_cases zb : z = 1 :: x
      · rw [ite_eq_right za,ite_eq_left zb,ite_eq_right za,ite_eq_left zb]
        have : find (code z) K = none := (congrArg (fun z => seqOf K z) zb).trans nb
        rw [this]; rfl
      · rw [ite_eq_right za,ite_eq_right zb,ite_eq_right za,ite_eq_right zb]; rfl
  | mix => cases h

end PWS.LKStar.Hughes.Eval
