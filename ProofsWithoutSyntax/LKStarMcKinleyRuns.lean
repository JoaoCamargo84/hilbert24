import ProofsWithoutSyntax.LKStarMcKinleyAlternate

/-!
# Alternating cycles in a net with a duplicated part

The combinatorial core of McKinley's Proposition 58. A cycle of the new net is
projected to the old one. It either stays in one copy, or avoids the copies, or
leaves the duplicated part. The last case is excluded: a run outside the part that
comes back must use both halves of the cut, so there is only one run, and the rest
of the cycle would connect the two copies inside the part.
-/

namespace PWS.LKStar.McKinley

variable {N T N' T' : Type} {S : N → T → T → Prop} {w : T → T}
  {S' : N' → T' → T' → Prop} {w' : T' → T'}

/-- Cyclic induction. -/
lemma Alternating.around {l : List (Item N T)} (h : Alternating S w l) {p : Item N T → Prop}
    (step : ∀ e ∈ l, ∀ f ∈ l, Next w e f → p e → p f) {e f : Item N T} (he : e ∈ l) (hf : f ∈ l)
    (k : p e) : p f := by
  obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp he
  set e' := e with he'
  have r : (x ++ e :: y).IsRotated (e :: y ++ x) := List.isRotated_append
  have c := h.closed
  rw [Cycle.coe_eq_coe.mpr r,List.cons_append,Cycle.chain_coe_cons] at c
  have go : ∀ (t : List (Item N T)) (e), p e → (∀ g ∈ e :: t, g ∈ x ++ e' :: y) →
      List.IsChain (Next w) (e :: t) → ∀ g ∈ e :: t, p g := by
    intro t
    induction t with
    | nil => intro e k _ _ g m; exact List.mem_singleton.mp m ▸ k
    | cons f t ih =>
      intro e k m c g n
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp c
      rcases List.mem_cons.mp n with rfl|n
      · exact k
      · exact ih f (step e (m e (by simp)) f (m f (by simp)) a k)
          (fun g h => m g (List.mem_cons_of_mem _ h)) b g n
  refine go (y ++ x ++ [e']) e' k (fun g h => ?_) c f ?_
  · simp at h ⊢; tauto
  · simp at hf ⊢; tauto

/-- The first run that comes back. -/
lemma first_run {I : T → Prop} : ∀ (t : List (Item N T)) (e : Item N T),
    List.IsChain (Next w) (e :: t) → (∀ z, (e :: t).getLast? = some z → I z.b) →
    ∃ r rest, e :: t = r ++ rest ∧ r.head? = some e ∧ (∃ z, r.getLast? = some z ∧ I z.b) ∧
      List.IsChain (fun e f => Next w e f ∧ ¬ I e.b) r := by
  intro t
  induction t with
  | nil =>
    intro e _ h
    exact ⟨[e],[],by simp,rfl,⟨e,rfl,h e rfl⟩,List.isChain_singleton _⟩
  | cons f t ih =>
    intro e c h
    by_cases k : I e.b
    · exact ⟨[e],f :: t,by simp,rfl,⟨e,rfl,k⟩,List.isChain_singleton _⟩
    obtain ⟨a,b⟩ := List.isChain_cons_cons.mp c
    obtain ⟨r,rest,eq,hd,⟨z,hz,iz⟩,ch⟩ := ih f b (by simpa using h)
    obtain ⟨r,rfl⟩ : ∃ r', r = f :: r' := by
      cases r with
      | nil => cases hd
      | cons g r => cases hd; exact ⟨r,rfl⟩
    exact ⟨e :: f :: r,rest,by rw [eq]; rfl,rfl,⟨z,by simpa using hz,iz⟩,
      List.isChain_cons_cons.mpr ⟨⟨a,k⟩,ch⟩⟩

/-- No alternating path through tensors outside the part leaves the part and comes back. -/
def Convex (S : N → T → T → Prop) (w : T → T) (I : T → Prop) (part : N → Prop) : Prop :=
  ∀ l : List (Item N T), Good S l → List.IsChain (fun e f => Next w e f ∧ ¬ I e.b) l →
    (∀ e ∈ l, ¬ part e.at_) → (∃ e, l.head? = some e ∧ I e.a) →
    ¬ ∃ e, l.getLast? = some e ∧ I e.b

/-- A net with two copies of the part I. The cut c becomes c₁ and c₂. -/
structure Doubling (S : N → T → T → Prop) (w : T → T) (S' : N' → T' → T' → Prop) (w' : T' → T')
    (I : T → Prop) (part : N → Prop) (π : N' → N) (ρ : T' → T) (side : T' → Bool)
    (c₁ c₂ : N') : Prop where
  sep : ∀ {n a b}, S' n a b → S (π n) (ρ a) (ρ b)
  pair : ∀ a, ρ (w' a) = w (ρ a)
  same : ∀ a, side (w' a) = side a
  pairs : ∀ a, I (w a) ↔ I a
  inner : ∀ {n a b}, part (π n) → S' n a b → I (ρ a) ∧ I (ρ b) ∧ side a = side b
  one : ∀ {n m a b x y}, part (π n) → π n = π m → S' n a b → S' m x y → side a = side x → n = m
  two : ∀ {n m a b x y}, ¬ part (π n) → π n = π m → S' n a b → S' m x y →
    n = m ∨ n = c₁ ∧ m = c₂ ∨ n = c₂ ∧ m = c₁
  cut₁ : ∀ {a b}, S' c₁ a b → I (ρ a) ∧ side a = false ∧ ¬ I (ρ b) ∨
    I (ρ b) ∧ side b = false ∧ ¬ I (ρ a)
  cut₂ : ∀ {a b}, S' c₂ a b → I (ρ a) ∧ side a = true ∧ ¬ I (ρ b) ∨
    I (ρ b) ∧ side b = true ∧ ¬ I (ρ a)

namespace Doubling

variable {I : T → Prop} {part : N → Prop} {π : N' → N} {ρ : T' → T} {side : T' → Bool}
  {c₁ c₂ : N'}

/-- Forget the copies. -/
def proj (π : N' → N) (ρ : T' → T) (e : Item N' T') : Item N T := ⟨π e.at_,ρ e.a,ρ e.b⟩

variable (D : Doubling S w S' w' I part π ρ side c₁ c₂)
include D

lemma good {l : List (Item N' T')} (g : Good S' l)
    (h : ∀ e ∈ l, ∀ f ∈ l, π e.at_ = π f.at_ → e.at_ = f.at_) : Good S (l.map (proj π ρ)) := by
  refine ⟨?_,?_⟩
  · intro e n
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp n
    exact D.sep (g.1 f m)
  · rw [List.map_map]
    exact List.Nodup.map_on (fun e m f n q => List.inj_on_of_nodup_map g.2 m n (h e m f n q))
      (List.Nodup.of_map _ g.2)

lemma next {e f : Item N' T'} (h : Next w' e f) : Next w (proj π ρ e) (proj π ρ f) := by
  unfold Next at h
  change w (ρ e.b) = ρ f.a
  rw [← D.pair,h]

lemma crosses {r : List (Item N' T')} (V : Convex S w I part) (g : Good S' r)
    (c : List.IsChain (fun e f => Next w' e f ∧ ¬ I (ρ e.b)) r) (o : ∀ e ∈ r, ¬ part (π e.at_))
    {x z : Item N' T'} (hx : r.head? = some x) (ix : I (ρ x.a)) (hz : r.getLast? = some z)
    (iz : I (ρ z.b)) :
    c₁ ∈ r.map Item.at_ ∧ side x.a ≠ side z.b := by
  have hd {e} (m : e ∈ r) (i : I (ρ e.a)) : e = x := by
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp m
    cases k : p.getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp k] at hx; exact Option.some.inj hx
    | some d =>
      have := (List.isChain_append.mp c).2.2 d k e rfl
      exact absurd ((D.pairs _).mp (by rw [← D.pair,this.1]; exact i)) this.2
  have lt {e} (m : e ∈ r) (i : I (ρ e.b)) : e = z := by
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp m
    cases q with
    | nil => rw [List.getLast?_append] at hz; exact Option.some.inj hz
    | cons f q =>
      have := (List.isChain_cons_cons.mp (List.isChain_append.mp c).2.1).1
      exact absurd i this.2
  by_cases both : c₁ ∈ r.map Item.at_ ∧ c₂ ∈ r.map Item.at_
  · refine ⟨both.1,?_⟩
    obtain ⟨e,m,he⟩ := List.mem_map.mp both.1
    obtain ⟨f,n,hf⟩ := List.mem_map.mp both.2
    have a := D.cut₁ (he ▸ g.1 e m)
    have b := D.cut₂ (hf ▸ g.1 f n)
    rcases a with ⟨i,a,-⟩|⟨i,a,-⟩ <;> rcases b with ⟨j,b,-⟩|⟨j,b,-⟩
    · rw [hd m i] at a; rw [hd n j,a] at b; cases b
    · rw [hd m i] at a; rw [lt n j] at b; rw [a,b]; decide
    · rw [lt m i] at a; rw [hd n j] at b; rw [a,b]; decide
    · rw [lt m i] at a; rw [lt n j,a] at b; cases b
  · refine (V (r.map (proj π ρ)) (D.good g ?_) ?_ ?_ ?_ ?_).elim
    · intro e m f n q
      rcases D.two (o e m) q (g.1 e m) (g.1 f n) with k|⟨k,l⟩|⟨k,l⟩
      · exact k
      · exact (both ⟨k ▸ List.mem_map_of_mem m,l ▸ List.mem_map_of_mem n⟩).elim
      · exact (both ⟨l ▸ List.mem_map_of_mem n,k ▸ List.mem_map_of_mem m⟩).elim
    · rw [List.isChain_map]
      exact c.imp fun e f h => ⟨D.next h.1,h.2⟩
    · intro e n
      obtain ⟨f,m,rfl⟩ := List.mem_map.mp n
      exact o f m
    · exact ⟨_,by rw [List.head?_map,hx]; rfl,ix⟩
    · exact ⟨_,by rw [List.getLast?_map,hz]; rfl,iz⟩

lemma project {l : List (Item N' T')} (h : Alternating S' w' l)
    (k : ∀ e ∈ l, ∀ f ∈ l, π e.at_ = π f.at_ → e.at_ = f.at_) :
    Alternating S w (l.map (proj π ρ)) := by
  refine ⟨by simpa using h.ne,D.good h.good k,?_⟩
  rw [← Cycle.map_coe,Cycle.chain_map]
  exact h.closed.imp fun _ _ => D.next

theorem no_cycle (V : Convex S w I part) (A : ∀ l, ¬ Alternating S w l)
    (l : List (Item N' T')) : ¬ Alternating S' w' l := by
  intro h
  have inI {e f : Item N' T'} (n : Next w' e f) : I (ρ e.b) ↔ I (ρ f.a) := by
    rw [← n,D.pair,D.pairs]
  by_cases o : ∃ e ∈ l, ¬ part (π e.at_) ∧ I (ρ e.a)
  · obtain ⟨e,m,oe,ie⟩ := o
    obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp m
    have h : Alternating S' w' (e :: (y ++ x)) := by
      rcases x with _|⟨x,xs⟩
      · simpa using h
      · simpa using h.rotate
    generalize y ++ x = t at h
    have c := h.closed
    rw [Cycle.chain_coe_cons,← List.cons_append] at c
    obtain ⟨c,-,close⟩ := List.isChain_append.mp c
    have fin (z) (hz : (e :: t).getLast? = some z) : Next w' z e := close z hz e rfl
    have last (z) (hz : (e :: t).getLast? = some z) : I (ρ z.b) := (inI (fin z hz)).mpr ie
    obtain ⟨r,rest,eq,hx,⟨z,hz,iz⟩,cr⟩ := first_run (I:=fun a => I (ρ a)) t e c last
    have gd := h.good
    rw [eq] at gd c fin last
    have outer {r : List (Item N' T')} {x} (g : Good S' r) (ox : ¬ part (π x.at_))
        (hx : r.head? = some x) (cr : List.IsChain (fun e f => Next w' e f ∧ ¬ I (ρ e.b)) r) :
        ∀ e ∈ r, ¬ part (π e.at_) := by
      intro f m p
      have i := (D.inner p (g.1 f m)).1
      obtain ⟨u,q,rfl⟩ := List.mem_iff_append.mp m
      cases k : u.getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff.mp k] at hx
        exact ox (Option.some.inj hx ▸ p)
      | some d =>
        have := (List.isChain_append.mp cr).2.2 d k f rfl
        exact this.2 ((inI this.1).mpr i)
    have gr : Good S' r := gd.sub (List.sublist_append_left _ _)
    obtain ⟨in₁,ne⟩ := D.crosses V gr cr (outer gr oe hx cr) hx ie hz iz
    -- all later items stay inside
    have sides : ∀ (rest : List (Item N' T')) (z : Item N' T'), I (ρ z.b) →
        List.IsChain (Next w') (z :: rest) → Good S' rest → c₁ ∉ rest.map Item.at_ →
        (∀ y, (z :: rest).getLast? = some y → I (ρ y.b)) →
        ∀ y, (z :: rest).getLast? = some y → side y.b = side z.b := by
      intro rest
      induction rest with
      | nil => intro z _ _ _ _ _ y hy; cases hy; rfl
      | cons f rest ih =>
        intro z iz c g n la y hy
        obtain ⟨a,b⟩ := List.isChain_cons_cons.mp c
        have la' : ∀ y, (f :: rest).getLast? = some y → I (ρ y.b) := by simpa using la
        by_cases p : part (π f.at_)
        · have q := D.inner p (g.1 f (by simp))
          rw [ih f q.2.1 b (g.sub (List.sublist_cons_self _ _)) (fun m => n (by simp at m ⊢; tauto))
            la' y (by simpa using hy),← q.2.2,← a,D.same]
        · obtain ⟨r,rest',eq,hx,⟨z,hz,iz'⟩,cr⟩ := first_run (I:=fun a => I (ρ a)) rest f b la'
          rw [eq] at g n
          have gr : Good S' r := g.sub (List.sublist_append_left _ _)
          have := (D.crosses V gr cr (outer gr p hx cr) hx ((inI a).mp iz) hz iz').1
          exact (n (by rw [List.map_append]; exact List.mem_append_left _ this)).elim
    obtain ⟨r,rfl⟩ : ∃ q, r = q ++ [z] := by
      obtain ⟨q,e⟩ := List.getLast?_eq_some_iff.mp hz
      exact ⟨q,e⟩
    have n₁ : c₁ ∉ rest.map Item.at_ := by
      have := gd.2
      rw [List.map_append] at this
      exact fun m => List.disjoint_of_nodup_append this in₁ m
    have la {y} (hy : (z :: rest).getLast? = some y) :
        (r ++ [z] ++ rest).getLast? = some y := by
      rw [List.append_assoc,List.singleton_append,List.getLast?_append,hy]; rfl
    obtain ⟨y,hy⟩ : ∃ y, (z :: rest).getLast? = some y :=
      ⟨_,List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    have cz : List.IsChain (Next w') (z :: rest) := by
      rw [List.append_assoc] at c
      exact (List.isChain_append.mp c).2.1
    have k := sides rest z iz cz (gd.sub (List.sublist_append_right _ _)) n₁
      (fun y hy => last y (la hy)) y hy
    apply ne
    rw [← k,← fin y (la hy),D.same]
  push Not at o
  -- membership in the part is constant along the cycle
  have fwd : ∀ e ∈ l, ∀ f ∈ l, Next w' e f → I (ρ e.a) → I (ρ f.a) := by
    intro e m f _ n i
    have p : part (π e.at_) := by
      by_contra q
      exact o e m q i
    exact (inI n).mp (D.inner p (h.good.1 e m)).2.1
  by_cases i : ∃ e ∈ l, I (ρ e.a)
  · obtain ⟨e,m,i⟩ := i
    have p (f) (n : f ∈ l) : part (π f.at_) := by
      by_contra q
      exact o f n q (h.around fwd m n i)
    refine A _ (D.project h fun f n g k q => ?_)
    refine D.one (p f n) q (h.good.1 f n) (h.good.1 g k) ?_
    have s := h.around (p:=fun g => side g.a = side f.a) (fun x hx y hy t r => ?_) n k rfl
    · exact s.symm
    · rw [← r,(D.inner (p x hx) (h.good.1 x hx)).2.2,← t,D.same]
  · push Not at i
    -- no item touches the part
    have ib (e) (m : e ∈ l) : ¬ I (ρ e.b) := by
      intro k
      obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp m
      have r : (x ++ e :: y).IsRotated (e :: y ++ x) := List.isRotated_append
      have c := h.closed
      rw [Cycle.coe_eq_coe.mpr r,List.cons_append,Cycle.chain_coe_cons] at c
      rcases q : y ++ x with _|⟨f,z⟩
      · rw [q] at c
        exact i e m ((inI (List.isChain_cons_cons.mp c).1).mp k)
      · rw [q] at c
        exact i f (by rw [r.mem_iff,List.cons_append,q]; simp)
          ((inI (List.isChain_cons_cons.mp c).1).mp k)
    refine A _ (D.project h fun f n g k q => ?_)
    have np : ¬ part (π f.at_) := fun p => i f n (D.inner p (h.good.1 f n)).1
    have n₁ (e) (m : e ∈ l) (k : e.at_ = c₁) : False :=
      (D.cut₁ (k ▸ h.good.1 e m)).elim (fun h => i e m h.1) fun h => ib e m h.1
    rcases D.two np q (h.good.1 f n) (h.good.1 g k) with a|⟨a,-⟩|⟨-,a⟩
    · exact a
    · exact (n₁ f n a).elim
    · exact (n₁ g k a).elim

end Doubling

end PWS.LKStar.McKinley
