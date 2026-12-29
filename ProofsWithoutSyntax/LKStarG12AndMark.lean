import ProofsWithoutSyntax.LKStarG12TintInvariant

/-! # c3: marks beside the consumed end of a token, with Mix

The tokens of `LKStarG11AndMark`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Tint.AndMark

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot Sole)
open PWS.LKStar.Syn hiding Frame Schema.Step
open PWS.LKStar.Syn.Need (Nm R sch Closed In In.wk In.un In.andL In.andR i₀ i₁ base St Keep Keep.sub un_roots ctr_roots comm_spec assoc_spec
  aaL_facts aaR_facts drop_equiv indep_cons base_suffix base_two base_three keep_of suffix_moved
  andS_aa00 andS_aa01 andS_aa10 andS_aa11)
open PWS.LKStar.Syn.Need.Act (unS andS mem_unS mem_andS mem_unS_self mem_andS_self unS_comm
  mem_unS_child mem_andS_child andS_unL andS_unR input_cases)
open PWS.LKStar.Syn.Need.Col (st_ext NoOr closed_noOr move_eq)
open PWS.LKStar.G12.Erase (Real)

open PWS.LKStar.G12.Tint PWS.LKStar.G12.Tint.Col

abbrev State := St (Fin 3) (Fin 3)

/-- The tokens whose other end is consumed. -/
def single (u : State) (z : Addr) : Prop := ∀ c ∈ u.at' z, c ≠ 2 ∧ u.S c = {z}

def half (u : State) (z : Addr) : Prop :=
  u.at' z = ∅ ∨ (0 ∈ u.at' z ∧ 1 ∈ u.at' z) ∧ single u z

def join (a b : Set (Fin 3)) (o : Set (Fin 3)) : Prop := (a = {0} ∨ a = {1}) ∧ b = {2} ∧ o = {2}

/-- `true` for the left premise. -/
def model (s : Bool) : Col (Fin 3) (Fin 3) where
  neg i := {i}
  pos i := {i}
  on _ a b := Disjoint a b
  act a b o := if s then join a b o else join b a o
  half := half
  perm _ := single

variable {s : Bool} {p q t : MPT} {x y z : Addr} {u v w w' s' : State} {o : Set (Fin 3)}
  {c : Fin 3} {i : ℕ} {r : URule}

/-- An unused token has no contact, and a token loses an end only to token `2`. -/
def Inv (u : State) : Prop :=
  (∀ c, c ∉ u.U → u.S c = ∅) ∧ ∀ c z, c ≠ 2 → u.S c = {z} → 2 ∈ u.U

/-- How the conjunction treats one premise. -/
inductive Kind (w w' : State) (y : Addr) (o : Set (Fin 3)) : Prop
  | lose (a : w.at' y = {0} ∨ w.at' y = {1}) (b : 2 ∈ w'.U) (e : o = {2})
  | give (a : w.at' y = {2}) (e : o = {2})
  | half (a : half w y) (e : o = ∅)

lemma used (I : Inv w) (h : w.at' y = {2}) : 2 ∈ w.U := by
  by_contra k
  have : (2 : Fin 3) ∈ w.at' y := by rw [h]; rfl
  have m : y ∈ w.S 2 := this
  rw [I.1 2 k] at m; exact m

lemma kinds' (j : (model s).Join x u v o) (I : Inv u) (J : Inv v) :
    Kind u v (0::x) o ∧ Kind v u (1::x) o := by
  rcases j with j | ⟨rfl,⟨a,b⟩ | ⟨a,b⟩⟩
  · cases s
    · obtain ⟨a,b,rfl⟩ : join _ _ _ := j
      exact ⟨.give b rfl,.lose a (used I b) rfl⟩
    · obtain ⟨a,b,rfl⟩ : join _ _ _ := j
      exact ⟨.lose a (used J b) rfl,.give b rfl⟩
  · exact ⟨.half (.inl a) rfl,.half b rfl⟩
  · exact ⟨.half b rfl,.half (.inl a) rfl⟩

/-- A token of one premise keeps a single contact, or token `2` is used. -/
lemma single_view (V : View (model s) x i t w w' o s') (I : Inv w) (I' : Inv w')
    (K : Kind w w' (i::x) o) (hc : c ≠ 2) (cw : c ∈ w.U) (n : z ≠ x) (e : s'.S c = {z}) :
    2 ∈ s'.U := by
  have hw' : w'.S c = ∅ := I'.1 c (Set.disjoint_left.mp V.apart cw)
  have m := V.mem c hw'
  have hz : z ∈ s'.S c := by rw [e]; rfl
  obtain ⟨mz,nz⟩ := ((m z).mp hz).resolve_left fun k => n k.1
  by_cases k : i::x ∈ w.S c
  · have k' : c ∈ w.at' (i::x) := k
    rcases K with ⟨a,b,-⟩ | ⟨a,-⟩ | ⟨a | a,-⟩
    · exact (V.U 2).mpr (.inr b)
    · rw [a] at k'; exact (hc k').elim
    · rw [a] at k'; exact k'.elim
    · have := (a.2 c k').2
      rw [this] at mz; exact (nz mz).elim
  · refine (V.U 2).mpr (.inl (I.2 c z hc (Set.eq_singleton_iff_unique_mem.mpr ⟨mz,fun y hy => ?_⟩)))
    have : y ∈ s'.S c := (m y).mpr (.inr ⟨hy,fun f => k (f ▸ hy)⟩)
    rw [e] at this; exact this

/-- Tokens at a root of one premise. -/
lemma single_iff (V : View (model s) x i t w w' o s') (I : Inv w) (I' : Inv w')
    (K : Kind w w' (i::x) o) (hc : c ≠ 2) (hz : z ∈ w.S c) (n : z ≠ x) (nz : z ≠ i::x)
    (nl : i::x ∉ w.S c ∨ ∀ a, w.at' (i::x) ≠ {a} ∨ a = 2) : s'.S c = {z} ↔ w.S c = {z} := by
  have cw : c ∈ w.U := by by_contra k; rw [I.1 c k] at hz; exact hz
  have hw' : w'.S c = ∅ := I'.1 c (Set.disjoint_left.mp V.apart cw)
  have m := V.mem c hw'
  have co : c ∉ o ∨ o = ∅ := by
    rcases K with ⟨-,-,e⟩ | ⟨-,e⟩ | ⟨-,e⟩
    · left; rw [e]; exact hc
    · left; rw [e]; exact hc
    · right; exact e
  have co' : c ∉ o := by rcases co with k | k; exacts [k,by rw [k]; exact id]
  have k : i::x ∉ w.S c := by
    rcases nl with k | k
    · exact k
    intro l
    have l' : c ∈ w.at' (i::x) := l
    rcases K with ⟨a | a,-,-⟩ | ⟨a,-⟩ | ⟨a | a,-⟩
    · exact absurd a ((k 0).resolve_right (by decide))
    · exact absurd a ((k 1).resolve_right (by decide))
    · rw [a] at l'; exact hc l'
    · rw [a] at l'; exact l'
    · have := (a.2 c l').2
      rw [this] at hz; exact nz hz
  have : s'.S c = w.S c := by
    ext y
    rw [m y]
    refine ⟨fun a => (a.resolve_left fun b => co' b.2).1,fun a => .inr ⟨a,fun f => k (f ▸ a)⟩⟩
  rw [this]

theorem inv (h : MGood p) (e : (model s).eval p u) : Inv u := by
  induction p generalizing u with
  | ax a b n =>
    rcases e with rfl | ⟨i,rfl⟩
    · exact ⟨fun _ _ => rfl,fun c z _ k => by simp [St.none',Set.ext_iff] at k⟩
    · have ab : a ≠ b := h.1
      refine ⟨fun c k => ?_,fun c z _ k => ?_⟩
      · have : c ≠ i := k
        ext w; simp [one,model,this]
      · exfalso
        have hz : z ∈ ((model s).one i a b).S c := by rw [k]; rfl
        have ci : c = i := by
          rcases hz with ⟨-,m⟩ | ⟨-,m⟩ <;> exact m
        have ha : a ∈ ((model s).one i a b).S c := .inl ⟨rfl,ci⟩
        have hb : b ∈ ((model s).one i a b).S c := .inr ⟨rfl,ci⟩
        rw [k] at ha hb
        exact ab (ha.trans hb.symm)
  | star => exact e.elim
  | mix p q i j =>
    obtain ⟨u,v,e,f,d,rfl⟩ := e
    obtain ⟨a,b⟩ := i h.mix.1 e
    obtain ⟨a',b'⟩ := j h.mix.2 f
    refine ⟨fun c l => ?_,fun c z n k => ?_⟩
    · simp only [St.add,a c fun m => l (.inl m),a' c fun m => l (.inr m),Set.union_empty]
    · by_cases m : c ∈ u.U
      · simp only [St.add,a' c (Set.disjoint_left.mp d m),Set.union_empty] at k
        exact .inl (b c z n k)
      · simp only [St.add,a c m,Set.empty_union] at k
        exact .inr (b' c z n k)
  | mark x p i => exact i h.mark e.1
  | wk x A p i => exact i h.wk e
  | un r x p i =>
    obtain ⟨u,e,d,rfl⟩ := e
    obtain ⟨a,b⟩ := i h.un e
    refine ⟨fun c k => ?_,fun c z n k => ?_⟩
    · ext w; simp [St.un,unS,a c k]
    · by_cases f : z = x
      · subst f
        have hz : z ∈ (u.un r z).S c := by rw [k]; rfl
        rw [St.un,mem_unS_self] at hz
        have all {w} (m : w ∈ u.S c) : w = i₀ r::z ∨ w = i₁ r::z := by
          by_contra l
          push Not at l
          have ne : w ≠ z := by rintro rfl; exact mem_none (absent h.un.1 h.1.2.2 e) m
          have : w ∈ (u.un r z).S c := (mem_unS ne).mpr ⟨m,l.1,l.2⟩
          rw [k] at this; exact ne this
        have nb : ¬ (i₀ r::z ∈ u.S c ∧ i₁ r::z ∈ u.S c) := fun l =>
          Set.disjoint_left.mp d (show c ∈ u.at' _ from l.1) l.2
        rcases hz with m | m
        · refine b c (i₀ r::z) n (Set.eq_singleton_iff_unique_mem.mpr ⟨m,fun w l => ?_⟩)
          exact (all l).resolve_right (by rintro rfl; exact nb ⟨m,l⟩)
        · refine b c (i₁ r::z) n (Set.eq_singleton_iff_unique_mem.mpr ⟨m,fun w l => ?_⟩)
          exact (all l).resolve_left (by rintro rfl; exact nb ⟨l,m⟩)
      · have hz : z ∈ (u.un r x).S c := by rw [k]; rfl
        have r' := roots h.1 (s := u.un r x) (z := z) (M := model s) ⟨u,e,d,rfl⟩
          (fun l => mem_none l hz)
        have ind : Indep x z := roots_indep h.2 h.un_seq r' (Ne.symm f)
        exact b c z n ((single_un h e ind).mp k)
  | and x p q i j =>
    obtain ⟨u,v,o,e,f,d,k,rfl⟩ := e
    have I := i h.and.1 e
    have J := j h.and.2 f
    obtain ⟨K,K'⟩ := kinds' k I J
    have V := viewL (o := o) h e f d
    have V' := viewR (o := o) h e f d
    have two (c) (m : c ∈ o) : c = 2 ∧ 2 ∈ (u.and x v o).U := by
      rcases k with k | ⟨rfl,-⟩
      · cases s
        · obtain ⟨-,b,rfl⟩ : join _ _ _ := k; exact ⟨m,.inl (used I b)⟩
        · obtain ⟨-,b,rfl⟩ : join _ _ _ := k; exact ⟨m,.inr (used J b)⟩
      · exact m.elim
    refine ⟨fun c l => ?_,fun c z n l => ?_⟩
    · have hu : c ∉ u.U := fun m => l (.inl m)
      have hv : c ∉ v.U := fun m => l (.inr m)
      ext y
      rw [V.mem c (J.1 c hv),I.1 c hu]
      constructor
      · rintro (⟨-,m⟩ | ⟨m,-⟩)
        · exact l ((two c m).1 ▸ (two c m).2)
        · exact m
      · exact fun m => m.elim
    · have hz : z ∈ (u.and x v o).S c := by rw [l]; rfl
      have nx : z ≠ x := by
        rintro rfl
        simp only [St.and,mem_andS_self] at hz
        exact n (two c hz).1
      by_cases cu : c ∈ u.U
      · exact single_view V I J K n cu nx l
      by_cases cv : c ∈ v.U
      · exact single_view V' J I K' n cv nx l
      · rw [V.mem c (J.1 c cv),I.1 c cu] at hz
        rcases hz with a | a
        · exact (nx a.1).elim
        · exact a.1.elim

/-- Whether a root is half open does not depend on an independent conjunction. -/
lemma half_view (V : View (model s) x i t w w' o s') (I : Inv w) (I' : Inv w')
    (K : Kind w w' (i::x) o) (d : Indep x z) (m : t.concl z ≠ none) : half s' z ↔ half w z := by
  rw [half,half,V.at' z d m]
  refine or_congr_right (and_congr_right fun ⟨h0,h1⟩ => ?_)
  have nz : z ≠ i::x := (d.cons_ne i).symm
  have cw {c : Fin 3} (hz : z ∈ w.S c) : c ∈ w.U := by
    by_contra k; rw [I.1 c k] at hz; exact hz
  -- a premise that loses an end still has two ends of a token at the root
  have no (a : Fin 3) (ha : a ≠ 2) (e : w.at' (i::x) = {a}) (b : 2 ∈ w'.U) :
      ¬ single s' z ∧ ¬ single w z := by
    obtain ⟨c,hc,ca,hz⟩ : ∃ c : Fin 3, c ≠ 2 ∧ c ≠ a ∧ z ∈ w.S c := by
      match a with
      | 0 => exact ⟨1,by decide,by decide,h1⟩
      | 1 => exact ⟨0,by decide,by decide,h0⟩
      | 2 => exact (ha rfl).elim
    have k : i::x ∉ w.S c := fun l => ca (e ▸ (show c ∈ w.at' (i::x) from l) : c ∈ ({a} : Set _))
    have no2 : 2 ∉ w.U := fun l => Set.disjoint_left.mp V.apart l b
    have q : ¬ w.S c = {z} := fun l => no2 (I.2 c z hc l)
    refine ⟨fun l => q ?_,fun l => q (l c hz).2⟩
    refine (single_iff V I I' K hc hz d.ne.symm nz (.inl k)).mp (l c ?_).2
    rw [V.at' z d m]; exact hz
  have gen (nl : ∀ a, w.at' (i::x) ≠ {a} ∨ a = 2) : single s' z ↔ single w z := by
    rw [single,single,V.at' z d m]
    refine forall₂_congr fun c hz => and_congr_right fun hc => ?_
    exact single_iff V I I' K hc hz d.ne.symm nz (.inr nl)
  by_cases l : ∀ a, w.at' (i::x) ≠ {a} ∨ a = 2
  · exact gen l
  push Not at l
  obtain ⟨a,e,ha⟩ := l
  rcases K with ⟨-,b,-⟩ | ⟨a',-⟩ | ⟨a' | a',-⟩
  · exact iff_of_false (no a ha e b).1 (no a ha e b).2
  · rw [e] at a'; exact (ha (Set.singleton_injective a')).elim
  · rw [e] at a'; exact (Set.singleton_ne_empty a a').elim
  · rw [e] at a'
    have h0' : (0 : Fin 3) = a := a'.1.1
    have h1' : (1 : Fin 3) = a := a'.1.2
    exact absurd (h0'.trans h1'.symm) (by decide)

/-- The premise that keeps the ends of its tokens does not see the conjunction at its roots. -/
lemma perm_view (V : View (model s) x i t w w' o s') (I : Inv w) (I' : Inv w')
    (K : Kind w w' (i::x) o) (nl : ∀ a, w.at' (i::x) ≠ {a} ∨ a = 2) (d : Indep x z)
    (m : t.concl z ≠ none) : single s' z ↔ single w z := by
  rw [single,single,V.at' z d m]
  refine forall₂_congr fun c hz => and_congr_right fun hc => ?_
  exact single_iff V I I' K hc hz d.ne.symm (d.cons_ne i).symm (.inr nl)

lemma half_sets (h : half w y) (a : Fin 3) : w.at' y ≠ {a} := by
  rintro e
  rcases h with h | h
  · rw [e] at h; exact Set.singleton_ne_empty a h
  · rw [e] at h
    have h0 : (0 : Fin 3) = a := h.1.1
    have h1 : (1 : Fin 3) = a := h.1.2
    exact absurd (h0.trans h1.symm) (by decide)

theorem laws : (model s).Laws NoOr (· = if s then .m2andL else .m2andR) := by
  have emp {u : State} {z} (h : u.at' z = ∅) : single u z := fun c m => by rw [h] at m; exact m.elim
  constructor
  case half_none => exact fun h => .inl h
  case perm_none => exact emp
  case half_perm => rintro p u z - - - - (h | h); exacts [emp h,h.2]
  case leaf =>
    intro x y n i h
    have xy : x ≠ y := h.1
    constructor <;> intro k
    · have := (k i (.inl ⟨rfl,rfl⟩)).2
      have hy : y ∈ ((model s).one i x y).S i := .inr ⟨rfl,rfl⟩
      rw [this] at hy; exact xy.symm hy
    · have := (k i (.inr ⟨rfl,rfl⟩)).2
      have hy : x ∈ ((model s).one i x y).S i := .inl ⟨rfl,rfl⟩
      rw [this] at hy; exact xy hy
  case half_move =>
    intro τ u z
    simp only [model,half,single,St.at_move,move_eq]
  case perm_move =>
    intro τ p u z _ _ _ _ _
    simp only [model,single,St.at_move,move_eq]
  case on_none => exact fun _ => disjoint_bot_left
  case on_left => exact fun _ => disjoint_bot_left
  case on_right => exact fun _ => disjoint_bot_right
  case on_comm => exact fun h => Disjoint.symm h
  case on_assoc =>
    intro a b c h k
    have k' := Set.disjoint_union_left.mp k
    exact ⟨k'.2,Set.disjoint_union_right.mpr ⟨h,k'.1⟩⟩
  case on_or₁ => exact Iff.rfl
  case on_or₀ => exact Iff.rfl
  case half_un =>
    intro r y p u z h _ e _ i
    simp only [model,half,single,St.at_un i.ne.symm (i.cons_ne _).symm (i.cons_ne _).symm,
      single_un h e i]
  case perm_un =>
    intro r y p u z h _ e _ i _ _
    simp only [model,single,St.at_un i.ne.symm (i.cons_ne _).symm (i.cons_ne _).symm,
      single_un h e i]
  case perm_root =>
    intro r y p u h _ e d
    change single _ _ ↔ single _ _ ∧ single _ _
    simp only [single,St.at_un_self]
    have ny (c) : y ∉ u.S c := mem_none (absent h.un.1 h.1.2.2 e)
    have ne : i₀ r::y ≠ i₁ r::y := by cases r <;> simp [i₀,i₁]
    have key {c : Fin 3} {a b : Addr} (ab : (a = i₀ r::y ∧ b = i₁ r::y) ∨ (a = i₁ r::y ∧ b = i₀ r::y))
        (ha : a ∈ u.S c) (hb : b ∉ u.S c) : (u.un r y).S c = {y} ↔ u.S c = {a} := by
      constructor
      · intro k
        ext w
        refine ⟨fun m => ?_,by rintro rfl; exact ha⟩
        by_contra l
        have nb : w ≠ b := by rintro rfl; exact hb m
        have nw : w ≠ y := by rintro rfl; exact ny c m
        have l' : w ≠ a := l
        have : w ∈ (u.un r y).S c := by
          rw [St.un,mem_unS nw]
          rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨m,l',nb⟩
          · exact ⟨m,nb,l'⟩
        rw [k] at this; exact nw this
      · intro k
        ext w
        by_cases nw : w = y
        · subst nw
          simp only [St.un,mem_unS_self,Set.mem_singleton_iff,iff_true]
          rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          exacts [.inl ha,.inr ha]
        · simp only [St.un]; rw [mem_unS nw,k]
          simp only [Set.mem_singleton_iff,nw,iff_false]
          rintro ⟨rfl,l,l'⟩
          rcases ab with ⟨e,-⟩ | ⟨e,-⟩
          exacts [l e,l' e]
    have dis {c} : ¬ (i₀ r::y ∈ u.S c ∧ i₁ r::y ∈ u.S c) := fun l =>
      Set.disjoint_left.mp d (show c ∈ u.at' _ from l.1) l.2
    constructor
    · intro k
      refine ⟨fun c m => ?_,fun c m => ?_⟩
      · obtain ⟨n,l⟩ := k c (.inl m)
        exact ⟨n,(key (.inl ⟨rfl,rfl⟩) m fun q => dis ⟨m,q⟩).mp l⟩
      · obtain ⟨n,l⟩ := k c (.inr m)
        exact ⟨n,(key (.inr ⟨rfl,rfl⟩) m fun q => dis ⟨q,m⟩).mp l⟩
    · rintro ⟨k,k'⟩ c (m | m)
      · obtain ⟨n,l⟩ := k c m
        exact ⟨n,(key (.inl ⟨rfl,rfl⟩) m fun q => dis ⟨m,q⟩).mpr l⟩
      · obtain ⟨n,l⟩ := k' c m
        exact ⟨n,(key (.inr ⟨rfl,rfl⟩) m fun q => dis ⟨q,m⟩).mpr l⟩
  case perm_wk => exact fun _ _ _ _ _ => Iff.rfl
  case half_andL =>
    intro y p q u v o z h _ e f d j i m
    exact half_view (viewL h e f d) (inv h.and.1 e) (inv h.and.2 f)
      (kinds' j (inv h.and.1 e) (inv h.and.2 f)).1 i m
  case half_andR =>
    intro y p q u v o z h _ e f d j i m
    exact half_view (viewR h e f d) (inv h.and.2 f) (inv h.and.1 e)
      (kinds' j (inv h.and.1 e) (inv h.and.2 f)).2 i m
  case perm_andL =>
    intro y p q u v o z h _ e f d j i m no
    refine perm_view (viewL h e f d) (inv h.and.1 e) (inv h.and.2 f)
      (kinds' j (inv h.and.1 e) (inv h.and.2 f)).1 ?_ i m
    cases s
    · rcases j with ⟨-,b,-⟩ | ⟨-,⟨b,-⟩ | ⟨-,b⟩⟩
      · intro a
        by_cases l : a = 2
        · exact .inr l
        · left; rw [b]; exact fun k => l (Set.singleton_injective k).symm
      · intro a; left; rw [b]; exact (Set.singleton_ne_empty a).symm
      · exact fun a => .inl (half_sets b a)
    · exact absurd rfl no
  case perm_andR =>
    intro y p q u v o z h _ e f d j i m no
    refine perm_view (viewR h e f d) (inv h.and.2 f) (inv h.and.1 e)
      (kinds' j (inv h.and.1 e) (inv h.and.2 f)).2 ?_ i m
    cases s
    · exact absurd rfl no
    · rcases j with ⟨-,b,-⟩ | ⟨-,⟨-,b⟩ | ⟨b,-⟩⟩
      · intro a
        by_cases l : a = 2
        · exact .inr l
        · left; rw [b]; exact fun k => l (Set.singleton_injective k).symm
      · exact fun a => .inl (half_sets b a)
      · intro a; left; rw [b]; exact (Set.singleton_ne_empty a).symm
  case half_mix =>
    intro p q u v z h _ e f d m
    have J := inv h.mix.2 f
    have I := inv h.mix.1 e
    have nz : v.at' z = ∅ := absent h.mix.2.1 ((h.1.2.2 z).resolve_left m) f
    have k : single (u.add v) z ↔ single u z := by
      simp only [single,at_add,nz,Set.union_empty]
      refine forall₂_congr fun c l => ?_
      have : c ∈ u.U := by
        by_contra k; have l' : z ∈ u.S c := l; rw [I.1 c k] at l'; exact l'
      simp only [St.add,J.1 c (Set.disjoint_left.mp d this),Set.union_empty]
    simp only [model,half,k]
    rw [at_add,nz,Set.union_empty]
  case perm_mix =>
    intro p q u v z h _ e f d m _
    have J := inv h.mix.2 f
    have I := inv h.mix.1 e
    have nz : v.at' z = ∅ := absent h.mix.2.1 ((h.1.2.2 z).resolve_left m) f
    simp only [model,single,at_add,nz,Set.union_empty]
    refine forall₂_congr fun c l => ?_
    have : c ∈ u.U := by
      by_contra k; have l' : z ∈ u.S c := l; rw [I.1 c k] at l'; exact l'
    simp only [St.add,J.1 c (Set.disjoint_left.mp d this),Set.union_empty]
  case act_perm =>
    intro y p q u v o h _ e f d j
    have I := inv h.and.1 e
    have J := inv h.and.2 f
    have loses {w w' : State} {z} (I : Inv w) (I' : Inv w') (a : w.at' z = {0} ∨ w.at' z = {1})
        (b : 2 ∈ w'.U) (d : Disjoint w.U w'.U) : ¬ single w z := by
      intro k
      rcases a with a | a
      · have := k 0 (by rw [a]; rfl)
        exact Set.disjoint_left.mp d (I.2 0 z this.1 this.2) b
      · have := k 1 (by rw [a]; rfl)
        exact Set.disjoint_left.mp d (I.2 1 z this.1 this.2) b
    have gives {w : State} {z} (a : w.at' z = {2}) : ¬ single w z := fun k =>
      (k 2 (by rw [a]; rfl)).1 rfl
    cases s
    · obtain ⟨a,b,rfl⟩ : join _ _ _ := j
      exact ⟨gives b,loses J I a (used I b) d.symm,gives St.at_and_self⟩
    · obtain ⟨a,b,rfl⟩ : join _ _ _ := j
      exact ⟨loses I J a (used J b) d,gives b,gives St.at_and_self⟩

end PWS.LKStar.G12.Tint.AndMark
