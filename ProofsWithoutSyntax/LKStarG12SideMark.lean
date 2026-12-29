import ProofsWithoutSyntax.LKStarG12TintInvariant

/-! # c3: two orders of a joining rule and a mark, with Mix

The tokens of `LKStarG11SideMark`. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Tint.SideMark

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

/-- A token with its first (`true`) or second end. -/
abbrev Colour := Fin 4 × Bool
abbrev State := St (Fin 4) Colour

/-- The other token of the pair. -/
def mate : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

lemma mate_mate (i : Fin 4) : mate (mate i) = i := by revert i; decide
lemma third (m : Fin 4) : ∃ j, j ≠ m ∧ j ≠ mate m := by revert m; decide
lemma mate_ne (i : Fin 4) : mate i ≠ i := by revert i; decide

def closed (a : Set Colour) : Prop := ∀ i, (i,true) ∈ a → (mate i,true) ∈ a
def noP (a : Set Colour) : Prop := ∀ i, (i,false) ∉ a
def merge (a b : Set Colour) : Prop := ∃ i, a = {(i,false)} ∧ b = {(mate i,false)}

def perm (u : State) (z : Addr) : Prop := ∀ i b, (i,b) ∈ u.at' z →
  b = true ∧ (mate i,true) ∈ u.at' z ∧ u.S (i,false) = u.S (mate i,false)

def half (u : State) (z : Addr) : Prop := u.at' z = ∅ ∨
  (∀ i b, (i,b) ∈ u.at' z ↔ b = true) ∧ ∀ i j, u.S (i,false) = u.S (j,false)

def act (a b o : Set Colour) : Prop :=
  (∃ i, a = {(i,true)} ∧ b = {(mate i,true)} ∧ o = {(i,true),(mate i,true)}) ∨
    (a = {(0,false),(1,false)} ∧ b = {(2,false),(3,false)} ∧ o = {c | c.2 = false})

def on (k : Bool) : URule → Set Colour → Set Colour → Prop
  | .ctr,a,b => a = ∅ ∨ b = ∅ ∨ k = false ∧ merge a b
  | _,a,b => closed a ∧ closed b ∧ (noP a ∨ noP b ∨ k = true ∧ merge a b)

def model (k : Bool) : Col (Fin 4) Colour where
  neg i := {(i,true)}
  pos i := {(i,false)}
  on := on k
  act := act
  half := half
  perm _ := perm

variable {k : Bool} {p q t : MPT} {x y z : Addr} {u v w w' s' : State} {o a b : Set Colour}
  {c d : Colour} {i : ℕ} {r : URule}

lemma merge_symm (h : merge a b) : merge b a := by
  obtain ⟨i,h,h'⟩ := h
  exact ⟨mate i,h',by rw [mate_mate]; exact h⟩

/-- Used tokens have a second end, unused tokens have no contact. -/
def Inv (u : State) : Prop :=
  (∀ i b, i ∉ u.U → u.S (i,b) = ∅) ∧ ∀ i, i ∈ u.U → (u.S (i,false)).Nonempty

lemma Inv.token (I : Inv w) {i : Fin 4} {b : Bool} (h : (i,b) ∈ w.at' z) : i ∈ w.U := by
  by_contra k
  have : z ∈ w.S (i,b) := h
  rw [I.1 i b k] at this; exact this

lemma on_cases (h : on k r a b) : (noP a ∨ noP b) ∨ merge a b ∧ (r = .ctr ∧ k = false ∨
    r ≠ .ctr ∧ k = true) := by
  have e {a : Set Colour} (h : a = ∅) : noP a := fun i m => by rw [h] at m; exact m
  cases r
  case ctr =>
    rcases h with h | h | h
    · exact .inl (.inl (e h))
    · exact .inl (.inr (e h))
    · exact .inr ⟨h.2,.inl ⟨rfl,h.1⟩⟩
  all_goals
    rcases h with ⟨-,-,h | h | h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr ⟨h.2,.inr ⟨by simp,h.1⟩⟩

/-- A rule keeps equality of the sets that avoid one of its inputs. -/
lemma un_inj (ny : y ∉ u.S c) (nd : y ∉ u.S d)
    (h : (i₁ r::y ∉ u.S c ∧ i₁ r::y ∉ u.S d) ∨ (i₀ r::y ∉ u.S c ∧ i₀ r::y ∉ u.S d)) :
    (u.un r y).S c = (u.un r y).S d ↔ u.S c = u.S d := by
  constructor
  · intro e
    have key (z) : z ∈ (u.un r y).S c ↔ z ∈ (u.un r y).S d := by rw [e]
    ext z
    by_cases f : z = y
    · subst f; simp [ny,nd]
    have h₁ := key y
    simp only [St.un,mem_unS_self] at h₁
    have h₂ := key z
    simp only [St.un] at h₂
    rw [mem_unS f,mem_unS f] at h₂
    by_cases f₀ : z = i₀ r::y
    · subst f₀; tauto
    by_cases f₁ : z = i₁ r::y
    · subst f₁; tauto
    tauto
  · intro e; simp only [St.un,e]

lemma un_keep (ny : y ∉ u.S c) (h₀ : i₀ r::y ∉ u.S c) (h₁ : i₁ r::y ∉ u.S c) :
    (u.un r y).S c = u.S c := by
  ext z
  by_cases f : z = y
  · subst f; simp [St.un,mem_unS_self,ny,h₀,h₁]
  · simp only [St.un]; rw [mem_unS f]
    exact ⟨fun m => m.1,fun m => ⟨m,fun e => h₀ (e ▸ m),fun e => h₁ (e ▸ m)⟩⟩

/-! ## Conjunctions -/

/-- A second end at the input passes to the conjunction, and no other second end does. -/
def Pass (w : State) (y : Addr) (o : Set Colour) : Prop :=
  ∀ j, j ∈ w.U → ((j,false) ∈ o ↔ (j,false) ∈ w.at' y)

lemma no_second (h : half w y) (j : Fin 4) : (j,false) ∉ w.at' y := by
  intro m
  rcases h with h | h
  · rw [h] at m; exact m
  · exact absurd ((h.1 j false).mp m) (by decide)

lemma passes (j : (model k).Join x u v o) (I : Inv u) (J : Inv v) (d : Disjoint u.U v.U) :
    Pass u (0::x) o ∧ Pass v (1::x) o := by
  rcases j with (⟨i,a,b,rfl⟩ | ⟨a,b,rfl⟩) | ⟨rfl,h⟩
  · constructor <;> intro j _ <;> simp [a,b]
  · have u0 : (0 : Fin 4) ∈ u.U := I.token (b := false) (z := 0::x) (by rw [a]; simp)
    have u1 : (1 : Fin 4) ∈ u.U := I.token (b := false) (z := 0::x) (by rw [a]; simp)
    have v2 : (2 : Fin 4) ∈ v.U := J.token (b := false) (z := 1::x) (by rw [b]; simp)
    have v3 : (3 : Fin 4) ∈ v.U := J.token (b := false) (z := 1::x) (by rw [b]; simp)
    have no {i} (h : i ∈ u.U) (h' : i ∈ v.U) : False := Set.disjoint_left.mp d h h'
    constructor <;> intro j hj
    · rw [a]
      match j with
      | 0 => simp
      | 1 => simp
      | 2 => exact (no hj v2).elim
      | 3 => exact (no hj v3).elim
    · rw [b]
      match j with
      | 0 => exact (no u0 hj).elim
      | 1 => exact (no u1 hj).elim
      | 2 => simp
      | 3 => simp
  · have hu : half u (0::x) := by rcases h with h | h; exacts [.inl h.1,h.2]
    have hv : half v (1::x) := by rcases h with h | h; exacts [h.2,.inl h.1]
    exact ⟨fun j _ => iff_of_false id (no_second hu j),fun j _ => iff_of_false id (no_second hv j)⟩

lemma second_iff (V : View (model k) x i t w w' o s') (I' : Inv w') (P : Pass w (i::x) o)
    {j j' : Fin 4} (h : j ∈ w.U) (h' : j' ∈ w.U) :
    s'.S (j,false) = s'.S (j',false) ↔ w.S (j,false) = w.S (j',false) := by
  have m {j} (h : j ∈ w.U) := V.mem (j,false) (I'.1 j false (Set.disjoint_left.mp V.apart h))
  have nx (c) : x ∉ w.S c := mem_none V.self
  have ix : i::x ≠ x := cons_ne_self _ _
  constructor
  · intro e
    have key (z) : z ∈ s'.S (j,false) ↔ z ∈ s'.S (j',false) := by rw [e]
    ext z
    have hz := key z
    rw [m h z,m h' z] at hz
    by_cases f : z = x
    · subst f; simp [nx]
    by_cases g : z = i::x
    · have hx := key x
      rw [m h x,m h' x,P j h,P j' h'] at hx
      subst g
      simp only [nx,false_and,or_false,true_and] at hx
      exact hx
    · simpa [f,g] using hz
  · intro e
    ext z
    rw [m h z,m h' z,P j h,P j' h',e]
    have : (j,false) ∈ w.at' (i::x) ↔ (j',false) ∈ w.at' (i::x) := by
      change i::x ∈ w.S (j,false) ↔ i::x ∈ w.S (j',false)
      rw [e]
    rw [this]

theorem inv (h : MGood p) (e : (model k).eval p u) : Inv u := by
  let b₀ := k
  induction p generalizing u with
  | ax a b n =>
    rcases e with rfl | ⟨i,rfl⟩
    · exact ⟨fun _ _ _ => rfl,fun i m => m.elim⟩
    · refine ⟨fun j c m => ?_,fun j m => ?_⟩
      · have : j ≠ i := m
        ext w; simp [one,model,this]
      · obtain rfl : j = i := m
        exact ⟨b,.inr ⟨rfl,rfl⟩⟩
  | star => exact e.elim
  | mix p q i j =>
    obtain ⟨u,v,e,f,d,rfl⟩ := e
    obtain ⟨a,b⟩ := i h.mix.1 e
    obtain ⟨a',b'⟩ := j h.mix.2 f
    refine ⟨fun c b l => ?_,fun c m => ?_⟩
    · simp only [St.add,a c b fun m => l (.inl m),a' c b fun m => l (.inr m),Set.union_empty]
    · rcases m with m | m
      · exact (b c m).mono Set.subset_union_left
      · exact (b' c m).mono Set.subset_union_right
  | mark x p i => exact i h.mark e.1
  | wk x A p i => exact i h.wk e
  | un r x p i =>
    obtain ⟨u,e,d,rfl⟩ := e
    obtain ⟨a,b⟩ := i h.un e
    refine ⟨fun c b' k => ?_,fun c k => ?_⟩
    · ext w; simp [St.un,unS,a c b' k]
    · obtain ⟨w,m⟩ := b c k
      by_cases l : w = i₀ r::x ∨ w = i₁ r::x
      · refine ⟨x,mem_unS_self.mpr ?_⟩
        rcases l with rfl | rfl
        exacts [.inl m,.inr m]
      · push Not at l
        have n : w ≠ x := by rintro rfl; exact mem_none (absent h.un.1 h.1.2.2 e) m
        exact ⟨w,(mem_unS n).mpr ⟨m,l.1,l.2⟩⟩
  | and x p q i j =>
    obtain ⟨u,v,o,e,f,d,k,rfl⟩ := e
    have I := i h.and.1 e
    have J := j h.and.2 f
    obtain ⟨P,P'⟩ := passes k I J d
    have V := viewL (o := o) h e f d
    have V' := viewR (o := o) h e f d
    have two (i b) (m : (i,b) ∈ o) : i ∈ u.U ∨ i ∈ v.U := by
      rcases k with (⟨j,a,b',rfl⟩ | ⟨a,b',rfl⟩) | ⟨rfl,-⟩
      · have h₁ : j ∈ u.U := I.token (b := true) (z := 0::x) (by rw [a]; simp)
        have h₂ : mate j ∈ v.U := J.token (b := true) (z := 1::x) (by rw [b']; simp)
        rcases m with m | m
        · left; have e' : i = j := (Prod.ext_iff.mp m).1
          rw [e']; exact h₁
        · right; have e' : i = mate j := (Prod.ext_iff.mp m).1
          rw [e']; exact h₂
      · match i with
        | 0 => exact .inl (I.token (b := false) (z := 0::x) (by rw [a]; simp))
        | 1 => exact .inl (I.token (b := false) (z := 0::x) (by rw [a]; simp))
        | 2 => exact .inr (J.token (b := false) (z := 1::x) (by rw [b']; simp))
        | 3 => exact .inr (J.token (b := false) (z := 1::x) (by rw [b']; simp))
      · exact m.elim
    refine ⟨fun c b l => ?_,fun c m => ?_⟩
    · have hu : c ∉ u.U := fun m => l (.inl m)
      have hv : c ∉ v.U := fun m => l (.inr m)
      ext y
      rw [V.mem (c,b) (J.1 c b hv),I.1 c b hu]
      constructor
      · rintro (⟨-,m⟩ | ⟨m,-⟩)
        · exact (two c b m).elim hu hv
        · exact m
      · exact fun m => m.elim
    · have side {t w w' i} (V : View (model b₀) x i t w w' o (u.and x v o)) (I : Inv w) (I' : Inv w')
          (P : Pass w (i::x) o) (m : c ∈ w.U) : ((u.and x v o).S (c,false)).Nonempty := by
        obtain ⟨y,hy⟩ := I.2 c m
        have e := V.mem (c,false) (I'.1 c false (Set.disjoint_left.mp V.apart m))
        by_cases g : y = i::x
        · exact ⟨x,(e x).mpr (.inl ⟨rfl,(P c m).mpr (g ▸ hy)⟩)⟩
        · exact ⟨y,(e y).mpr (.inr ⟨hy,g⟩)⟩
      rcases m with m | m
      · exact side V I J P m
      · exact side V' J I P' m

lemma perm_view (V : View (model k) x i t w w' o s') (I : Inv w) (I' : Inv w')
    (P : Pass w (i::x) o) (d : Indep x z) (m : t.concl z ≠ none) : perm s' z ↔ perm w z := by
  simp only [perm,V.at' z d m]
  refine forall₂_congr fun j b => forall_congr' fun hj => and_congr_right fun _ =>
    and_congr_right fun hm => ?_
  exact second_iff V I' P (I.token hj) (I.token hm)

lemma half_view (V : View (model k) x i t w w' o s') (I : Inv w) (I' : Inv w')
    (P : Pass w (i::x) o) (d : Indep x z) (m : t.concl z ≠ none) : half s' z ↔ half w z := by
  simp only [half,V.at' z d m]
  refine or_congr_right (and_congr_right fun h => forall₂_congr fun j j' => ?_)
  exact second_iff V I' P (I.token ((h j true).mpr rfl)) (I.token ((h j' true).mpr rfl))

theorem laws : (model k).Laws (fun _ => True) (· = if k then .m2side_or2 else .m2side_ctr) := by
  have emp {u : State} {z} (h : u.at' z = ∅) : perm u z := fun i b m => by
    rw [h] at m; exact m.elim
  have emC : closed ∅ := fun _ m => m.elim
  have emP : noP ∅ := fun _ m => m.elim
  have ends {r : URule} {u : State} {p : MPT} {y} (h : MGood (.un r y p)) (e : (model k).eval p u) (c) :
      y ∉ u.S c := mem_none (absent h.un.1 h.1.2.2 e)
  have mv {u : State} {τ : Addr ≃ Addr} {c d : Colour} :
      (u.move τ).S c = (u.move τ).S d ↔ u.S c = u.S d := by
    constructor
    · intro h; ext z
      have := Set.ext_iff.mp h (τ z)
      simpa [St.move] using this
    · intro h; simp [St.move,h]
  constructor
  case half_none => exact fun h => .inl h
  case perm_none => exact emp
  case half_perm =>
    rintro p u z - - - - (h | h)
    · exact emp h
    · exact fun i b m => ⟨(h.1 i b).mp m,(h.1 _ _).mpr rfl,h.2 _ _⟩
  case leaf =>
    intro x y n i h
    have xy : x ≠ y := h.1
    constructor <;> intro e
    · have := (e i true (.inl ⟨rfl,rfl⟩)).2.1
      rcases this with ⟨-,m⟩ | ⟨-,m⟩
      · exact mate_ne i (Prod.ext_iff.mp m).1
      · exact absurd (Prod.ext_iff.mp m).2 (by simp)
    · exact absurd (e i false (.inr ⟨rfl,rfl⟩)).1 (by decide)
  case half_move => intro τ u z; simp only [model,half,St.at_move,mv]
  case perm_move => intro τ p u z _ _ _ _ _; simp only [model,perm,St.at_move,mv]
  case on_none => intro r; cases r <;> simp [model,on,emC,emP]
  case on_left => exact fun _ => .inl rfl
  case on_right => exact fun _ => .inr (.inl rfl)
  case on_comm =>
    rintro a b (h | h | h)
    exacts [.inr (.inl h),.inl h,.inr (.inr ⟨h.1,merge_symm h.2⟩)]
  case on_assoc =>
    rintro a b c h h'
    rcases h with rfl | rfl | ⟨e,i,rfl,rfl⟩
    · rw [Set.empty_union] at h'; exact ⟨h',.inl rfl⟩
    · rw [Set.union_empty] at h'; rw [Set.empty_union]; exact ⟨.inl rfl,h'⟩
    · have hc : c = ∅ := by
        rcases h' with h' | h' | ⟨-,j,h',-⟩
        · exact ((Set.singleton_nonempty _).inl.ne_empty h').elim
        · exact h'
        · have h₁ : (i,false) ∈ ({(j,false)} : Set Colour) := by rw [← h']; simp
          have h₂ : (mate i,false) ∈ ({(j,false)} : Set Colour) := by rw [← h']; simp
          exact (mate_ne i ((Prod.ext_iff.mp h₂).1.trans (Prod.ext_iff.mp h₁).1.symm)).elim
      subst hc
      rw [Set.union_empty]
      exact ⟨.inr (.inl rfl),.inr (.inr ⟨e,i,rfl,rfl⟩)⟩
  case on_or₁ => exact Iff.rfl
  case on_or₀ => exact Iff.rfl
  case half_un =>
    intro r y p u z h _ e hon i
    have ny := ends h e
    simp only [model,half,St.at_un i.ne.symm (i.cons_ne _).symm (i.cons_ne _).symm]
    refine or_congr_right (and_congr_right fun hz => ?_)
    rcases on_cases hon with (n | n) | ⟨⟨m,ha,hb⟩,-⟩
    · exact forall₂_congr fun j j' => un_inj (ny _) (ny _) (.inr ⟨n j,n j'⟩)
    · exact forall₂_congr fun j j' => un_inj (ny _) (ny _) (.inl ⟨n j,n j'⟩)
    · -- a merge keeps the two pairs apart
      obtain ⟨j,h₁,h₂⟩ : ∃ j, j ≠ m ∧ j ≠ mate m := third m
      have nj : i₀ r::y ∉ u.S (j,false) := fun l => h₁ (by
        have : (j,false) ∈ u.at' (i₀ r::y) := l
        rw [ha] at this; exact (Prod.ext_iff.mp this).1)
      have nj' : i₁ r::y ∉ u.S (j,false) := fun l => h₂ (by
        have : (j,false) ∈ u.at' (i₁ r::y) := l
        rw [hb] at this; exact (Prod.ext_iff.mp this).1)
      have hm : i₀ r::y ∈ u.S (m,false) := by
        change (m,false) ∈ u.at' (i₀ r::y); rw [ha]; rfl
      refine iff_of_false (fun l => ?_) (fun l => ?_)
      · have : y ∈ (u.un r y).S (m,false) := mem_unS_self.mpr (.inl hm)
        rw [l m j] at this
        exact (mem_unS_self.mp this).elim nj nj'
      · rw [l m j] at hm; exact nj hm
  case perm_un =>
    intro r y p u z h _ e hon i _ no
    have ny := ends h e
    simp only [model,perm,St.at_un i.ne.symm (i.cons_ne _).symm (i.cons_ne _).symm]
    refine forall₂_congr fun j b => forall_congr' fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    rcases on_cases hon with (n | n) | ⟨m,hr⟩
    · exact un_inj (ny _) (ny _) (.inr ⟨n j,n _⟩)
    · exact un_inj (ny _) (ny _) (.inl ⟨n j,n _⟩)
    · exfalso
      obtain ⟨m,ha,hb⟩ := m
      have full {d : ℕ} {c : Colour} (l : u.at' (d::y) = {c}) : d::y ∈ Inputs r y := by
        by_contra g
        rw [child_absent h g e] at l
        exact Set.singleton_ne_empty c l.symm
      have h₀ := full ha
      have h₁ := full hb
      rcases hr with ⟨rfl,rfl⟩ | ⟨hr,rfl⟩
      · exact no rfl
      · cases r
        · simp [URule.digits,i₁] at h₁
        · simp [URule.digits,i₀] at h₀
        · exact no rfl
        · exact hr rfl
  case perm_root =>
    intro r y p u h _ e hon
    have ny := ends h e
    change perm _ _ ↔ perm _ _ ∧ perm _ _
    have keep (f₀ : noP (u.at' (i₀ r::y))) (f₁ : noP (u.at' (i₁ r::y))) (j : Fin 4) :
        (u.un r y).S (j,false) = u.S (j,false) := un_keep (ny _) (f₀ j) (f₁ j)
    constructor
    · intro l
      simp only [perm,St.at_un_self] at l
      have f₀ : noP (u.at' (i₀ r::y)) := fun j m => absurd (l j false (.inl m)).1 (by decide)
      have f₁ : noP (u.at' (i₁ r::y)) := fun j m => absurd (l j false (.inr m)).1 (by decide)
      simp only [keep f₀ f₁] at l
      have cl : closed (u.at' (i₀ r::y)) ∧ closed (u.at' (i₁ r::y)) := by
        cases r
        case ctr =>
          rcases hon with h' | h' | ⟨-,m,h',-⟩
          · refine ⟨by rw [h']; exact emC,fun j m => ?_⟩
            have := (l j true (.inr m)).2.1
            rw [h',Set.empty_union] at this; exact this
          · refine ⟨fun j m => ?_,by rw [h']; exact emC⟩
            have := (l j true (.inl m)).2.1
            rw [h',Set.union_empty] at this; exact this
          · exact (f₀ m (by rw [h']; rfl)).elim
        all_goals exact ⟨hon.1,hon.2.1⟩
      constructor
      · intro j b m
        obtain ⟨rfl,-,f⟩ := l j b (.inl m)
        exact ⟨rfl,cl.1 j m,f⟩
      · intro j b m
        obtain ⟨rfl,-,f⟩ := l j b (.inr m)
        exact ⟨rfl,cl.2 j m,f⟩
    · rintro ⟨l,l'⟩
      have f₀ : noP (u.at' (i₀ r::y)) := fun j m => absurd (l j false m).1 (by decide)
      have f₁ : noP (u.at' (i₁ r::y)) := fun j m => absurd (l' j false m).1 (by decide)
      simp only [perm,St.at_un_self,keep f₀ f₁]
      rintro j b (m | m)
      · obtain ⟨h₁,h₂,h₃⟩ := l j b m; exact ⟨h₁,.inl h₂,h₃⟩
      · obtain ⟨h₁,h₂,h₃⟩ := l' j b m; exact ⟨h₁,.inr h₂,h₃⟩
  case perm_wk => exact fun _ _ _ _ _ => Iff.rfl
  case half_andL =>
    intro y p q u v o z h _ e f d j i m
    exact half_view (viewL h e f d) (inv h.and.1 e) (inv h.and.2 f)
      (passes j (inv h.and.1 e) (inv h.and.2 f) d).1 i m
  case half_andR =>
    intro y p q u v o z h _ e f d j i m
    exact half_view (viewR h e f d) (inv h.and.2 f) (inv h.and.1 e)
      (passes j (inv h.and.1 e) (inv h.and.2 f) d).2 i m
  case perm_andL =>
    intro y p q u v o z h _ e f d j i m _
    exact perm_view (viewL h e f d) (inv h.and.1 e) (inv h.and.2 f)
      (passes j (inv h.and.1 e) (inv h.and.2 f) d).1 i m
  case perm_andR =>
    intro y p q u v o z h _ e f d j i m _
    exact perm_view (viewR h e f d) (inv h.and.2 f) (inv h.and.1 e)
      (passes j (inv h.and.1 e) (inv h.and.2 f) d).2 i m
  case half_mix =>
    intro p q u v z h _ e f d m
    have J := inv h.mix.2 f
    have nz : v.at' z = ∅ := absent h.mix.2.1 ((h.1.2.2 z).resolve_left m) f
    have I := inv h.mix.1 e
    have same {j b} (l : j ∈ u.U) : (u.add v).S (j,b) = u.S (j,b) := by
      simp only [St.add,J.1 j b (Set.disjoint_left.mp d l),Set.union_empty]
    simp only [model,half,at_add,nz,Set.union_empty]
    refine or_congr_right (and_congr_right fun k => forall₂_congr fun i j => ?_)
    rw [same (I.token ((k i true).mpr rfl)),same (I.token ((k j true).mpr rfl))]
  case perm_mix =>
    intro p q u v z h _ e f d m _
    have J := inv h.mix.2 f
    have nz : v.at' z = ∅ := absent h.mix.2.1 ((h.1.2.2 z).resolve_left m) f
    have I := inv h.mix.1 e
    have same {j b} (l : j ∈ u.U) : (u.add v).S (j,b) = u.S (j,b) := by
      simp only [St.add,J.1 j b (Set.disjoint_left.mp d l),Set.union_empty]
    simp only [model,perm,at_add,nz,Set.union_empty]
    refine forall₂_congr fun i b => forall_congr' fun k => and_congr_right fun _ =>
      and_congr_right fun k' => ?_
    rw [same (I.token k),same (I.token k')]
  case act_perm =>
    intro y p q u v o h _ e f d j
    have I := inv h.and.1 e
    have J := inv h.and.2 f
    have P := passes (k := k) (.inl j) I J d
    have V := viewL (o := o) h e f d
    have V' := viewR (o := o) h e f d
    have second {w : State} {z} {j : Fin 4} (h : (j,false) ∈ w.at' z) : ¬ perm w z :=
      fun l => absurd (l j false h).1 (by decide)
    rcases j with ⟨j,a,b,rfl⟩ | ⟨a,b,rfl⟩
    · refine ⟨fun l => ?_,fun l => ?_,fun l => ?_⟩
      · have := (l j true (by rw [a]; rfl)).2.1
        rw [a] at this; exact mate_ne j (Prod.ext_iff.mp this).1
      · have := (l (mate j) true (by rw [b]; rfl)).2.1
        rw [b,mate_mate] at this; exact mate_ne j (Prod.ext_iff.mp this).1.symm
      · have eq := (l j true (by rw [St.at_and_self]; simp)).2.2
        have ju : j ∈ u.U := I.token (b := true) (z := 0::y) (by rw [a]; rfl)
        have jv : mate j ∈ v.U := J.token (b := true) (z := 1::y) (by rw [b]; rfl)
        obtain ⟨z,hz⟩ := I.2 j ju
        have g : z ≠ 0::y := by
          rintro rfl
          have : (j,false) ∈ u.at' (0::y) := hz
          rw [a] at this; exact absurd (Prod.ext_iff.mp this).2 (by simp)
        have m := (V.mem (j,false) (J.1 j false (Set.disjoint_left.mp d ju)) z).mpr (.inr ⟨hz,g⟩)
        rw [eq,V'.mem (mate j,false) (I.1 _ false (Set.disjoint_right.mp d jv)) z] at m
        have ru := roots h.and.1.1 e (z := z) (fun l => mem_none l hz)
        rcases m with ⟨-,m⟩ | ⟨m,-⟩
        · rcases m with m | m <;> exact absurd (Prod.ext_iff.mp m).2 (by simp)
        · have rv := roots h.and.2.1 f (z := z) (fun l => mem_none l m)
          exact (h.1.2.2.2.2.2.2 z).elim ru rv
    · exact ⟨second (j := 0) (by rw [a]; simp),second (j := 2) (by rw [b]; simp),
        second (j := 0) (by rw [St.at_and_self]; rfl)⟩

lemma no_act (k : Bool) (o) : ¬ (model k).act ∅ ∅ o := by
  rintro (⟨i,h,-⟩ | ⟨h,-⟩)
  · exact Set.singleton_ne_empty _ h.symm
  · exact (Set.insert_nonempty _ _).ne_empty h.symm

end PWS.LKStar.G12.Tint.SideMark
