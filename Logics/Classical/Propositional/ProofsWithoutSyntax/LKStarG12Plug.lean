import ProofsWithoutSyntax.LKStarG12Step

/-!
# b4 · The literal cut of the program

`plug` keeps one side once and makes a copy of the other side for every hit of its root. This is the
composition of G7e. The sheet and the combinatorial proof are compared through signed names.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Units (Formula Seq)
open PWS.LKStar.Units.Structural.Derivation (Figure)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Atomic (Port Verts proj cp proj_old proj_cp proj_hit proj_left
  graphOf rel adj_def Allowed compose Lives)

variable {l r : Sheet} {i j : ℕ} {a b : ℕ → ℕ} {zs : List Addr} {L R : Port} {Ω : ASeq}
  {m₁ : {u // u ∈ l.vs} → L.T} {m₂ : {u // u ∈ r.vs} → R.T} {s : List Formula}

/-- The vertices of a sheet are the live coordinates of a port. The function a gives the new number of
every root except the root i of the cut. -/
structure Ported (g : Sheet) (i : ℕ) (a : ℕ → ℕ) (zs : List Addr) (P : Port)
    (m : {u // u ∈ g.vs} → P.T) : Prop where
  inj : Function.Injective m
  range : ∀ t, P.Live t → ∃ u, m u = t
  live : ∀ u, P.Live (m u)
  adj : ∀ u v, g.adj u.1 v.1 = true ↔ P.g.Adj (m u) (m v)
  same : ∀ u v, (u.1 = v.1 ∨ g.mate u.1 = some v.1) ↔ (m u).1 = (m v).1
  root : ∀ u, g.root u.1 = i ↔ P.atRoot (m u)
  spot : ∀ u (h : P.Live (m u)), ¬ P.atRoot (m u) →
    (a (g.root u.1),(g.site u.1).2) = (zs.idxOf (P.tip ⟨m u,h⟩).z,(P.tip ⟨m u,h⟩).path)

lemma iso_maps {S : Type} {A B : Figure ℕ} (f : S ≃ A.V) (g : S ≃ B.V)
    (adj : ∀ s t, A.adj (f s) (f t) ↔ B.adj (g s) (g t)) (same : ∀ s t, A.same (f s) (f t) ↔ B.same (g s) (g t))
    (spot : ∀ s, B.spot (g s) = A.spot (f s)) : A.Iso B := by
  refine ⟨f.symm.trans g,fun u v => ?_,fun u v => ?_,fun u => ?_⟩
  · have := adj (f.symm u) (f.symm v); simpa using this
  · have := same (f.symm u) (f.symm v); simpa using this
  · have := spot (f.symm u); simpa using this

/-! ## The vertices -/

/-- A vertex that is kept. -/
def Kept (l : Sheet) (i : ℕ) : Type := {u : {u // u ∈ l.vs} // l.root u.1 ≠ i ∧ ∀ v, l.mate u.1 = some v → l.root v ≠ i}
/-- A hit of the root i. -/
def Hits (l : Sheet) (i : ℕ) : Type := {u : {u // u ∈ l.vs} // l.root u.1 = i ∧ (l.mate u.1).isSome}

lemma mem_plug_old {u : Name} : .old u ∈ (Sheet.plug s l i a r j b).vs ↔
    u ∈ l.vs ∧ l.root u ≠ i ∧ ∀ v, l.mate u = some v → l.root v ≠ i := by
  change _ ∈ List.map _ _ ++ List.flatMap _ _ ↔ _
  rw [List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · rintro (⟨v,m,e⟩|⟨h,_,m⟩)
    · obtain rfl := Name.old.inj e
      obtain ⟨m,o⟩ := List.mem_filter.mp m
      rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at o
      refine ⟨m,by simpa using o.1,fun w e => ?_⟩
      have := o.2
      rw [e] at this; simpa using this
    · obtain ⟨v,_,e⟩ := List.mem_map.mp m
      cases e
  · rintro ⟨m,o,c⟩
    refine .inl ⟨u,List.mem_filter.mpr ⟨m,?_⟩,rfl⟩
    rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true']
    refine ⟨by simpa using o,?_⟩
    cases e : l.mate u with
    | none => rfl
    | some v => simpa using c v e

lemma mem_plug_new {h u : Name} : .new h u ∈ (Sheet.plug s l i a r j b).vs ↔
    (h ∈ l.vs ∧ l.root h = i ∧ (l.mate h).isSome) ∧ u ∈ r.vs := by
  change _ ∈ List.map _ _ ++ List.flatMap _ _ ↔ _
  rw [List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · rintro (⟨v,_,e⟩|⟨k,m,o⟩)
    · cases e
    · obtain ⟨v,n,e⟩ := List.mem_map.mp o
      obtain ⟨rfl,rfl⟩ := Name.new.inj e
      obtain ⟨m,o⟩ := List.mem_filter.mp m
      rw [Bool.and_eq_true,beq_iff_eq] at o
      exact ⟨⟨m,o⟩,n⟩
  · rintro ⟨⟨m,o⟩,n⟩
    exact .inr ⟨h,List.mem_filter.mpr ⟨m,by rw [Bool.and_eq_true,beq_iff_eq]; exact o⟩,List.mem_map_of_mem n⟩

/-- The vertices of the composition as the program makes them. -/
def plugged (s : List Formula) (l : Sheet) (i : ℕ) (a : ℕ → ℕ) (r : Sheet) (j : ℕ) (b : ℕ → ℕ) :
    Kept l i ⊕ Hits l i × {u // u ∈ r.vs} ≃ {n // n ∈ (Sheet.plug s l i a r j b).vs} :=
  Equiv.ofBijective (Sum.elim (fun u => ⟨.old u.1.1,mem_plug_old.mpr ⟨u.1.2,u.2⟩⟩)
    fun p => ⟨.new p.1.1.1 p.2.1,mem_plug_new.mpr ⟨⟨p.1.1.2,p.1.2⟩,p.2.2⟩⟩) (by
    constructor
    · rintro (u|⟨h,u⟩) (v|⟨k,v⟩) e
      · have := Name.old.inj (congrArg Subtype.val e)
        exact congrArg _ (Subtype.ext (Subtype.ext this))
      · cases congrArg Subtype.val e
      · cases congrArg Subtype.val e
      · obtain ⟨c,d⟩ := Name.new.inj (congrArg Subtype.val e)
        exact congrArg _ (Prod.ext (Subtype.ext (Subtype.ext c)) (Subtype.ext d))
    · rintro ⟨n,m⟩
      have m' := m
      change n ∈ List.map _ _ ++ List.flatMap _ _ at m'
      rcases List.mem_append.mp m' with o|o
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp o
        obtain ⟨c,d⟩ := mem_plug_old.mp m
        exact ⟨.inl ⟨⟨u,c⟩,d⟩,rfl⟩
      · obtain ⟨h,_,o⟩ := List.mem_flatMap.mp o
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp o
        obtain ⟨⟨c,d⟩,e⟩ := mem_plug_new.mp m
        exact ⟨.inr ⟨⟨⟨h,c⟩,d⟩,⟨u,e⟩⟩,rfl⟩)

section
variable (hl : Ported l i a zs L m₁) (hr : Ported r j b zs R m₂)
include hl

/-- The mate of a hit is the other end of its colour. -/
lemma mate_mark {h w : {u // u ∈ l.vs}} (o : l.root h.1 = i) (e : l.mate h.1 = some w.1) (n : w.1 ≠ h.1) :
    m₁ w = ((m₁ h).1,!L.s) := by
  have c := (hl.same h w).mp (.inr e)
  have q := (Port.root_info ((hl.root h).mp o)).2
  refine Prod.ext c.symm ?_
  by_contra d
  have : (m₁ w).2 = L.s := by cases x : (m₁ w).2 <;> cases y : L.s <;> simp_all
  exact n (congrArg Subtype.val (hl.inj (Prod.ext c.symm (this.trans q.symm))))

lemma kept_free (u : Kept l i) : ¬ L.used (m₁ u.1).1 := by
  intro o
  obtain ⟨v,e⟩ := hl.range _ o.1
  have r := (hl.root v).mpr (e ▸ o)
  rcases (hl.same u.1 v).mpr (by rw [e]) with d|d
  · rw [← d] at r; exact u.2.1 r
  · exact u.2.2 _ d r

lemma hit_used (h : Hits l i) : L.used (m₁ h.1).1 := Port.used_of ((hl.root h.1).mp h.2.1)

/-- The hit of the port. -/
def hitOf (h : Hits l i) : L.Hit := ⟨(m₁ h.1).1,hit_used hl h⟩

include hr

/-- The same vertices as coordinates of the composition. -/
def composed : Kept l i ⊕ Hits l i × {u // u ∈ r.vs} → Verts L R := Sum.elim
  (fun u => ⟨Atomic.old ⟨(m₁ u.1).1,kept_free hl u⟩ (m₁ u.1).2,hl.live u.1⟩)
  (fun p => ⟨cp (hitOf hl p.1) (m₂ p.2),hr.live p.2⟩)

lemma composed_bijective (cl : Closed l) : Function.Bijective (composed hl hr) := by
  constructor
  · rintro (u|⟨h,u⟩) (v|⟨k,v⟩) e
    · have e := congrArg Subtype.val e
      have c : (m₁ u.1).1 = (m₁ v.1).1 := congrArg Subtype.val (Sum.inl.inj (congrArg Prod.fst e))
      have d : (m₁ u.1).2 = (m₁ v.1).2 := congrArg (fun w : Atomic.Ends L R => w.2) e
      exact congrArg _ (Subtype.ext (hl.inj (Prod.ext c d)))
    · cases congrArg Prod.fst (congrArg Subtype.val e)
    · cases congrArg Prod.fst (congrArg Subtype.val e)
    · have e := congrArg Subtype.val e
      have c := Sum.inr.inj (congrArg Prod.fst e)
      have c₁ : (m₁ h.1).1 = (m₁ k.1).1 := congrArg Subtype.val (congrArg Prod.fst c)
      have c₂ : (m₂ u).1 = (m₂ v).1 := congrArg Prod.snd c
      have c₃ : (m₂ u).2 = (m₂ v).2 := congrArg (fun w : Atomic.Ends L R => w.2) e
      have q₁ := (Port.root_info ((hl.root h.1).mp h.2.1)).2
      have q₂ := (Port.root_info ((hl.root k.1).mp k.2.1)).2
      exact congrArg _ (Prod.ext (Subtype.ext (hl.inj (Prod.ext c₁ (q₁.trans q₂.symm))))
        (hr.inj (Prod.ext c₂ c₃)))
  · rintro ⟨⟨c|⟨c,d⟩,t⟩,o⟩
    · obtain ⟨u,e⟩ := hl.range (c.1,t) o
      have n₁ : l.root u.1 ≠ i := fun h => c.2 (by
        have := Port.used_of ((hl.root u).mp h)
        rwa [e] at this)
      have n₂ : ∀ v, l.mate u.1 = some v → l.root v ≠ i := fun v q h => c.2 (by
        have m := (cl _ u.2 _ q).1
        have := Port.used_of ((hl.root ⟨v,m⟩).mp h)
        rwa [← (hl.same u ⟨v,m⟩).mp (.inr q),e] at this)
      refine ⟨.inl ⟨u,n₁,n₂⟩,Subtype.ext ?_⟩
      have e₁ : (m₁ u).1 = c.1 := congrArg (fun w : L.T => w.1) e
      have e₂ : (m₁ u).2 = t := congrArg (fun w : L.T => w.2) e
      exact Prod.ext (congrArg Sum.inl (Subtype.ext e₁)) e₂
    · obtain ⟨h,e⟩ := hl.range (c.1,L.s) c.2.1
      obtain ⟨k,e'⟩ := hl.range (c.1,!L.s) (Port.hit_live c _)
      have q : l.root h.1 = i := (hl.root h).mpr (e ▸ c.2)
      have m : l.mate h.1 = some k.1 := ((hl.same h k).mpr (by rw [e,e'])).resolve_left fun d => by
        have d : h = k := Subtype.ext d
        subst d
        have := congrArg Prod.snd (e.symm.trans e')
        cases x : L.s <;> simp [x] at this
      obtain ⟨u,f⟩ := hr.range (d,t) o
      refine ⟨.inr ⟨⟨h,q,by rw [m]; rfl⟩,u⟩,Subtype.ext ?_⟩
      have e₁ : (m₁ h).1 = c.1 := congrArg (fun w : L.T => w.1) e
      have f₁ : (m₂ u).1 = d := congrArg (fun w : R.T => w.1) f
      have f₂ : (m₂ u).2 = t := congrArg (fun w : R.T => w.2) f
      exact Prod.ext (congrArg Sum.inr (Prod.ext (Subtype.ext e₁) f₁)) f₂

/-! ## The graph -/

omit hr in
/-- The origin of a copied vertex over the root of the cut. -/
lemma partner {h : Hits l i} (cl : Closed l) : ∃ w : {u // u ∈ l.vs}, l.mate h.1.1 = some w.1 ∧
    m₁ w = ((m₁ h.1).1,!L.s) := by
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp h.2.2
  obtain ⟨m,n⟩ := cl _ h.1.2 _ e
  exact ⟨⟨w,m⟩,e,mate_mark hl (w:=⟨w,m⟩) h.2.1 e n⟩

lemma proj_kept (u : Kept l i) : proj L R (composed hl hr (.inl u)).val = .inl (m₁ u.1) := rfl

lemma proj_on (h : Atomic.Frame L R Ω) {k : Hits l i} {u : {u // u ∈ r.vs}} (o : r.root u.1 = j) :
    proj L R (composed hl hr (.inr (k,u))).val = .inl ((m₁ k.1).1,!L.s) := by
  have q := (hr.root u).mp o
  refine (proj_hit (R:=R) (hitOf hl k) q).trans ?_
  rw [(Port.root_info q).2,h.sign]; rfl

lemma proj_off {k : Hits l i} {u : {u // u ∈ r.vs}} (o : r.root u.1 ≠ j) :
    proj L R (composed hl hr (.inr (k,u))).val = .inr (hitOf hl k,m₂ u) :=
  proj_cp (R:=R) (hitOf hl k) fun q => o ((hr.root u).mpr q)

omit hr in
lemma hit_eq {h k : Hits l i} : hitOf hl h = hitOf hl k ↔ h = k := by
  refine ⟨fun e => ?_,fun e => congrArg _ e⟩
  have q₁ := (Port.root_info ((hl.root h.1).mp h.2.1)).2
  have q₂ := (Port.root_info ((hl.root k.1).mp k.2.1)).2
  exact Subtype.ext (hl.inj (Prod.ext (congrArg Subtype.val e) (q₁.trans q₂.symm)))

lemma plug_adj (cl : Closed l) (h : Atomic.Frame L R Ω) (x y : Kept l i ⊕ Hits l i × {u // u ∈ r.vs}) :
    (Sheet.plug s l i a r j b).adj (plugged s l i a r j b x).1 (plugged s l i a r j b y).1 = true ↔
      (graphOf L R).Adj (composed hl hr x).val (composed hl hr y).val := by
  rw [adj_def]
  rcases x with u|⟨k,u⟩ <;> rcases y with v|⟨k',v⟩
  · exact hl.adj u.1 v.1
  · obtain ⟨w,e,q⟩ := partner hl (h:=k') cl
    change (r.root v.1 == j && match l.mate k'.1.1 with | some w => l.adj u.1.1 w | none => false) = true ↔ _
    rw [e,proj_kept,Bool.and_eq_true,beq_iff_eq]
    by_cases o : r.root v.1 = j
    · rw [proj_on hl hr h o,← q]
      exact (and_iff_right o).trans (hl.adj u.1 w)
    · rw [proj_off hl hr o]
      exact iff_of_false (fun c => o c.1) id
  · obtain ⟨w,e,q⟩ := partner hl (h:=k) cl
    change (r.root u.1 == j && match l.mate k.1.1 with | some w => l.adj w v.1.1 | none => false) = true ↔ _
    rw [e,proj_kept,Bool.and_eq_true,beq_iff_eq]
    by_cases o : r.root u.1 = j
    · rw [proj_on hl hr h o,← q]
      exact (and_iff_right o).trans (hl.adj w v.1)
    · rw [proj_off hl hr o]
      exact iff_of_false (fun c => o c.1) id
  · obtain ⟨w,e,q⟩ := partner hl (h:=k) cl
    obtain ⟨w',e',q'⟩ := partner hl (h:=k') cl
    change (if r.root u.1 == j then r.root v.1 == j && (match l.mate k.1.1,l.mate k'.1.1 with
      | some w,some x => l.adj w x | _,_ => false) else !(r.root v.1 == j) && k.1.1 == k'.1.1 && r.adj u.1 v.1) = true ↔ _
    rw [e,e']
    by_cases o : r.root u.1 = j <;> by_cases o' : r.root v.1 = j
    · rw [proj_on hl hr h o,proj_on hl hr h o',← q,← q']
      simpa [o,o',rel] using hl.adj w w'
    · rw [proj_on hl hr h o,proj_off hl hr o']
      simp [o,o',rel]
    · rw [proj_off hl hr o,proj_on hl hr h o']
      simp [o,o',rel]
    · rw [proj_off hl hr o,proj_off hl hr o']
      have := hr.adj u v
      have t : k.1.1 = k'.1.1 ↔ hitOf hl k = hitOf hl k' :=
        ⟨fun e => (hit_eq hl).mpr (Subtype.ext (Subtype.ext e)),fun e => by rw [(hit_eq hl).mp e]⟩
      simp [o,o',rel,this,t]

theorem plug_compose (cl : Closed l) (h : Atomic.Frame L R Ω) (ok : Allowed L R) :
    (fig (Sheet.plug s l i a r j b)).Iso (Figure.read zs (compose h ok)) := by
  refine iso_maps (plugged s l i a r j b) (Equiv.ofBijective _ (composed_bijective hl hr cl))
    (plug_adj hl hr cl h) ?_ ?_
  · rintro (u|⟨k,u⟩) (v|⟨k',v⟩)
    · change (Name.old u.1.1 = Name.old v.1.1 ∨ (l.mate u.1.1).map Name.old = some (Name.old v.1.1)) ↔
        Sum.inl _ = Sum.inl _
      have := hl.same u.1 v.1
      simp only [Name.old.injEq,Option.map_eq_some_iff,exists_eq_right,Sum.inl.injEq,Subtype.mk.injEq,this]
    · change (Name.old u.1.1 = Name.new k'.1.1 v.1 ∨ (l.mate u.1.1).map Name.old = some (Name.new k'.1.1 v.1)) ↔
        Sum.inl _ = Sum.inr _
      simp
    · change (Name.new k.1.1 u.1 = Name.old v.1.1 ∨ (r.mate u.1).map (Name.new k.1.1) = some (Name.old v.1.1)) ↔
        Sum.inr _ = Sum.inl _
      simp
    · change (Name.new k.1.1 u.1 = Name.new k'.1.1 v.1 ∨ (r.mate u.1).map (Name.new k.1.1) = some (Name.new k'.1.1 v.1)) ↔
        Sum.inr (hitOf hl k,(m₂ u).1) = Sum.inr (hitOf hl k',(m₂ v).1)
      have t : k.1.1 = k'.1.1 ↔ hitOf hl k = hitOf hl k' :=
        ⟨fun e => (hit_eq hl).mpr (Subtype.ext (Subtype.ext e)),fun e => by rw [(hit_eq hl).mp e]⟩
      have := hr.same u v
      rw [Sum.inr.injEq,Prod.mk.injEq,← t,← this]
      simp only [Name.new.injEq,Option.map_eq_some_iff]
      grind
  · rintro (u|⟨k,u⟩)
    · have o : ¬ L.atRoot (m₁ u.1) := fun o => u.2.1 ((hl.root u.1).mpr o)
      have q := hl.spot u.1 (hl.live u.1) o
      change (zs.idxOf (h.tip (composed hl hr (.inl u))).z,(h.tip (composed hl hr (.inl u))).path) =
        (a (l.root u.1.1),[] ++ (l.site u.1.1).2)
      rw [h.left_tip (proj_kept hl hr u) (hl.live u.1)]
      exact q.symm
    · change (zs.idxOf (h.tip (composed hl hr (.inr (k,u)))).z,(h.tip (composed hl hr (.inr (k,u)))).path) =
        if r.root u.1 == j then (match l.mate k.1.1 with
          | some v => Sheet.move (fun k => (a k,[])) (l.site v) | none => (0,[]))
          else Sheet.move (fun k => (b k,[])) (r.site u.1)
      by_cases c : r.root u.1 = j
      · obtain ⟨w,e,q⟩ := partner hl (h:=k) cl
        have p := proj_on hl hr h (k:=k) c
        rw [← q] at p
        rw [if_pos (by simpa using c),e,h.left_tip p (hl.live w)]
        exact (hl.spot w (hl.live w) (proj_left h p)).symm
      · rw [if_neg (by simpa using c),h.right_tip (proj_off hl hr (k:=k) c) (hr.live u)]
        exact (hr.spot u (hr.live u) fun o => c ((hr.root u).mpr o)).symm

end

end PWS.LKStar.Units.Structural.Program.Check
