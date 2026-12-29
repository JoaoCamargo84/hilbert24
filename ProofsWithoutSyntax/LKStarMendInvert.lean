import ProofsWithoutSyntax.LKStarMendRoot

/-!
# Rebuilding one root

`invert` rebuilds the formula at one root. A disjunction is opened. At a conjunction the proof is
projected to both conjuncts, and the two projections are joined over the common context, whose
two copies are contracted. The result passes the component test at this root, and keeps it at
every other root that passed it.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ : ASeq} {A B : Formula} {c z : Addr} {b : Bool} {l m n : Loc} {X X' : Linking Γ}

/-! ## Free addresses -/

/-- No other root lies at an extension of c. -/
def Room (Γ : ASeq) (c : Addr) : Prop := ∀ z, Γ z ≠ none → c <:+ z → z = c

lemma room_of_incomp (h : Perm.Incomp Γ) (k : Γ c ≠ none) : Room Γ c :=
  fun z m s => (h c z k m s).symm

lemma longer (d : ℕ) (c : Addr) : d :: c ≠ c := fun e => by simpa using congrArg List.length e

lemma Room.fresh (h : Room Γ c) : Fresh Γ c := by
  constructor <;> by_contra n <;> exact longer _ c (h _ n (List.suffix_cons _ c))

lemma Room.update (h : Room Γ c) (F : Formula) : Room (Function.update Γ c (some F)) c := by
  intro z k s
  by_cases e : z = c
  · exact e
  · rw [Function.update_of_ne e] at k
    exact h z k s

lemma room_child {x : ℕ} (h : Room Γ c) :
    Room (split Γ c A B) (x :: c) := by
  intro z k s
  have up : c <:+ z := (List.suffix_cons x c).trans s
  have size := s.length_le
  by_cases e : z = c
  · subst e; simp at size
  by_cases e₀ : z = 0 :: c
  · subst e₀; exact (s.eq_of_length (by simp)).symm
  by_cases e₁ : z = 1 :: c
  · subst e₁; exact (s.eq_of_length (by simp)).symm
  · rw [split_off e ⟨e₀,e₁⟩] at k
    exact (e (h z k up)).elim

/-! ## Closing a disjunction -/

/-- Leaves at the two children of c move below c. -/
def par (c : Addr) (l : Loc) : Loc :=
  if l.1 = 0 :: c then (c,false :: l.2) else if l.1 = 1 :: c then (c,true :: l.2) else l

lemma par_at (c : Addr) (b : Bool) (p : Path) :
    par c ((if b then 1 else 0) :: c,p) = (c,b :: p) := by
  cases b <;> simp [par]

lemma par_off (h : l.1 ≠ 0 :: c ∧ l.1 ≠ 1 :: c) : par c l = l := by simp [par,h]

/-- A leaf after opening c is at a child of c or at an old root. -/
lemma split_leaf {a : Atom ℕ} (k : Leaf (split Γ c A B) l a) :
    (∃ b p, l = ((if b then 1 else 0) :: c,p) ∧ Spot (cond b B A) p a) ∨
      l.1 ≠ c ∧ (l.1 ≠ 0 :: c ∧ l.1 ≠ 1 :: c) := by
  by_cases e₀ : l.1 = 0 :: c
  · obtain ⟨p,r,t⟩ := k.at_root split_low e₀
    exact .inl ⟨false,p,r,t⟩
  by_cases e₁ : l.1 = 1 :: c
  · obtain ⟨p,r,t⟩ := k.at_root split_high e₁
    exact .inl ⟨true,p,r,t⟩
  · refine .inr ⟨fun e => k.live (by rw [e]; exact split_self),e₀,e₁⟩

lemma split_child (b : Bool) : split Γ c A B ((if b then 1 else 0) :: c) = some (cond b B A) := by
  cases b
  · exact split_low
  · exact split_high

lemma child_ne {z : Addr} (h : z ≠ 0 :: c ∧ z ≠ 1 :: c) (b : Bool) :
    z ≠ (if b then 1 else 0) :: c := by
  cases b
  · exact h.1
  · exact h.2

lemma child_inj {b b' : Bool} (h : (if b then 1 else 0) :: c = (if b' then 1 else 0) :: c) :
    b = b' := by cases b <;> cases b' <;> simp_all

theorem par_carry (h : Γ c = some (disj A B)) : Carry (split Γ c A B) Γ Set.univ (par c) := by
  constructor
  · intro l a _ k
    rcases split_leaf k with ⟨b,p,rfl,t⟩|⟨e,f⟩
    · rw [par_at]
      exact ⟨_,h,spot_disj.mpr ⟨b,p,rfl,t⟩⟩
    · rw [par_off f]
      exact (leaf_congr (split_off e f)).mp k
  · intro l m a a' _ _ k k'
    rcases split_leaf k with ⟨b,p,rfl,t⟩|⟨e,f⟩ <;>
      rcases split_leaf k' with ⟨b',q,rfl,t'⟩|⟨e',f'⟩
    · rw [par_at,par_at,raw_at (l:=(_,p)) (split_child b),raw_at (l:=(c,b :: p)) h,cross_disj]
      cases b <;> cases b' <;> simp
    · rw [par_at,par_off f']
      exact iff_of_false (fun r => e' r.1.symm) (fun r => child_ne f' b r.1.symm)
    · rw [par_at,par_off f]
      exact iff_of_false (fun r => e r.1) (fun r => child_ne f b' r.1)
    · rw [par_off f,par_off f']
      exact (raw_congr (split_off e f)).symm
  · intro l y a _ k r
    rcases split_leaf k with ⟨b,p,rfl,t⟩|⟨e,f⟩
    · rw [par_at] at r
      obtain ⟨z,q⟩ := y
      obtain rfl : c = z := r.1
      have x := ((raw_at (l:=(c,b :: p)) h).mp r).2
      obtain ⟨d,p',q',u,rfl⟩ := cross_heads x
      cases u
      exact ⟨(_,q'),trivial,(raw_at (l:=(_,p)) (split_child b)).mpr
        ⟨rfl,(cross_disj.mp x).2⟩,par_at _ _ _⟩
    · rw [par_off f] at r
      have w := (raw_congr (split_off (A:=A) (B:=B) e f)).mpr r
      exact ⟨y,trivial,w,par_off ⟨fun g => f.1 (w.1.trans g),fun g => f.2 (w.1.trans g)⟩⟩

lemma par_mirrors :
    Mirrors (split Γ c A B) Set.univ (par c) := by
  intro l m n a a' a'' _ _ _ kl km kn o f i
  rcases split_leaf kl with ⟨b,p,rfl,_⟩|⟨u,v⟩
  · rcases split_leaf km with ⟨b',q,rfl,_⟩|⟨u',v'⟩
    · obtain rfl := child_inj o.1
      rcases split_leaf kn with ⟨b'',r,rfl,_⟩|⟨u'',v''⟩
      · rw [par_at,par_at,par_at] at i
        exact (inside_same.mp i).2
      · rw [par_at,par_off v''] at f
        exact (u'' f.symm).elim
    · exact (child_ne v' b o.1.symm).elim
  · have v' : m.1 ≠ 0 :: c ∧ m.1 ≠ 1 :: c := o.1 ▸ v
    rcases split_leaf kn with ⟨b'',r,rfl,_⟩|⟨u'',v''⟩
    · rw [par_at,par_off v] at f
      exact (u f).elim
    · rwa [par_off v,par_off v',par_off v''] at i

lemma unpar_mirrors (h : Γ c = some (disj A B)) (r : Room Γ c) :
    Mirrors Γ Set.univ (unpar c) := by
  intro l m n a a' a'' _ _ _ kl km kn o f i
  by_cases e : l.1 = c
  · obtain ⟨b,p,rfl,_⟩ := kl.at_disj h e
    obtain ⟨b',q,rfl,_⟩ := km.at_disj h (o.1.symm.trans e)
    obtain ⟨rfl,_⟩ := cross_disj.mp ((raw_at (l:=(c,b :: p)) h).mp o).2
    by_cases g : n.1 = c
    · obtain ⟨b'',q',rfl,_⟩ := kn.at_disj h g
      rw [unpar_at,unpar_at] at f
      obtain rfl := child_inj f
      rw [unpar_at,unpar_at,unpar_at] at i
      exact inside_same.mpr ⟨rfl,i⟩
    · rw [unpar_at,unpar_off g] at f
      exact (child_ne (r.fresh.off kn.live) b f.symm).elim
  · have e' : m.1 ≠ c := fun g => e (o.1.trans g)
    by_cases g : n.1 = c
    · obtain ⟨b'',q',rfl,_⟩ := kn.at_disj h g
      rw [unpar_at,unpar_off e] at f
      exact (child_ne (r.fresh.off kl.live) b'' f).elim
    · rwa [unpar_off e,unpar_off e',unpar_off g] at i

lemma opening (h : Γ c = some (disj A B)) (r : Room Γ c) :
    Carry Γ (split Γ c A B) Set.univ (unpar c) :=
  unpar_carry h split_low split_high fun n k =>
    ⟨split_off n (r.fresh.off k),(r.fresh.off k).1,(r.fresh.off k).2⟩

/-- A conjunct at c itself, planted below the conjunction at c. -/
lemma plant_back (h : Γ c = some (conj A B)) (b : Bool) :
    Plant (Function.update Γ c (some (cond b B A))) Γ c c b A B where
  root := by simp
  out := h
  ctx := fun n _ => (Function.update_of_ne n _ _).symm
  off := fun n _ => n

/-! ## The construction -/

/-- Rebuild the formula at the root c. -/
def invert : (A : Formula) → {Γ : ASeq} → (c : Addr) → Γ c = some A → Room Γ c →
    Linking Γ → Linking Γ
  | .lit _ _, _, _, _, _, X => X
  | .disj A B, _, c, h, r, X =>
    (invert B (1 :: c) split_high (room_child r)
      (invert A (0 :: c) split_low (room_child r)
        (X.carry Set.univ (opening h r) (fun _ _ => trivial)))).carry
      Set.univ (par_carry h) (fun _ _ => trivial)
  | .conj A B, _, c, h, r, X =>
    (invert A c (update_self_eq A) (r.update A) (X.project h false)).conjoin
      (invert B c (update_self_eq B) (r.update B) (X.project h true))
      (plant_back h false) (plant_back h true)

theorem invert_lax (h : Γ c = some A) (r : Room Γ c) (l : X.Lax) :
    (invert A c h r X).Lax := by
  induction A generalizing Γ c with
  | lit => exact l
  | disj A B i j => exact carry_hub.mpr (j _ _ (i _ _ (carry_hub.mpr l)))
  | conj A B i j =>
    exact conjoin_lax _ _ (i _ _ (project_lax l h false)) (j _ _ (project_lax l h true))

theorem invert_iso (h : Γ c = some A) (r : Room Γ c) (l : X.Iso X') :
    (invert A c h r X).Iso (invert A c h r X') := by
  induction A generalizing Γ c with
  | lit => exact l
  | disj A B i j => exact whole_iso (j _ _ (i _ _ (whole_iso l)))
  | conj A B i j =>
    exact conjoin_congr _ _ (i _ _ (project_iso l h false)) (j _ _ (project_iso l h true))

/-- Roots other than c keep the test, and c passes it afterwards. -/
theorem invert_tight (h : Γ c = some A) (r : Room Γ c) :
    TightAt (invert A c h r X) c ∧
      ∀ z, z ≠ c → TightAt X z → TightAt (invert A c h r X) z := by
  induction A generalizing Γ c with
  | lit a s =>
    refine ⟨?_,fun _ _ t => t⟩
    change TightAt X c
    intro x y w q _ _ _ k
    rw [raw_at (l:=X.loc x) (by rw [q]; exact h)] at k
    exact k.2.elim
  | disj A B i j =>
    let X₀ := X.carry Set.univ (opening h r) (fun _ _ => trivial)
    let X₁ := invert A (0 :: c) split_low (room_child r) X₀
    let X₂ := invert B (1 :: c) split_high (room_child r) X₁
    have i' := i (Γ:=split Γ c A B) (c:=0 :: c) (X:=X₀) split_low (room_child r)
    have j' := j (Γ:=split Γ c A B) (c:=1 :: c) (X:=X₁) split_high (room_child r)
    have low : TightAt X₂ (0 :: c) := j'.2 _ (by simp) i'.1
    constructor
    · refine carry_at (X:=X₂) par_mirrors fun u _ e => ?_
      rcases split_leaf (X₂.leaf u) with ⟨b,p,q,_⟩|⟨n,v⟩
      · rw [q]
        cases b
        · exact low
        · exact j'.1
      · rw [par_off v] at e
        exact (n e).elim
    · intro z n t
      refine carry_at (X:=X₂) par_mirrors fun u _ e => ?_
      rcases split_leaf (X₂.leaf u) with ⟨b,p,q,_⟩|⟨_,v⟩
      · rw [q,par_at] at e
        exact (n e.symm).elim
      · rw [par_off v] at e
        rw [e] at v ⊢
        refine j'.2 z v.2 (i'.2 z v.1 (carry_at (X:=X) (unpar_mirrors h r) fun u _ e => ?_))
        by_cases g : (X.loc u).1 = c
        · obtain ⟨b,p,q,_⟩ := (X.leaf u).at_disj h g
          rw [q,unpar_at] at e
          exact (child_ne v b e.symm).elim
        · rw [unpar_off g] at e
          exact e ▸ t
  | conj A B i j =>
    have i' := i (Γ:=Function.update Γ c (some A)) (c:=c) (X:=X.project h false)
      (update_self_eq A) (r.update A)
    have j' := j (Γ:=Function.update Γ c (some B)) (c:=c) (X:=X.project h true)
      (update_self_eq B) (r.update B)
    have back {b : Bool} {Δ : ASeq} {Y : Linking Δ} {u : Token Y.ι} {z : Addr} (n : z ≠ c)
        (e : (plant c c b (Y.loc u)).1 = z) : (Y.loc u).1 = z ∧ (Y.loc u).1 ≠ c := by
      by_cases g : (Y.loc u).1 = c
      · rw [show Y.loc u = (c,(Y.loc u).2) from Prod.ext g rfl,plant_at] at e
        exact (n e.symm).elim
      · rw [plant_off g] at e
        exact ⟨e,g⟩
    have here {b : Bool} {Δ : ASeq} {Y : Linking Δ} {u : Token Y.ι}
        (e : (plant c c b (Y.loc u)).1 = c) : (Y.loc u).1 = c := by
      by_contra g
      rw [plant_off g] at e
      exact g e
    have proj (b : Bool) {z : Addr} (n : z ≠ c) (t : TightAt X z) :
        TightAt (X.project h b) z := by
      refine carry_at (mirrors_strip h b) fun u _ e => ?_
      by_cases g : (X.loc u).1 = c
      · rw [strip,ite_eq_left g] at e
        exact (n e.symm).elim
      · rw [strip,ite_eq_right g] at e
        exact e ▸ t
    constructor
    · refine conjoin_at (plant_back h false) (plant_back h true) (fun u e => ?_) fun u e => ?_
      · rw [here e]; exact i'.1
      · rw [here e]; exact j'.1
    · intro z n t
      refine conjoin_at (plant_back h false) (plant_back h true) (fun u e => ?_) fun u e => ?_
      · obtain ⟨p,q⟩ := back n e
        rw [p]
        exact i'.2 z n (proj false n t)
      · obtain ⟨p,q⟩ := back n e
        rw [p]
        exact j'.2 z n (proj true n t)

end PWS.LKStar.Mend
