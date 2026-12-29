import ProofsWithoutSyntax.LKStarMcKinleySweep

/-!
# The bound for the cuts of G8b

If one port of a cut has only positive leaves joined by disjunctions, or a conjunction of two
such formulas, then the calculation of G8b does not enlarge the trees of the roots. For the
second case this holds at the roots where a contraction joins whole witnesses.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Hughes (asked asked_true asked_quiet)
open Perm (Val Addr)
open Compound.Cell

variable {A B : Formula} {x y z u v a b c : Slot} {l m p q d e f k : Rows} {w t : Marks}
  {R : Compound.Cut} {n : ℕ} {σ φ : Slot → Prop}

/-- Positive leaves and disjunctions. -/
def Flat : Formula → Prop
  | .lit _ s => s = true
  | .conj _ _ => False
  | .disj A B => Flat A ∧ Flat B

/-- A conjunction of two flat formulas. -/
def Half : Formula → Prop
  | .conj A B => Flat A ∧ Flat B
  | _ => False

lemma flat_low (h : Flat A.dual) : Low A := by
  induction A with
  | lit a s => cases s <;> [rfl; cases h]
  | conj A B i j => exact ⟨i h.1,j h.2⟩
  | disj => exact h.elim

lemma flip_or (h : Flat x.ty ∨ Flat y.ty) : Flat y.ty ∨ Flat x.ty := h.symm

/-- The bounds for one cut. -/
structure Fine (R : Compound.Cut) : Prop where
  keep : ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual → Rel Void l p ∧ Rel Void m q
  first : ∀ {x l y m p q a s}, R x l y m p q → y.ty = x.ty.dual → x.ty = lit a s → Tight x →
    Fitted m q
  second : ∀ {x l y m p q a s}, R x l y m p q → y.ty = x.ty.dual → y.ty = lit a s → Tight y →
    Fitted l p
  flat : ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual → Flat x.ty ∨ Flat y.ty →
    Tight x → Tight y → Fitted l p ∧ Fitted m q
  left : ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual → Half x.ty → Tight x → Tight y →
    Fitted l p ∧ Rel Stable m q
  right : ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual → Half y.ty → Tight x → Tight y →
    Rel Stable l p ∧ Fitted m q

lemma Fine.swap (h : Fine R) : Fine fun x l y m p q => R y m x l q p where
  keep r e := (h.keep r (turn e)).symm
  first r e := h.second r (turn e)
  second r e := h.first r (turn e)
  flat r e o a b := (h.flat r (turn e) o.symm b a).symm
  left r e o a b := (h.right r (turn e) o b a).symm
  right r e o a b := (h.left r (turn e) o b a).symm

lemma chain_len {a l p : Rows} (h : Rel σ l a) (e : ctx p = ctx l) : p.length = a.length :=
  (len_eq e).trans h.length_eq

/-- Two flat cuts one after the other. -/
lemma Fine.chain_flat (s : Fine R) (h : Chain R x l y m u v d p q e) (a : u.ty = x.ty.dual)
    (b : v.ty = y.ty.dual) (hx : Flat x.ty ∨ Flat u.ty) (hy : Flat y.ty ∨ Flat v.ty)
    (tx : Tight x) (ty : Tight y) (tu : Tight u) (tv : Tight v) :
    Fitted l p ∧ Fitted m q ∧ Fitted d e := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨L,M⟩ := s.flat g a hx tx tu
  cases M with | cons i M =>
  obtain ⟨N,O⟩ := s.flat r (i.ty.trans b) (by rwa [i.ty]) ty (tv.fit i)
  obtain ⟨O₁,O₂⟩ := parts O (chain_len (σ:=fun _ => True) L.rel hp)
  exact ⟨L.trans O₁,N,Fitted.trans M O₂⟩

lemma Fine.orders_flat (s : Fine R) (h : Orders R x l y m u v d p q e) (a : u.ty = x.ty.dual)
    (b : v.ty = y.ty.dual) (hx : Flat x.ty ∨ Flat u.ty) (hy : Flat y.ty ∨ Flat v.ty)
    (tx : Tight x) (ty : Tight y) (tu : Tight u) (tv : Tight v) :
    Fitted l p ∧ Fitted m q ∧ Fitted d e := by
  rcases h with h|h
  · exact s.chain_flat h a b hx hy tx ty tu tv
  · obtain ⟨i,j,k⟩ := s.chain_flat h b a hy hx ty tx tv tu
    exact ⟨j,i,k⟩

lemma Fine.chain_keep (s : Fine R) (h : Chain R x l y m u v d p q e) (a : u.ty = x.ty.dual)
    (b : v.ty = y.ty.dual) : Rel Void l p ∧ Rel Void m q ∧ Rel Void d e := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨L,M⟩ := s.keep g a
  cases M with | cons i M =>
  obtain ⟨N,O⟩ := s.keep r (i.1.trans b)
  obtain ⟨O₁,O₂⟩ := parts O (chain_len L hp)
  exact ⟨L.trans void_closed O₁,N,Rel.trans void_closed M O₂⟩

lemma Fine.orders_keep (s : Fine R) (h : Orders R x l y m u v d p q e) (a : u.ty = x.ty.dual)
    (b : v.ty = y.ty.dual) : Rel Void l p ∧ Rel Void m q ∧ Rel Void d e := by
  rcases h with h|h
  · exact s.chain_keep h a b
  · obtain ⟨i,j,k⟩ := s.chain_keep h b a
    exact ⟨j,i,k⟩

lemma split_types {A : Formula} (e : conj x.ty y.ty = A) (h : (par u v).ty = A.dual) :
    u.ty = x.ty.dual ∧ v.ty = y.ty.dual := by
  rw [par_ty,← e,dual] at h
  exact disj.inj h

lemma tight_point {a : ℕ} {s : Bool} {i : ℕ} (ty : z.ty = lit a s) (h : Tight z) :
    Fit (hit (atom a s i)) z := by
  cases z with
  | gap B => exact .empty (congrArg gap ty)
  | hit v =>
    obtain ⟨B,t⟩ := v
    obtain rfl : B = lit a s := ty
    exact .on (h.trans_eq rfl)

lemma tight_girth {a : ℕ} {s : Bool} (ty : x.ty = lit a s) (h : Tight x) : girth x ≤ 1 := by
  cases x with
  | gap => exact Nat.zero_le _
  | hit v =>
    obtain ⟨B,t⟩ := v
    obtain rfl : B = lit a s := ty
    exact h

lemma load_start : load ((x,true) :: quiet l) = girth x := by
  simp [load]

lemma marks_start {P : Slot → Prop} (h : P x) : ∀ v ∈ asked ((x,true) :: quiet l), P v := by
  rw [asked_true,asked_quiet]
  exact fun v m => List.mem_singleton.mp m ▸ h

lemma Fine.receive (s : Fine R) : Fine (Receive forest R) := by
  have done {σ : Slot → Prop} {x : Slot} {l p : Rows} {P : Prop}
      (h : Rel σ (stay ((x,true) :: quiet l)) p ∧ P) : Rel σ l p ∧ P := by
    rwa [stay_true,stay_quiet] at h
  have second : ∀ {x l y m p q a s}, Receive forest R x l y m p q → y.ty = x.ty.dual →
      y.ty = lit a s → Tight y → Fitted l p := by
    rintro x l y m p q a s ⟨o,h⟩ e ey ty
    have ex : x.ty = lit a (!s) := by rw [turn e,ey]; rfl
    refine Rel.fitted (done (sweep_bound (φ:=Void) h o False False mild_all
      (.inr ⟨void_doubles,fun _ _ => trivial,void_closed⟩) False.elim e
      (fun b r i g _ => tight_point ?_ ty) (fun g => ?_) (marks_start ⟨rfl,False.elim⟩)
      False.elim)).1 fun _ => trivial
    · rw [e,← g]; simp [dual]
    · rw [ex] at g; cases g
  have first : ∀ {x l y m p q a s}, Receive forest R x l y m p q → y.ty = x.ty.dual →
      x.ty = lit a s → Tight x → Fitted m q := by
    rintro x l y m p q a s ⟨o,h⟩ e ex tx
    refine Rel.fitted (done (sweep_bound (φ:=fun _ => True) h o True False mild_void
      (.inl trivial) False.elim e
      (fun b r i _ g => (not_void g).elim) (fun g => ?_) (marks_start ⟨rfl,False.elim⟩)
      fun _ => load_start.trans_le (tight_girth ex tx))).2 fun _ => trivial
    rw [ex] at g; cases g
  refine ⟨?_,first,second,?_,?_,?_⟩
  · rintro x l y m p q ⟨o,h⟩ e
    refine done (sweep_bound (φ:=Void) h o False False mild_void
      (.inr ⟨void_doubles,fun _ => id,void_closed⟩) False.elim e
      (fun b r i _ g => (not_void g).elim) ?_ (marks_start ⟨rfl,False.elim⟩) False.elim)
    intro x' y' u v l m p q c g zz _ O
    obtain ⟨i,j⟩ := split_types g (zz ▸ e)
    exact s.orders_keep O i j
  · rintro x l y m p q r e fl tx ty
    have o := r.1
    cases ex : x.ty with
    | lit a b => exact ⟨second r e (by rw [e,ex]; rfl) ty,first r e ex tx⟩
    | disj => rw [ex] at o; exact o.elim
    | conj B C =>
      have fl : Flat B.dual ∧ Flat C.dual := by
        rcases fl with fl|fl
        · rw [ex] at fl; exact fl.elim
        · rw [e,ex] at fl; exact fl
      have low : Low (conj B C) := ⟨flat_low fl.1,flat_low fl.2⟩
      have wd : girth x ≤ 1 := by
        cases x with
        | gap => exact Nat.zero_le _
        | hit v =>
          obtain ⟨D,t⟩ := v
          obtain rfl : D = conj B C := ex
          exact tx.2 low
      suffices k : Rel (fun _ => True) l p ∧ Rel (fun _ => True) m q from
        ⟨k.1.fitted fun _ => trivial,k.2.fitted fun _ => trivial⟩
      refine done (sweep_bound (σ:=fun _ => True) (φ:=fun _ => True) r.2 o True True
        mild_all (.inl trivial) (fun _ => .inl trivial) e (fun a b i g => by rw [ex] at g; cases g)
        ?_ (marks_start ⟨rfl,fun _ => tx⟩) fun _ => load_start.trans_le wd)
      intro x' y' u v l m p q c g zz tt O
      obtain ⟨i,j⟩ := split_types g (zz ▸ e)
      obtain ⟨g₁,g₂⟩ := conj.inj (g.trans ex)
      obtain ⟨tu,tv⟩ := (zz ▸ ty : Tight (par u v)).par
      obtain ⟨X,Y,Z⟩ := s.orders_flat O i j (.inr (by rw [i,g₁]; exact fl.1))
        (.inr (by rw [j,g₂]; exact fl.2)) (tt trivial).1 (tt trivial).2 tu tv
      exact ⟨X.rel,Y.rel,Z.rel⟩
  · rintro x l y m p q ⟨o,h⟩ e hh tx ty
    cases ex : x.ty with
    | lit | disj => rw [ex] at hh; exact hh.elim
    | conj B C =>
      rw [ex] at hh
      suffices k : Rel (fun _ => True) l p ∧ Rel Stable m q from
        ⟨k.1.fitted fun _ => trivial,k.2⟩
      refine done (sweep_bound (σ:=fun _ => True) (φ:=Stable) h o False True mild_all
        (.inr ⟨stable_doubles,fun _ _ => trivial,stable_closed⟩) (fun _ => .inr fun _ => trivial) e
        (fun a b i g => by rw [ex] at g; cases g) ?_ (marks_start ⟨rfl,fun _ => tx⟩) False.elim)
      intro x' y' u v l m p q c g zz tt O
      obtain ⟨i,j⟩ := split_types g (zz ▸ e)
      obtain ⟨g₁,g₂⟩ := conj.inj (g.trans ex)
      obtain ⟨tu,tv⟩ := (zz ▸ ty : Tight (par u v)).par
      obtain ⟨X,Y,Z⟩ := s.orders_flat O i j (.inl (g₁ ▸ hh.1)) (.inl (g₂ ▸ hh.2))
        (tt trivial).1 (tt trivial).2 tu tv
      exact ⟨X.rel,Y.rel,Z.rel⟩
  · rintro x l y m p q ⟨o,h⟩ e hh
    rw [e] at hh
    cases ex : x.ty with
    | lit | conj => rw [ex] at hh; exact hh.elim
    | disj => rw [ex] at o; exact o.elim

lemma Fine.round (s : Fine R) : Fine (Round forest R) := by
  have er : Fine (Compound.Erase) := by
    have all {x l y m p q} (h : Compound.Erase x l y m p q) : Fitted l p ∧ Fitted m q := by
      cases h with
      | left => exact ⟨fits_refl _,fits_blanks _⟩
      | right => exact ⟨fits_blanks _,fits_refl _⟩
    exact ⟨fun h _ => (all h).imp Fitted.rel Fitted.rel,fun h _ _ _ => (all h).2,
      fun h _ _ _ => (all h).1,fun h _ _ _ _ => all h,fun h _ _ _ _ => (all h).imp id Fitted.rel,
      fun h _ _ _ _ => (all h).imp Fitted.rel id⟩
  have a := s.receive
  have b := s.receive.swap
  constructor
  · intro x l y m p q h
    cases h with
    | erase h => exact er.keep h
    | left _ _ h => exact a.keep h
    | right _ _ h => exact b.keep h
  · intro x l y m p q c r h
    cases h with
    | erase h => exact er.first h
    | left _ _ h => exact a.first h
    | right _ _ h => exact b.first h
  · intro x l y m p q c r h
    cases h with
    | erase h => exact er.second h
    | left _ _ h => exact a.second h
    | right _ _ h => exact b.second h
  · intro x l y m p q h
    cases h with
    | erase h => exact er.flat h
    | left _ _ h => exact a.flat h
    | right _ _ h => exact b.flat h
  · intro x l y m p q h
    cases h with
    | erase h => exact er.left h
    | left _ _ h => exact a.left h
    | right _ _ h => exact b.left h
  · intro x l y m p q h
    cases h with
    | erase h => exact er.right h
    | left _ _ h => exact a.right h
    | right _ _ h => exact b.right h

theorem fine_run (n : ℕ) : Fine (run forest n) := by
  induction n with
  | zero =>
    exact ⟨fun h => h.elim,fun h => h.elim,fun h => h.elim,fun h => h.elim,fun h => h.elim,
      fun h => h.elim⟩
  | succ n ih => exact ih.round

/-! ## The cut of Example 15 -/

/-- A cut on `B ∧ a` with B half and one witness: the roots of the other premise do not
grow where contraction joins whole witnesses. -/
theorem outer_bound {B : Formula} {n : ℕ} (h : Calculate forest x l y m p q)
    (ex : x.ty = conj B (lit n true)) (hB : Half B) (e : y.ty = x.ty.dual) (tx : Tight x)
    (ty : Tight y) (one : girth x ≤ 1) : Rel Stable m q := by
  have hr : run forest (rank x.ty) x l y m p q := h
  cases hk : rank x.ty with
  | zero => rw [hk] at hr; exact hr.elim
  | succ r =>
  rw [hk] at hr
  have s := fine_run r
  cases hr with
  | erase g => cases g <;> [exact rel_blanks _; exact .refl _]
  | right _ _ g => have := g.1; rw [e,ex] at this; exact this.elim
  | left _ _ g =>
    refine (sweep_bound (σ:=Void) (φ:=Stable) g.2 g.1 True True mild_void (.inl trivial)
      (fun _ => .inl trivial) e (fun b r i _ g => (not_void g).elim) ?_
      (marks_start ⟨rfl,fun _ => tx⟩) fun _ => load_start.trans_le one).2
    intro x' y' u v l m p q c g zz tt O
    obtain ⟨i,j⟩ := split_types g (zz ▸ e)
    obtain ⟨g₁,g₂⟩ := conj.inj (g.trans ex)
    obtain ⟨tu,tv⟩ := (zz ▸ ty : Tight (par u v)).par
    obtain ⟨X,Y,-⟩ := s.orders_keep O i j
    refine ⟨X,Y,?_⟩
    rcases O with ⟨a',w,b',G,H,hp⟩|⟨a',w,b',G,H,hp⟩
    · obtain ⟨L,M⟩ := s.left G i (g₁ ▸ hB) (tt trivial).1 tu
      cases M with | cons i' M =>
      have N := s.first H (i'.1.trans j) g₂ (tt trivial).2
      obtain ⟨-,N⟩ := parts N (chain_len (σ:=fun _ => True) L.rel hp)
      exact Rel.trans stable_closed M (Fitted.rel N)
    · have M := s.first G j g₂ (tt trivial).2
      have L := (s.keep G j).1
      cases M with | cons i' M =>
      obtain ⟨-,N⟩ := s.left H (i'.ty.trans i) (g₁ ▸ hB) (tt trivial).1 (tu.fit i')
      obtain ⟨-,N⟩ := parts N (chain_len L hp)
      exact Rel.trans stable_closed (Fitted.rel M) N

end PWS.LKStar.McKinley
