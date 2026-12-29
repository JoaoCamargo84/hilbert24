import ProofsWithoutSyntax.LKStarUnitECompoundCalculate

/-!
# F1 · Addition of slots, with units

A slot over A is an optional expansion tree. Addition of slots is commutative and associative,
and two decompositions of one slot have a common refinement. This is `LKStarG12Slots` with ⊤ and ⊥.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound.Side

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

variable {ι : Type} {A B : Formula} {x y z u v a b c d : Cell ι}

/-! ## Optional trees -/

def gl (A : Formula) : Option (Tree ι A) → Option (Tree ι A) → Option (Tree ι A)
  | none,t => t
  | some s,none => some s
  | some s,some t => some (Atomic.glue A s t)

def cel (A : Formula) : Option (Tree ι A) → Cell ι
  | none => gap A
  | some s => hit ⟨A,s⟩

@[simp] lemma cel_ty (s : Option (Tree ι A)) : (cel A s).ty = A := by cases s <;> rfl

lemma cel_inj {s t : Option (Tree ι A)} (h : cel A s = cel A t) : s = t := by
  cases s <;> cases t <;> simp_all [cel]

lemma cel_of (x : Cell ι) : ∃ s, x = cel x.ty s := by
  cases x with
  | gap => exact ⟨none,rfl⟩
  | hit v => exact ⟨some v.2,rfl⟩

lemma cel_of' (h : x.ty = A) : ∃ s, x = cel A s := h ▸ cel_of x

lemma gl_none (s : Option (Tree ι A)) : gl A s none = s := by cases s <;> rfl

lemma add_iff : AddCell x y z ↔ ∃ A s t, x = cel A s ∧ y = cel A t ∧ z = cel A (gl A s t) := by
  constructor
  · intro h
    cases h with
    | left =>
      obtain ⟨t,h⟩ := cel_of y
      exact ⟨_,none,t,rfl,h,h⟩
    | right =>
      obtain ⟨t,h⟩ := cel_of x
      exact ⟨_,t,none,h,rfl,by rwa [gl_none]⟩
    | plus A s t => exact ⟨A,some s,some t,rfl,rfl,rfl⟩
  · rintro ⟨A,s,t,rfl,rfl,rfl⟩
    cases s with
    | none =>
      have h := AddCell.left (cel A t)
      rwa [cel_ty] at h
    | some s =>
      cases t with
      | none => exact AddCell.right (hit ⟨A,s⟩)
      | some t => exact .plus A s t

lemma add_cel {s t : Option (Tree ι A)} : AddCell (cel A s) (cel A t) (cel A (gl A s t)) :=
  add_iff.mpr ⟨A,s,t,rfl,rfl,rfl⟩

lemma add_cel_iff {s t : Option (Tree ι A)} :
    AddCell (cel A s) (cel A t) z ↔ z = cel A (gl A s t) := by
  constructor
  · intro h
    obtain ⟨B,s',t',e,f,rfl⟩ := add_iff.mp h
    obtain rfl : A = B := by simpa using congrArg Cell.ty e
    rw [cel_inj e,cel_inj f]
  · rintro rfl; exact add_cel

theorem add_unique (h : AddCell x y z) (k : AddCell x y u) : z = u := by
  obtain ⟨A,s,t,rfl,rfl,rfl⟩ := add_iff.mp h
  exact (add_cel_iff.mp k).symm

/-! ## Disjunctions -/

def dj : Option (Tree ι A) → Option (Tree ι B) → Option (Tree ι (disj A B))
  | none,none => none
  | some a,none => some (OrTree.left a)
  | none,some b => some (OrTree.right b)
  | some a,some b => some (OrTree.both a b)

lemma par_cel (s : Option (Tree ι A)) (t : Option (Tree ι B)) :
    par (cel A s) (cel B t) = cel (disj A B) (dj s t) := by
  cases s <;> cases t <;> rfl

lemma dj_surj (s : Option (Tree ι (disj A B))) : ∃ a b, s = dj a b := by
  match s with
  | none => exact ⟨none,none,rfl⟩
  | some (.left a) => exact ⟨some a,none,rfl⟩
  | some (.right b) => exact ⟨none,some b,rfl⟩
  | some (.both a b) => exact ⟨some a,some b,rfl⟩

lemma dj_inj {a a' : Option (Tree ι A)} {b b' : Option (Tree ι B)} (h : dj a b = dj a' b') :
    a = a' ∧ b = b' := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases h <;> exact ⟨rfl,rfl⟩

lemma gl_dj (a c : Option (Tree ι A)) (b d : Option (Tree ι B)) :
    gl (disj A B) (dj a b) (dj c d) = dj (gl A a c) (gl B b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-! ## Multisets -/

variable {α : Type}

def ms : Option (Expansion α) → Multiset α
  | none => 0
  | some s => s.terms

def ox (m : Multiset α) : Option (Expansion α) := if h : m = 0 then none else some ⟨m,h⟩

lemma ms_ox (m : Multiset α) : ms (ox m) = m := by
  unfold ox; split
  · next h => exact h.symm
  · rfl

lemma ms_inj {s t : Option (Expansion α)} (h : ms s = ms t) : s = t := by
  rcases s with _|⟨s,hs⟩ <;> rcases t with _|⟨t,ht⟩
  · rfl
  · exact (ht h.symm).elim
  · exact (hs h).elim
  · obtain rfl : s = t := h; rfl

def ge : Option (Expansion α) → Option (Expansion α) → Option (Expansion α)
  | none,t => t
  | some s,none => some s
  | some s,some t => some (s.plus t)

lemma ms_ge (s t : Option (Expansion α)) : ms (ge s t) = ms s + ms t := by
  cases s <;> cases t <;> simp [ge,ms,Expansion.plus]

lemma refine_ms {s t u v : Multiset α} (h : s + t = u + v) :
    ∃ a b c d, s = a + b ∧ t = c + d ∧ u = a + c ∧ v = b + d := by
  refine ⟨s ∩ u,s - s ∩ u,u - s ∩ u,t - (u - s ∩ u),?_,?_,?_,?_⟩ <;>
    (ext x
     have := congrArg (Multiset.count x) h
     simp only [Multiset.count_add,Multiset.count_sub,Multiset.count_inter] at this ⊢
     omega)

lemma refine_ge {s t u v : Option (Expansion α)} (h : ge s t = ge u v) :
    ∃ a b c d, s = ge a b ∧ t = ge c d ∧ u = ge a c ∧ v = ge b d := by
  have h := congrArg ms h
  rw [ms_ge,ms_ge] at h
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄⟩ := refine_ms h
  refine ⟨ox a,ox b,ox c,ox d,?_,?_,?_,?_⟩ <;> apply ms_inj <;> simpa [ms_ge,ms_ox]

lemma ge_comm (s t : Option (Expansion α)) : ge s t = ge t s := by
  apply ms_inj; rw [ms_ge,ms_ge,add_comm]

lemma ge_medial (a b c d : Option (Expansion α)) : ge (ge a b) (ge c d) = ge (ge a c) (ge b d) := by
  apply ms_inj; simp only [ms_ge]; exact add_add_add_comm ..

lemma gl_lit {a : ℕ} {b : Bool} : gl (lit a b) = ge (α:=ι) := by
  funext s t; cases s <;> cases t <;> rfl

lemma gl_top : gl top = ge (α:=ι) := by
  funext s t; cases s <;> cases t <;> rfl

lemma bot_none (s : Option (Tree ι bot)) : s = none := by
  cases s with
  | none => rfl
  | some s => exact Empty.elim s

lemma gl_conj : gl (conj A B) = ge (α:=Tree ι A × Tree ι B) := by
  funext s t; cases s <;> cases t <;> rfl

/-! ## The laws of addition -/

theorem gl_comm (s t : Option (Tree ι A)) : gl A s t = gl A t s := by
  induction A with
  | lit => rw [gl_lit]; exact ge_comm (α:=ι) s t
  | top => rw [gl_top]; exact ge_comm (α:=ι) s t
  | bot => rw [bot_none s,bot_none t]
  | conj A B => rw [gl_conj]; exact ge_comm (α:=Tree ι A × Tree ι B) s t
  | disj A B i j =>
    obtain ⟨a,b,rfl⟩ := dj_surj s
    obtain ⟨c,d,rfl⟩ := dj_surj t
    rw [gl_dj,gl_dj,i,j]

theorem gl_medial (a b c d : Option (Tree ι A)) :
    gl A (gl A a b) (gl A c d) = gl A (gl A a c) (gl A b d) := by
  induction A with
  | lit => rw [gl_lit]; exact ge_medial (α:=ι) a b c d
  | top => rw [gl_top]; exact ge_medial (α:=ι) a b c d
  | bot => rw [bot_none a,bot_none b,bot_none c,bot_none d]
  | conj A B => rw [gl_conj]; exact ge_medial (α:=Tree ι A × Tree ι B) a b c d
  | disj A B i j =>
    obtain ⟨a,a',rfl⟩ := dj_surj a
    obtain ⟨b,b',rfl⟩ := dj_surj b
    obtain ⟨c,c',rfl⟩ := dj_surj c
    obtain ⟨d,d',rfl⟩ := dj_surj d
    simp only [gl_dj,i a,j a']

theorem gl_refine {s t u v : Option (Tree ι A)} (h : gl A s t = gl A u v) :
    ∃ a b c d, s = gl A a b ∧ t = gl A c d ∧ u = gl A a c ∧ v = gl A b d := by
  induction A with
  | lit => rw [gl_lit] at h ⊢; exact refine_ge (α:=ι) h
  | top => rw [gl_top] at h ⊢; exact refine_ge (α:=ι) h
  | bot => exact ⟨none,none,none,none,bot_none _,bot_none _,bot_none _,bot_none _⟩
  | conj A B => rw [gl_conj] at h ⊢; exact refine_ge (α:=Tree ι A × Tree ι B) h
  | disj A B i j =>
    obtain ⟨s,s',rfl⟩ := dj_surj s
    obtain ⟨t,t',rfl⟩ := dj_surj t
    obtain ⟨u,u',rfl⟩ := dj_surj u
    obtain ⟨v,v',rfl⟩ := dj_surj v
    rw [gl_dj,gl_dj] at h
    obtain ⟨h,h'⟩ := dj_inj h
    obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := i h
    obtain ⟨a',b',c',d',rfl,rfl,rfl,rfl⟩ := j h'
    exact ⟨dj a a',dj b b',dj c c',dj d d',by simp only [gl_dj],by simp only [gl_dj],
      by simp only [gl_dj],by simp only [gl_dj]⟩

theorem add_medial (h₁ : AddCell a b x) (h₂ : AddCell c d y) (h : AddCell x y z)
    (k₁ : AddCell a c u) (k₂ : AddCell b d v) : AddCell u v z := by
  have t₁ := h₁.types; have t₂ := h₂.types; have t := h.types
  obtain ⟨A,hA⟩ : ∃ A, a.ty = A := ⟨_,rfl⟩
  obtain ⟨a',ea⟩ := cel_of' hA
  obtain ⟨b',eb⟩ := cel_of' (t₁.1.symm.trans hA)
  obtain ⟨c',ec⟩ := cel_of' (x:=c) (A:=A) (by rw [← t₂.2,← t.1,t₁.2,hA])
  obtain ⟨d',ed⟩ := cel_of' (x:=d) (A:=A) (by rw [← t₂.1,← t₂.2,← t.1,t₁.2,hA])
  subst ea eb ec ed
  obtain rfl := add_cel_iff.mp h₁
  obtain rfl := add_cel_iff.mp h₂
  obtain rfl := add_cel_iff.mp h
  obtain rfl := add_cel_iff.mp k₁
  obtain rfl := add_cel_iff.mp k₂
  rw [gl_medial]; exact add_cel

theorem add_refine (h : AddCell x y z) (k : AddCell u v z) :
    ∃ a b c d, AddCell a b x ∧ AddCell c d y ∧ AddCell a c u ∧ AddCell b d v := by
  obtain ⟨A,s,t,rfl,rfl,rfl⟩ := add_iff.mp h
  obtain ⟨B,s',t',rfl,rfl,e⟩ := add_iff.mp k
  obtain rfl : A = B := by simpa using congrArg Cell.ty e
  obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := gl_refine (cel_inj e)
  exact ⟨cel A a,cel A b,cel A c,cel A d,add_cel,add_cel,add_cel,add_cel⟩

lemma add_gap (h : AddCell x y (gap A)) : x = gap A ∧ y = gap A := by
  generalize e : gap A = z at h
  cases h with
  | left => subst e; exact ⟨rfl,rfl⟩
  | right => subst e; exact ⟨rfl,rfl⟩
  | plus => cases e

lemma par_gap (h : par x y = gap A) : ∃ B C, A = disj B C ∧ x = gap B ∧ y = gap C := by
  cases x <;> cases y <;> cases h; exact ⟨_,_,rfl,rfl,rfl⟩

theorem par_inj (h : par x y = par u v) : x = u ∧ y = v := by
  obtain ⟨s,ex⟩ := cel_of x
  obtain ⟨t,ey⟩ := cel_of y
  have e := congrArg Cell.ty h
  simp only [par_ty,disj.injEq] at e
  obtain ⟨s',eu⟩ := cel_of' e.1.symm
  obtain ⟨t',ev⟩ := cel_of' e.2.symm
  rw [ex,ey,eu,ev,par_cel,par_cel] at h
  obtain ⟨rfl,rfl⟩ := dj_inj (cel_inj h)
  exact ⟨ex.trans eu.symm,ey.trans ev.symm⟩

theorem par_add (h : AddCell x u a) (k : AddCell y v b) :
    AddCell (par x y) (par u v) (par a b) := by
  obtain ⟨A,s,t,rfl,rfl,rfl⟩ := add_iff.mp h
  obtain ⟨B,s',t',rfl,rfl,rfl⟩ := add_iff.mp k
  rw [par_cel,par_cel,par_cel,← gl_dj]; exact add_cel

/-- The summands of a disjunction are disjunctions. -/
theorem add_par (h : AddCell u v (par x y)) : ∃ a b c d, u = par a b ∧ v = par c d ∧
    AddCell a c x ∧ AddCell b d y := by
  obtain ⟨A,s,t,rfl,rfl,e⟩ := add_iff.mp h
  obtain ⟨C,hC⟩ : ∃ C, x.ty = C := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D, y.ty = D := ⟨_,rfl⟩
  obtain rfl : disj C D = A := by simpa [hC,hD] using congrArg Cell.ty e
  obtain ⟨p,ex⟩ := cel_of' hC
  obtain ⟨q,ey⟩ := cel_of' hD
  obtain ⟨a,b,rfl⟩ := dj_surj s
  obtain ⟨c,d,rfl⟩ := dj_surj t
  rw [ex,ey,par_cel,gl_dj] at e
  obtain ⟨rfl,rfl⟩ := dj_inj (cel_inj e)
  refine ⟨cel _ a,cel _ b,cel _ c,cel _ d,(par_cel ..).symm,(par_cel ..).symm,?_,?_⟩
  · rw [ex]; exact add_cel
  · rw [ey]; exact add_cel

/-! ## Slots that cannot be divided -/

/-- One summand is always empty. -/
def Solid (z : Cell ι) : Prop :=
  z.val ≠ none ∧ ∀ x y, AddCell x y z → (x = z ∧ y = gap z.ty) ∨ (x = gap z.ty ∧ y = z)

lemma solid_one {s t : Expansion α} {a : α} : s.plus t ≠ Expansion.one a := by
  intro e
  have h := congrArg (fun s => Multiset.card s.terms) e
  have := Multiset.card_pos.mpr s.nonempty
  have := Multiset.card_pos.mpr t.nonempty
  simp [Expansion.plus,Expansion.one] at h
  omega

lemma solid_atom (a : ℕ) (b : Bool) (i : ι) : Solid (hit (atom a b i)) := by
  refine ⟨by simp [Cell.val],fun x y h => ?_⟩
  generalize e : hit (atom a b i) = z at h
  cases h with
  | left => exact .inr ⟨rfl,rfl⟩
  | right => exact .inl ⟨rfl,rfl⟩
  | plus A s t =>
    obtain ⟨e',e⟩ := Sigma.mk.inj (hit.inj e)
    subst e'
    exact (solid_one (eq_of_heq e).symm).elim

lemma solid_truth (i : ι) : Solid (hit (truth i)) := by
  refine ⟨by simp [Cell.val],fun x y h => ?_⟩
  generalize e : hit (truth i) = z at h
  cases h with
  | left => exact .inr ⟨rfl,rfl⟩
  | right => exact .inl ⟨rfl,rfl⟩
  | plus A s t =>
    obtain ⟨e',e⟩ := Sigma.mk.inj (hit.inj e)
    subst e'
    exact (solid_one (eq_of_heq e).symm).elim

lemma solid_join (a b : Val ι) : Solid (hit (Perm.andVal a b)) := by
  refine ⟨by simp [Cell.val],fun x y h => ?_⟩
  generalize e : hit (Perm.andVal a b) = z at h
  cases h with
  | left => exact .inr ⟨rfl,rfl⟩
  | right => exact .inl ⟨rfl,rfl⟩
  | plus A s t =>
    obtain ⟨e',e⟩ := Sigma.mk.inj (hit.inj e)
    subst e'
    exact (solid_one (eq_of_heq e).symm).elim

/-! ## Renaming -/

variable {κ : Type}

lemma add_rename (f : ι → κ) (h : AddCell x y z) : AddCell (x.rename f) (y.rename f) (z.rename f) := by
  cases h with
  | left =>
    have k := AddCell.left (y.rename f)
    rwa [ty_rename] at k
  | right =>
    have k := AddCell.right (x.rename f)
    rwa [ty_rename] at k
  | plus A s t =>
    have key : ∀ (A : Formula) (s t : Tree ι A),
        Tree.rename f A (Atomic.glue A s t) = Atomic.glue A (Tree.rename f A s) (Tree.rename f A t) := by
      intro A
      induction A with
      | lit => intro s t; simp [Tree.rename,Atomic.glue,Expansion.map,Expansion.plus]; rfl
      | top => intro s t; simp [Tree.rename,Atomic.glue,Expansion.map,Expansion.plus]; rfl
      | bot => intro s; exact Empty.elim s
      | conj => intro s t; simp [Tree.rename,Atomic.glue,Expansion.map,Expansion.plus]; rfl
      | disj A B i j => intro s t; cases s <;> cases t <;> simp [Tree.rename,Atomic.glue,i,j] <;> rfl
    have k := AddCell.plus A (Tree.rename f A s) (Tree.rename f A t)
    rw [← key] at k
    exact k

lemma par_rename (f : ι → κ) (x y : Cell ι) : (par x y).rename f = par (x.rename f) (y.rename f) := by
  cases x <;> cases y <;> rfl

/-! ## Slices and balance -/

variable {K : Set ι}

lemma slice_ty (s : Slice K x y) : y.ty = x.ty := s.spec.1

lemma slice_gap (s : Slice K (gap A) y) : y = gap A := by
  generalize e : gap A = x at s
  induction s generalizing A with
  | gap => cases e; rfl
  | lit | one | tensor | drop => cases e
  | par _ _ i j =>
    obtain ⟨B,C,rfl,rfl,rfl⟩ := par_gap e.symm
    rw [i rfl,j rfl]
  | plus a b _ _ i j =>
    subst e
    obtain ⟨rfl,rfl⟩ := add_gap a
    rw [i rfl,j rfl] at b
    exact (add_unique b (by simpa [Cell.ty] using AddCell.left (gap A))).symm ▸ rfl

lemma slice_par (s : Slice K (par x y) z) : ∃ a b, z = par a b ∧ Slice K x a ∧ Slice K y b := by
  generalize e : par x y = w at s
  induction s generalizing x y with
  | gap A =>
    obtain ⟨B,C,rfl,rfl,rfl⟩ := par_gap e
    exact ⟨_,_,rfl,.gap B,.gap C⟩
  | lit | one => cases x <;> cases y <;> cases e
  | tensor | drop => cases x <;> cases y <;> cases e
  | par h k _ _ => obtain ⟨rfl,rfl⟩ := par_inj e; exact ⟨_,_,rfl,h,k⟩
  | plus h k _ _ i j =>
    subst e
    obtain ⟨a,b,c,d,rfl,rfl,p,q⟩ := add_par h
    obtain ⟨a',b',rfl,sa,sb⟩ := i rfl
    obtain ⟨c',d',rfl,sc,sd⟩ := j rfl
    obtain ⟨u,hu⟩ := AddCell.exists ((slice_ty sa).trans (p.types.1.trans (slice_ty sc).symm))
    obtain ⟨v,hv⟩ := AddCell.exists ((slice_ty sb).trans (q.types.1.trans (slice_ty sd).symm))
    exact ⟨u,v,add_unique k (par_add hu hv),.plus p hu sa sc,.plus q hv sb sd⟩

lemma slice_solid (hz : Solid z) (s : Slice K z u) (h : AddCell x y z) :
    ∃ a b, AddCell a b u ∧ Slice K x a ∧ Slice K y b := by
  have t := slice_ty s
  rcases hz.2 x y h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,_,t ▸ AddCell.right u,s,.gap _⟩
  · exact ⟨_,u,t ▸ AddCell.left u,.gap _,s⟩

/-- A slice of a sum is a sum of slices. -/
theorem slice_add (s : Slice K z u) (h : AddCell x y z) :
    ∃ a b, AddCell a b u ∧ Slice K x a ∧ Slice K y b := by
  induction s generalizing x y with
  | gap A =>
    obtain ⟨rfl,rfl⟩ := add_gap h
    exact ⟨_,_,h,.gap A,.gap A⟩
  | lit a b i => exact slice_solid (solid_atom a b i) (.lit a b i) h
  | one i => exact slice_solid (solid_truth i) (.one i) h
  | tensor p q => exact slice_solid (solid_join ..) (.tensor p q) h
  | drop p q => exact slice_solid (solid_join ..) (.drop p q) h
  | par p q i j =>
    obtain ⟨a,b,c,d,rfl,rfl,e,f⟩ := add_par h
    obtain ⟨a',c',e',sa,sc⟩ := i e
    obtain ⟨b',d',f',sb,sd⟩ := j f
    exact ⟨_,_,par_add e' f',.par sa sb,.par sc sd⟩
  | plus p q _ _ i j =>
    obtain ⟨a,b,c,d,h₁,h₂,k₁,k₂⟩ := add_refine p h
    obtain ⟨a',b',e,sa,sb⟩ := i h₁
    obtain ⟨c',d',f,sc,sd⟩ := j h₂
    obtain ⟨x',hx⟩ := AddCell.exists ((slice_ty sa).trans (k₁.types.1.trans (slice_ty sc).symm))
    obtain ⟨y',hy⟩ := AddCell.exists ((slice_ty sb).trans (k₂.types.1.trans (slice_ty sd).symm))
    exact ⟨x',y',add_medial e f q hx hy,.plus k₁ hx sa sc,.plus k₂ hy sb sd⟩

lemma need_glue (A : Formula) (s t : Tree ι A) :
    demands A (Atomic.glue A s t) = demands A s ∪ demands A t := by
  induction A with
  | lit => simp [demands]
  | top => simp [demands]
  | bot => exact Empty.elim s
  | conj A B _ _ =>
    ext p
    simp only [demands,Atomic.glue,Expansion.plus,Multiset.mem_add,Set.mem_ofPred_eq,Set.mem_union]
    constructor
    · rintro ⟨w,m|m,h⟩
      · exact .inl ⟨w,m,h⟩
      · exact .inr ⟨w,m,h⟩
    · rintro (⟨w,m,h⟩|⟨w,m,h⟩)
      · exact ⟨w,.inl m,h⟩
      · exact ⟨w,.inr m,h⟩
  | disj A B i j =>
    cases s <;> cases t <;> simp only [demands,Atomic.glue,i,j] <;> ext p <;>
      simp only [Set.mem_union] <;> tauto

lemma balanced_add (h : AddCell x y z) : Balanced K z ↔ Balanced K x ∧ Balanced K y := by
  cases h with
  | left => simp [Balanced,Cell.need]
  | right => simp [Balanced,Cell.need]
  | plus A s t =>
    simp only [Balanced,Cell.need,need_glue,Set.mem_union]
    exact ⟨fun h => ⟨fun p m => h p (.inl m),fun p m => h p (.inr m)⟩,
      fun h p m => m.elim (h.1 p) (h.2 p)⟩

lemma balanced_par : Balanced K (par x y) ↔ Balanced K x ∧ Balanced K y := by
  cases x <;> cases y <;>
    simp only [Balanced,par,Cell.need,left,right,both,demands,Set.mem_union,
      Set.mem_empty_iff_false,false_implies,implies_true,true_and,and_true]
  exact ⟨fun h => ⟨fun p m => h p (.inl m),fun p m => h p (.inr m)⟩,
    fun h p m => m.elim (h.1 p) (h.2 p)⟩

end PWS.LKStar.Units.Structural.Compound.Side
