import ProofsWithoutSyntax.LKStarUnitECutNice

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

open PWS.LKStar.Units.Image Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Names and vertices of the composition

A copied colour keeps its variable. A copied or retained singleton has
no variable, so its second coordinate is not a vertex. -/

def name (L R : Port) : Wires L R → Option ℕ
  | .inl i => L.d.name i.val
  | .inr (_,j) => R.d.name j

/-- The vertices of the composition. -/
abbrev Verts (L R : Port) := Units.Ends (name L R)
abbrev Lives (L R : Port) (w : Ends L R) : Prop := hasEnd (name L R w.1) w.2 = true

def LiveAt : Origin L R → Prop
  | .inl u => L.Live u
  | .inr (_,v) => R.Live v

/-- Projection never confuses a vertex with a missing coordinate. -/
lemma live_proj (w : Ends L R) : Lives L R w ↔ LiveAt (proj L R w) := by
  rcases w with ⟨i|⟨i,j⟩,b⟩
  · rfl
  change R.Live (j,b) ↔ LiveAt (proj L R (cp i (j,b)))
  by_cases m : R.atRoot (j,b)
  · rw [proj_hit i m]
    exact iff_of_true m.1 (Port.hit_live i b)
  · rw [proj_cp i m]; rfl

lemma live_left {w : Ends L R} {u : L.T} (e : proj L R w = .inl u) :
    Lives L R w ↔ L.Live u := by rw [live_proj,e]; rfl

lemma live_right {w : Ends L R} {i : L.Hit} {v : R.T} (e : proj L R w = .inr (i,v)) :
    Lives L R w ↔ R.Live v := by rw [live_proj,e]; rfl

lemma adj_live {u v : Ends L R} (a : (graphOf L R).Adj u v) : Lives L R u := by
  rw [adj_def] at a
  cases e : proj L R u <;> cases d : proj L R v <;> rw [e,d] at a
  · exact (live_left e).mpr (L.d.adj_live a)
  · exact False.elim a
  · exact False.elim a
  · exact (live_right e).mpr (R.d.adj_live a.2)

/-! ## Preserving the fixed target and lifting its neighbours -/

def Fits (L : Port) (Ω : ASeq) :=
  ∀ {z}, z ≠ L.x → L.Γ z ≠ none → Ω z = L.Γ z

def put {Γ : ASeq} (u : Site Γ) (m : Ω u.z = some u.A) : Site Ω :=
  ⟨u.z,u.A,m,u.v⟩

lemma put_adj {Γ : ASeq} {u v : Site Γ} (m : Ω u.z = some u.A)
    (n : Ω v.z = some v.A) :
    (target Ω).Adj (put u m) (put v n) ↔ (target Γ).Adj u v := by
  obtain ⟨x,A,a,i⟩ := u
  obtain ⟨y,B,b,j⟩ := v
  change Ω x = some A at m
  change Ω y = some B at n
  by_cases e : x = y
  · subst y
    cases Option.some.inj (a.symm.trans b)
    exact target_here.trans target_here.symm
  · exact iff_of_false (fun h => e (by cases h; rfl)) (fun h => e (by cases h; rfl))

lemma put_neighbour {Γ : ASeq} {u : Site Γ} {v : Site Ω}
    {m : Ω u.z = some u.A} (e : (target Ω).Adj (put u m) v) :
    ∃ (w : Site Γ) (n : Ω w.z = some w.A), v = put w n := by
  obtain ⟨x,A,a,i⟩ := u
  unfold put at e
  cases e with
  | @here _ _ _ _ t _ => exact ⟨⟨x,A,a,t⟩,m,rfl⟩

lemma out_site {u : L.T} (l : L.Live u) (n : ¬ L.atRoot u) : (L.tip ⟨u,l⟩).z ≠ L.x :=
  fun e => n ⟨l,e⟩

lemma Fits.live (h : Fits L Ω) {u : L.T} (l : L.Live u) (n : ¬ L.atRoot u) :
    Ω (L.tip ⟨u,l⟩).z = some (L.tip ⟨u,l⟩).A :=
  (h (out_site l n) (Option.ne_none_iff_exists'.mpr ⟨_,(L.tip ⟨u,l⟩).live⟩)).trans
    (L.tip ⟨u,l⟩).live

lemma Fits.lift (h : Fits L Ω) {u : L.T} (l : L.Live u) (n : ¬ L.atRoot u) {v : Site Ω}
    (e : (target Ω).Adj (put (L.tip ⟨u,l⟩) (h.live l n)) v) :
    ∃ (w : L.T) (d : L.Live w) (k : ¬ L.atRoot w), L.g.Adj u w ∧
      ¬ (target Ω).Adj (put (L.tip ⟨w,d⟩) (h.live d k)) v := by
  obtain ⟨p,a,rfl⟩ := put_neighbour e
  obtain ⟨y,b,c⟩ := L.X.isSkewFibration.2 (L.d.vertex.symm ⟨u,l⟩) p ((put_adj _ _).mp e)
  have r : L.g.Adj u (L.d.e y) := by
    rw [← show L.d.e (L.d.vertex.symm ⟨u,l⟩) = u from L.d.e_symm ⟨u,l⟩]
    exact (L.d.adj _ _).mpr b
  have d : L.Live (L.d.e y) := L.d.adj_live r.symm
  have k : ¬ L.atRoot (L.d.e y) := fun z => Port.isolated z r.symm
  refine ⟨_,d,k,r,fun t => c ?_⟩
  have g := (put_adj _ _).mp t
  rwa [show L.tip ⟨L.d.e y,d⟩ = L.X.h y from L.d.tip_vertex y] at g

variable (h : Frame L R Ω)

def belongs (L R : Port) : Origin L R → Site Ω → Prop
  | .inl u, p => ∃ l m, p = put (L.tip ⟨u,l⟩) m
  | .inr (_,v), p => ∃ l m, p = put (R.tip ⟨v,l⟩) m

include h in
lemma tip_exists (w : Verts L R) : ∃ p : Site Ω, belongs L R (proj L R w.val) p := by
  cases e : proj L R w.val with
  | inl u => exact ⟨_,(live_left e).mp w.property,Fits.live h.left _ (proj_left h e),rfl⟩
  | inr q => exact ⟨_,(live_right e).mp w.property,Fits.live h.right _ (proj_right e).1,rfl⟩

/-- The site of each vertex, at the original root and leaf. -/
def Frame.tip (h : Frame L R Ω) (w : Verts L R) : Site Ω := (tip_exists h w).choose

lemma Frame.left_tip (h : Frame L R Ω) {w : Verts L R} {u : L.T}
    (e : proj L R w.val = .inl u) (l : L.Live u) :
    h.tip w = put (L.tip ⟨u,l⟩) (Fits.live h.left l (proj_left h e)) := by
  have a : belongs L R (proj L R w.val) (h.tip w) := (tip_exists h w).choose_spec
  rw [e] at a
  exact a.choose_spec.choose_spec

lemma Frame.right_tip (h : Frame L R Ω) {w : Verts L R} {i : L.Hit} {v : R.T}
    (e : proj L R w.val = .inr (i,v)) (l : R.Live v) :
    h.tip w = put (R.tip ⟨v,l⟩) (Fits.live h.right l (proj_right e).1) := by
  have a : belongs L R (proj L R w.val) (h.tip w) := (tip_exists h w).choose_spec
  rw [e] at a
  exact a.choose_spec.choose_spec

/-- The adjacency on vertices only. -/
abbrev graphAt (L R : Port) : SimpleGraph (Verts L R) := living (name L R) (graphOf L R)

lemma Frame.hom (h : Frame L R Ω) : IsHom (graphAt L R) (target Ω) h.tip := by
  intro u v a
  have k := a
  change (graphOf L R).Adj u.val v.val at a
  rw [adj_def] at a
  cases e : proj L R u.val <;> cases d : proj L R v.val <;> rw [e,d] at a
  · rw [h.left_tip e (L.d.adj_live a),h.left_tip d (L.d.adj_live a.symm),put_adj]
    exact L.d.hom_tip a
  · exact False.elim a
  · exact False.elim a
  · rw [h.right_tip e (R.d.adj_live a.2),h.right_tip d (R.d.adj_live a.2.symm),put_adj]
    exact R.d.hom_tip a.2

lemma Frame.skew (h : Frame L R Ω) (ok : Allowed L R) :
    IsSkewFibration (graphAt L R) (target Ω) h.tip := by
  refine ⟨h.hom,?_⟩
  intro u v a
  cases e : proj L R u.val with
  | inl p =>
    have l : L.Live p := (live_left e).mp u.property
    rw [h.left_tip e l] at a
    obtain ⟨w,g,n,b,c⟩ := Fits.lift h.left l (proj_left h e) a
    obtain ⟨t,d⟩ := lift_left h ok n
    exact ⟨⟨t,(live_left d).mpr g⟩,
      show (graphOf L R).Adj u.val t by rw [adj_def,e,d]; exact b,
      by rw [h.left_tip d g]; exact c⟩
  | inr q =>
    rcases q with ⟨i,p⟩
    have l : R.Live p := (live_right e).mp u.property
    rw [h.right_tip e l] at a
    obtain ⟨w,g,n,b,c⟩ := Fits.lift h.right l (proj_right e).1 a
    have d := proj_cp i n
    exact ⟨⟨cp i w,(live_right d).mpr g⟩,
      show (graphOf L R).Adj u.val (cp i w) by rw [adj_def,e,d]; exact ⟨rfl,b⟩,
      by rw [h.right_tip d g]; exact c⟩

lemma Frame.label (h : Frame L R Ω) (w : Verts L R) :
    (h.tip w).label = unitLabel (name L R) w.val := by
  obtain ⟨⟨i|⟨i,j⟩,b⟩,l⟩ := w
  · erw [h.left_tip (w:=⟨old i b,l⟩) (proj_old i b) l]
    exact L.d.tip_label ⟨(i.val,b),l⟩
  by_cases p : R.atRoot (j,b)
  · erw [h.left_tip (w:=⟨cp i (j,b),l⟩) (proj_hit (R:=R) i p) (Port.hit_live i b)]
    have a := L.d.tip_label ⟨(i.val,b),Port.hit_live i b⟩
    refine Eq.trans a ?_
    have v : L.d.name i.val = R.d.name j := by
      rw [Port.hit_name i,(Port.root_info p).1,h.atom]
    change unitLabel L.d.name (i.val,b) = unitLabel (name L R) (.inr (i,j),b)
    simp only [unitLabel,name,v]
  erw [h.right_tip (w:=⟨cp i (j,b),l⟩) (proj_cp i p) l]
  exact R.d.tip_label ⟨(j,b),l⟩

lemma wires_nonempty (L R : Port) : Nonempty (Wires L R) := (nonempty_ends L R).map Prod.fst

lemma nice_ends (L R : Port) :
    LKStar.Weak.NiceGraph (graphOf L R) (LKStar.wireColour (Wires L R)) :=
  ⟨isCograph_iff.mpr ⟨nonempty_ends L R,p4free L R⟩,proper L R,nice L R⟩

/-- Oriented literal cut on arbitrary proofs, independent of proof syntax. -/
def compose (h : Frame L R Ω) (ok : Allowed L R) : Annals Ω where
  W := Verts L R
  C := graphAt L R
  colouring := Units.wireColour (name L R)
  h := h.tip
  isCograph := (nice_living (wires_nonempty L R) (nice_ends L R)).1
  isColouring := (nice_living (wires_nonempty L R) (nice_ends L R)).2.1
  isNice := (nice_living (wires_nonempty L R) (nice_ends L R)).2.2
  isSkewFibration := h.skew ok
  axiomatic := by
    intro w
    cases e : name L R w.val.1 with
    | none =>
      refine Or.inl ⟨_,singleton_class w e,?_⟩
      rw [h.label]; simp [unitLabel,first,e]
    | some a =>
      refine Or.inr ⟨_,_,fun d => Bool.false_ne_true (congrArg (fun t : Verts L R => t.val.2) d),
        pair_class w e,a,Or.inl ?_⟩
      rw [h.label,h.label]
      simp [unitLabel,first,second,e]

/-- The canonical signed coordinates of the composition. -/
def signOut (h : Frame L R Ω) (ok : Allowed L R) :
    Signing (compose h ok) (Wires L R) where
  e := ⟨Subtype.val,Subtype.val_injective⟩
  name := name L R
  live := fun u => ⟨by rintro ⟨x,rfl⟩; exact x.property,fun m => ⟨⟨u,m⟩,rfl⟩⟩
  label := h.label
  colour := fun _ _ => Iff.rfl

lemma signOut_graph (h : Frame L R Ω) (ok : Allowed L R) (u v : Ends L R) :
    (signOut h ok).C.Adj u v ↔ (graphOf L R).Adj u v := by
  constructor
  · rintro ⟨x,y,a,rfl,rfl⟩; exact a
  · exact fun a => ⟨⟨u,adj_live a⟩,⟨v,adj_live a.symm⟩,a,rfl,rfl⟩

/-- A copied or retained singleton is one vertex with a colour of its own. -/
theorem compose_singleton (h : Frame L R Ω) (ok : Allowed L R) (w : Verts L R)
    (e : name L R w.val.1 = none) :
    w.val.2 = false ∧ (h.tip w).label = .one ∧
      colourClass (compose h ok).colouring w = {w} := by
  have s : w.val.2 = false := by
    have l := w.property
    cases b : w.val.2 <;> simp [hasEnd,e,b] at l ⊢
  refine ⟨s,by rw [h.label]; simp [unitLabel,e],?_⟩
  have k : first (name L R) w.val.1 = w := Subtype.ext (Prod.ext rfl s.symm)
  exact (singleton_class w e).trans (congrArg (fun t => ({t} : Set (Verts L R))) k)

end PWS.LKStar.Units.Structural.Atomic
