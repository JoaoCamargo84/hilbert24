import ProofsWithoutSyntax.LKStarCutNice

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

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
    exact Weak.target_here.trans Weak.target_here.symm
  · exact iff_of_false (fun h => e (by cases h; rfl)) (fun h => e (by cases h; rfl))

lemma put_neighbour {Γ : ASeq} {u : Site Γ} {v : Site Ω}
    {m : Ω u.z = some u.A} (e : (target Ω).Adj (put u m) v) :
    ∃ (w : Site Γ) (n : Ω w.z = some w.A), v = put w n := by
  obtain ⟨x,A,a,i⟩ := u
  unfold put at e
  cases e with
  | @here _ _ _ _ t _ => exact ⟨⟨x,A,a,t⟩,m,rfl⟩

lemma Fits.live (h : Fits L Ω) {u : L.T} (n : ¬ L.atRoot u) :
    Ω (L.tip u).z = some (L.tip u).A :=
  (h n (Option.ne_none_iff_exists'.mpr ⟨_,(L.tip u).live⟩)).trans (L.tip u).live

lemma Fits.lift (h : Fits L Ω) {u : L.T} (n : ¬ L.atRoot u) {v : Site Ω}
    (e : (target Ω).Adj (put (L.tip u) (h.live n)) v) :
    ∃ (w : L.T) (k : ¬ L.atRoot w), L.g.Adj u w ∧
      ¬ (target Ω).Adj (put (L.tip w) (h.live k)) v := by
  obtain ⟨p,a,rfl⟩ := put_neighbour e
  obtain ⟨y,b,c⟩ := L.X.isSkewFibration.2 (L.d.e u) p ((put_adj _ _).mp e)
  obtain ⟨w,rfl⟩ := L.d.e.surjective y
  have k : ¬ L.atRoot w := fun z => Port.isolated z (show L.g.Adj w u from b.symm)
  exact ⟨w,k,b,fun t => c ((put_adj _ _).mp t)⟩

variable (h : Frame L R Ω)

def belongs (L R : Port) : Origin L R → Site Ω → Prop
  | .inl u, p => ∃ m, p = put (L.tip u) m
  | .inr (_,v), p => ∃ m, p = put (R.tip v) m

include h in
lemma tip_exists (w : Ends L R) : ∃ p : Site Ω, belongs L R (proj L R w) p := by
  cases e : proj L R w with
  | inl u => exact ⟨_,Fits.live h.left (proj_left h e),rfl⟩
  | inr q => exact ⟨_,Fits.live h.right (proj_right e).1,rfl⟩

def Frame.tip (h : Frame L R Ω) (w : Ends L R) : Site Ω := (tip_exists h w).choose

lemma Frame.left_tip (h : Frame L R Ω) {w : Ends L R} {u : L.T}
    (e : proj L R w = .inl u) : h.tip w = put (L.tip u) (Fits.live h.left (proj_left h e)) := by
  have a : belongs L R (proj L R w) (h.tip w) := (tip_exists h w).choose_spec
  rw [e] at a
  exact a.choose_spec

lemma Frame.right_tip (h : Frame L R Ω) {w : Ends L R} {i : L.Hit} {v : R.T}
    (e : proj L R w = .inr (i,v)) : h.tip w = put (R.tip v) (Fits.live h.right (proj_right e).1) := by
  have a : belongs L R (proj L R w) (h.tip w) := (tip_exists h w).choose_spec
  rw [e] at a
  exact a.choose_spec

lemma Frame.hom (h : Frame L R Ω) : IsHom (graphOf L R) (target Ω) h.tip := by
  intro u v a
  rw [adj_def] at a
  cases e : proj L R u <;> cases d : proj L R v <;> rw [e,d] at a
  · rw [h.left_tip e,h.left_tip d,put_adj]
    exact L.d.hom a
  · exact False.elim a
  · exact False.elim a
  · rw [h.right_tip e,h.right_tip d,put_adj]
    exact R.d.hom a.2

lemma Frame.skew (h : Frame L R Ω) (ok : Allowed L R) :
    IsSkewFibration (graphOf L R) (target Ω) h.tip := by
  refine ⟨h.hom,?_⟩
  intro u v a
  cases e : proj L R u with
  | inl p =>
    rw [h.left_tip e] at a
    obtain ⟨w,n,b,c⟩ := Fits.lift h.left (proj_left h e) a
    obtain ⟨t,d⟩ := lift_left h ok n
    exact ⟨t,by rw [adj_def,e,d]; exact b,by rw [h.left_tip d]; exact c⟩
  | inr q =>
    rcases q with ⟨i,p⟩
    rw [h.right_tip e] at a
    obtain ⟨w,n,b,c⟩ := Fits.lift h.right (proj_right e).1 a
    have d := proj_cp i n
    exact ⟨cp i w,by rw [adj_def,e,d]; exact ⟨rfl,b⟩,by rw [h.right_tip d]; exact c⟩

def name (L R : Port) : Wires L R → ℕ
  | .inl i => L.d.name i.val
  | .inr (_,j) => R.d.name j

lemma Frame.label (h : Frame L R Ω) (w : Ends L R) :
    (h.tip w).label = litLabel (name L R) w := by
  rcases w with ⟨i|⟨i,j⟩,b⟩
  · erw [h.left_tip (proj_old i b)]
    exact L.d.label _
  by_cases p : R.atRoot (j,b)
  · erw [h.left_tip (proj_hit (R:=R) i p)]
    change (L.tip (i.val,b)).label = if b then .neg (R.d.name j) else .pos (R.d.name j)
    have v : L.d.name i.val = R.d.name j :=
      (Port.root_info (P:=L) (u:=(i.val,L.s)) i.property).1.trans
        (h.atom.trans (Port.root_info p).1.symm)
    have a : (L.tip (i.val,b)).label = litLabel L.d.name (i.val,b) := L.d.label _
    simp only [a,litLabel,v]
  erw [h.right_tip (proj_cp i p)]
  exact R.d.label _

/-- Oriented atomic cut on arbitrary proofs, independent of proof syntax. -/
def compose (h : Frame L R Ω) (ok : Allowed L R) : Annals Ω where
  W := Ends L R
  C := graphOf L R
  colouring := wireColour _
  h := h.tip
  isCograph := isCograph_iff.mpr ⟨nonempty_ends L R,p4free L R⟩
  isColouring := proper L R
  isNice := nice L R
  isSkewFibration := h.skew ok
  axiomatic := by
    intro w
    rw [wire_class]
    refine Or.inr ⟨_,_,by simp,rfl,name L R w.1,Or.inl ?_⟩
    rw [h.label,h.label]
    exact ⟨rfl,rfl⟩

def signOut (h : Frame L R Ω) (ok : Allowed L R) :
    Signing (compose h ok) (Wires L R) where
  e := Equiv.refl _
  name := name L R
  label := h.label
  colour := fun _ _ => Iff.rfl

end PWS.LKStar.Atomic
