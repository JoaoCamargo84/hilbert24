import ProofsWithoutSyntax.LKStarUnitDTrim
import ProofsWithoutSyntax.LKStarG6Trace

/-! Compare actual vertex isomorphisms with drawings on signed coordinates.
Rows include the original root address even when two formulas coincide. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (PT ASeq Addr)
open PWS.LKStar.Units.Structural.Weak (WPT WProves WGood)
open PWS.LKStar.Units.Image (Annals Site target target_here Signing Matches row
  JoinOK UnitOK Covers pairs singles shape UnitsOK)
open PWS.LKStar.Image (hit Test)
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable {ι κ : Type} {Γ Δ : ASeq} {X Y : Annals Γ} {t : PT} {p : WPT}
  {z : Addr} {A : Formula} {u v : Token ι} {s : Path}

open PWS.LKStar.Weak (Edge Record)
open PWS.LKStar.Image (ends rename_edge rename_tip)

variable {N : Weak.Drawing ι}

lemma matched_range {d : Signing X ι} (r : Matches d N) :
    u ∈ Set.range d.e ↔ ∃ z s, Record N u z s := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,_,(r.records _ _ _).mpr ⟨x,rfl,rfl,rfl⟩⟩
  rintro ⟨z,s,m⟩
  obtain ⟨x,e,_⟩ := (r.records _ _ _).mp m
  exact ⟨x,e⟩

theorem same_drawing {d : Signing X ι} {k : Signing Y ι}
    (r : Matches d N) (s : Matches k N) : X.toData.Iso Y.toData := by
  have eq (u) : u ∈ Set.range d.e ↔ u ∈ Set.range k.e :=
    (matched_range r).trans (matched_range s).symm
  choose f h using fun x : X.W => (eq _).mp (Set.mem_range_self (f := d.e) x)
  have inj : Function.Injective f := fun x y e =>
    d.e.injective ((h x).symm.trans ((congrArg k.e e).trans (h y)))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,e⟩ := (eq _).mpr (Set.mem_range_self (f := k.e) y)
    exact ⟨x,k.e.injective ((h x).trans e)⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,?_,?_,?_⟩
  · intro x y
    change X.W at x y
    change X.C.Adj x y ↔ Y.C.Adj (f x) (f y)
    rw [← k.adj,h,h,← s.edges,r.edges,d.adj]
  · intro x y
    change X.W at x y
    change X.colouring.r x y ↔ Y.colouring.r (f x) (f y)
    rw [k.colour,h,h,d.colour]
  intro x
  change X.W at x
  change Y.h (f x) = X.h x
  have m : k.rows (X.h x).z (k.e (f x)) (X.h x).path := by
    rw [h,← s.records,r.records]
    exact ⟨x,rfl,rfl,rfl⟩
  exact Site.unique ((k.row_iff _).mp m).1 ((k.row_iff _).mp m).2

lemma along_iso (i : X.toData.Iso Y.toData) {d : Signing Y ι} (m : Matches d N) :
    ∃ e : Signing X ι, Matches e N := by
  obtain ⟨f,a,c,b⟩ := i
  change X.W ≃ Y.W at f
  change ∀ x, Y.h (f x) = X.h x at b
  let e : Signing X ι :=
    { name := d.name
      e := f.toEmbedding.trans d.e
      live := fun u => by
        change u ∈ Set.range (d.e ∘ f) ↔ _
        rw [Set.range_comp,f.range_eq_univ,Set.image_univ,d.live]
      label := fun x => (congrArg Site.label (b x)).symm.trans (d.label _)
      colour := fun x y => (c x y).trans (d.colour _ _) }
  refine ⟨e,fun u z s => (m.records u z s).trans ?_,fun u v => (m.edges u v).trans ?_⟩
  · constructor
    · rintro ⟨y,h,r⟩
      obtain ⟨x,rfl⟩ := f.surjective y
      exact ⟨x,h,by simpa only [row,b] using r⟩
    rintro ⟨x,h,r⟩
    exact ⟨f x,h,by simpa only [row,b] using r⟩
  constructor
  · rintro ⟨x,y,h,r,p⟩
    obtain ⟨x,rfl⟩ := f.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    exact ⟨x,y,(a x y).mpr h,r,p⟩
  rintro ⟨x,y,h,r,p⟩
  exact ⟨f x,f y,(a x y).mp h,r,p⟩

variable [pol : Policy]

theorem matched_trace (h : WProves p Γ) (l : Weak.ClosedTrace p) (f : p.Wire ≃ ι) :
    ∃ d : Signing (Weak.traceProof h l) ι, Matches d (Weak.lax p f) := by
  let e := ends f
  let d : Signing (Weak.traceProof h l) ι :=
    { name := p.atom ∘ f.symm
      e := ⟨fun x => e x.val,fun _ _ b => Subtype.ext (e.injective b)⟩
      live := by
        intro u
        obtain ⟨u,rfl⟩ := e.surjective u
        change (∃ x : Weak.Vertex p, e x.val = e u) ↔ hasEnd (p.atom (f.symm (f u.1))) u.2
        rw [Equiv.symm_apply_apply]
        exact ⟨fun ⟨x,k⟩ => e.injective k ▸ x.property,fun w => ⟨⟨u,w⟩,rfl⟩⟩
      label := by
        intro x
        change Weak.Vertex p at x
        change (Weak.tip h x).label = unitLabel (p.atom ∘ f.symm) (e x.val)
        rw [Weak.tip_label]
        simp [unitLabel,e,ends]
      colour := fun _ _ => f.injective.eq_iff.symm }
  have eq (z) : Weak.lax p f z = (Weak.Ilax p z).map (Graph.rename f) :=
    Weak.lax_comp p id f z
  refine ⟨d,?_,?_⟩
  · intro u z s
    obtain ⟨u,rfl⟩ := e.surjective u
    rw [← rename_tip f eq]
    constructor
    · rintro ⟨g,k,m⟩
      obtain ⟨A,a⟩ := Weak.at_graph h.good k
      let x : Weak.Vertex p := ⟨u,Weak.live_I h.good a (mem_support.mpr ⟨s,m⟩)⟩
      exact ⟨x,rfl,(Weak.record_iff_tip h k x s).mp m⟩
    rintro ⟨x,k,m⟩
    change Weak.Vertex p at x
    obtain rfl := e.injective (show e x.val = e u from k)
    obtain ⟨g,n,b⟩ := Weak.tip_record h x
    change (Weak.tip h x).z = z ∧ (Weak.tip h x).path = s at m
    rw [← m.1,← m.2]
    exact ⟨_,n,b⟩
  intro u v
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨v,rfl⟩ := e.surjective v
  rw [← rename_edge f eq]
  constructor
  · rintro ⟨z,g,n,m⟩
    obtain ⟨A,a⟩ := Weak.at_graph h.good n
    obtain ⟨j,k⟩ := (Weak.typed_I h.good a).linked m
    let x : Weak.Vertex p := ⟨u,Weak.live_I h.good a j⟩
    let y : Weak.Vertex p := ⟨v,Weak.live_I h.good a k⟩
    exact ⟨x,y,(Weak.source_adj _ _ _).mpr ⟨z,g,n,m⟩,rfl,rfl⟩
  rintro ⟨x,y,b,k,n⟩
  change Weak.Vertex p at x y
  obtain rfl := e.injective (show e x.val = e u from k)
  obtain rfl := e.injective (show e y.val = e v from n)
  exact (Weak.source_adj h.good x y).mp b

end PWS.LKStar.Units.Structural.Image
