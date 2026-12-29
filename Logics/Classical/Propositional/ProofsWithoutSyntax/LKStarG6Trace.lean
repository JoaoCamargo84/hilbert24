import ProofsWithoutSyntax.LKStarG6Core

namespace PWS.LKStar.Image

open PWS.LKStar.Formula Graph
open Perm (Addr ASeq NetAt Val PT)
open Weak (Site FG Edge Record)

variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

open Weak (WPT WProves WGood)
variable {t : PT} {p : WPT} {X Y : Annals Γ}

/-- Recover the exact induced graph over a live root of a weak proof. -/
lemma weak_piece (hp : WProves p Γ) {g : Graph p.Wire} (a : Weak.Ilax p z = some g) :
    Represents (Weak.source hp.good) (row (Weak.tip hp) z) g := by
  have d := (Weak.distinct_lax hp.1 Function.injective_id).nodup z
  change (Weak.endsAt (Weak.Ilax p) z).Nodup at d
  rw [Weak.endsAt_of_some a] at d
  have r := Weak.record_iff_tip hp a
  refine ⟨funext fun x => funext fun s => propext (r x s),d,?_⟩
  intro u v m n
  obtain ⟨s,k⟩ := mem_support.mp m
  obtain ⟨t,l⟩ := mem_support.mp n
  rw [Weak.source_adj]
  refine ⟨fun e => ⟨_,_,a,e⟩,?_⟩
  rintro ⟨y,b,w,e|e⟩
  · have eq := (Weak.arc hp w e).1.symm.trans ((r _ _).mp k).1
    subst y
    obtain rfl := Option.some.inj (a.symm.trans w)
    exact .inl e
  · have eq := (Weak.arc hp w e).1.symm.trans ((r _ _).mp l).1
    subst y
    obtain rfl := Option.some.inj (a.symm.trans w)
    exact .inr e

lemma piece_at_core (hp : WProves p Γ) {a : Val (Weak.gc p).Wire}
    (m : coreNet p z = some a) :
    Represents (Weak.source hp.gc.good) (row (Weak.tip hp.gc) z) (graph a) := by
  apply weak_piece hp.gc
  rw [collected_drawing hp,Weak.pad_of_some (core_types hp m),Perm.E,m]
  rfl

theorem core_decode (hp : WProves p Γ) :
    Decodes (Weak.source hp.gc.good) (Weak.tip hp.gc) (coreNet p) := by
  refine ⟨?_,fun _ _ => core_types hp,fun _ _ => piece_at_core hp⟩
  intro z
  constructor
  · intro e
    obtain ⟨a,m⟩ := Option.ne_none_iff_exists'.mp e
    obtain ⟨x,h⟩ := extract_nonempty a.1 a.2
    exact ⟨x,hit_row.mp ((piece_at_core hp m).mem.mp h)⟩
  · rintro ⟨u,rfl⟩ e
    obtain ⟨g,n,k⟩ := Weak.tip_record hp.gc u
    rw [collected_drawing hp,Weak.pad_of_some (Weak.tip hp.gc u).live,Perm.E,e] at n
    obtain rfl := Option.some.inj n
    exact Multiset.notMem_zero _ k

theorem weak_test (hp : WProves p Γ) : JoinOK (Weak.toCombinatorialProof hp) :=
  fun _ _ m => (core_decode hp).test m

variable {κ : Type}

def ends (e : ι ≃ κ) : Token ι ≃ Token κ := Equiv.prodCongr e (Equiv.refl _)

lemma reindex_mem {f : V → W} (i : Function.Injective f) {l : Multiset V} {x : V} :
    f x ∈ l.map f ↔ x ∈ l := by
  rw [Multiset.mem_map]
  exact ⟨fun ⟨y,a,b⟩ => i b ▸ a,fun m => ⟨_,m,rfl⟩⟩

lemma rename_link (e : ι ≃ κ) (g : Graph ι) :
    (g.rename e).Linked (ends e u) (ends e v) ↔ g.Linked u v :=
  or_congr (reindex_mem ((ends e).injective.prodMap (ends e).injective) (l := g.edges) (x := (u,v)))
    (reindex_mem ((ends e).injective.prodMap (ends e).injective) (l := g.edges) (x := (v,u)))

lemma rename_record (e : ι ≃ κ) (g : Graph ι) :
    (ends e u,s) ∈ (g.rename e).vertices ↔ (u,s) ∈ g.vertices :=
  reindex_mem ((ends e).injective.prodMap Function.injective_id) (l := g.vertices) (x := (u,s))

lemma rename_edge {L : Weak.Drawing ι} {M : Weak.Drawing κ} (e : ι ≃ κ)
    (h : ∀ z, M z = (L z).map (Graph.rename e)) :
    Edge L u v ↔ Edge M (ends e u) (ends e v) := by
  constructor
  · rintro ⟨z,g,a,b⟩
    exact ⟨z,_,by rw [h,a]; rfl,(rename_link e g).mpr b⟩
  · rintro ⟨z,g,a,b⟩
    rw [h] at a
    obtain ⟨l,m,rfl⟩ := Option.map_eq_some_iff.mp a
    exact ⟨z,l,m,(rename_link e l).mp b⟩

lemma rename_tip {L : Weak.Drawing ι} {M : Weak.Drawing κ} (e : ι ≃ κ)
    (h : ∀ z, M z = (L z).map (Graph.rename e)) :
    Record L u z s ↔ Record M (ends e u) z s := by
  constructor
  · rintro ⟨g,a,b⟩
    exact ⟨_,by rw [h,a]; rfl,(rename_record e g).mpr b⟩
  · rintro ⟨g,a,b⟩
    rw [h] at a
    obtain ⟨l,m,rfl⟩ := Option.map_eq_some_iff.mp a
    exact ⟨l,m,(rename_record e l).mp b⟩

/-- Read the Annals data of the padded proof directly from any bijective
labelling of its strong core. -/
theorem trace_core (hp : WProves p Γ) (k : Weak.core p = t) (f : t.Wire ≃ ι) :
    ∃ e : Token ι ≃ (Weak.toCombinatorialProof hp).W,
      (∀ u v, Edge (Perm.direct t f) u v ↔ (Weak.toCombinatorialProof hp).C.Adj (e u) (e v)) ∧
      (∀ u v, u.1 = v.1 ↔ (Weak.toCombinatorialProof hp).colouring.r (e u) (e v)) ∧
      (∀ u z s, Record (Perm.direct t f) u z s ↔ row (Weak.toCombinatorialProof hp).h z (e u) s) := by
  subst t
  let j := f.symm.trans (Weak.gcWire p).symm
  have m (z) : Perm.E (coreNet p) z = (Perm.direct (Weak.core p) f z).map (Graph.rename j) := by
    have eq : j ∘ f = (Weak.gcWire p).symm := by funext u; simp [j]
    rw [← Weak.direct_comp,eq,Perm.direct_eq_E (Weak.core_proves hp.good).1]
    rfl
  have d := core_decode hp
  refine ⟨ends j,fun _ _ => (rename_edge j m).trans
    (d.edge (Weak.source_skew hp.gc (Weak.closed_gc hp.good)).1),?_,
    fun _ _ _ => (rename_tip j m).trans d.record⟩
  exact fun u v => (j.injective.eq_iff (a := u.1) (b := v.1)).symm

noncomputable def strongProof (h : Perm.Proves t Γ) : Annals Γ :=
  Weak.toCombinatorialProof (strong_proves h)

theorem strong_data (h : Perm.Proves t Γ) :
    ∃ e : Token t.Wire ≃ (strongProof h).W,
      (∀ u v, Edge (Perm.I t) u v ↔ (strongProof h).C.Adj (e u) (e v)) ∧
      (∀ u v, u.1 = v.1 ↔ (strongProof h).colouring.r (e u) (e v)) ∧
      (∀ u z s, Record (Perm.I t) u z s ↔ row (strongProof h).h z (e u) s) :=
  trace_core (strong_proves h) (core_strong h.1) (Equiv.refl _)

end PWS.LKStar.Image
