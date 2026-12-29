import ProofsWithoutSyntax.LKStarUnitImageSlots

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Perm (Addr ASeq NetAt Val PT)
open Weak (Edge Record)
open PWS.LKStar.Image (ends rename_record rename_link)

variable {V W ι : Type} {Γ : ASeq} {A : Formula} {z : Addr}
  {G : SimpleGraph (Token ι)} {N : NetAt ι} {name : ι → Option ℕ} {a : Val ι}
  {h : Token ι → Site Γ} {u v : Token ι} {s : Path}

variable {Δ : Seq} {zs : List Addr}

def drawingAt (zs : List Addr) (g : CP ι Δ) : Weak.Drawing ι :=
  Perm.forestAt (fun _ g => g) Δ zs g

lemma drawing_cons (g : CP ι (A :: Δ)) (z w : Addr) :
    drawingAt (z :: zs) g w = if w = z then some g.1 else drawingAt zs g.2 w := rfl

lemma flat_edge (l : zs.length = Δ.length) (d : zs.Nodup) (g : CP ι Δ) :
    (flatten g).Linked u v ↔ Edge (drawingAt zs g) u v := by
  induction Δ generalizing zs with
  | nil => simp [flatten,Linked,Graph.empty,Edge,drawingAt,Perm.forestAt]
  | cons A Δ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at l
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have len : zs.length = Δ.length := by simpa using l
    have split : (flatten g).Linked u v ↔ g.1.Linked u v ∨ (flatten g.2).Linked u v := by
      simp only [flatten,Linked,fork,Bool.false_eq_true,↓reduceIte,add_zero,Multiset.mem_add]
      tauto
    rw [split,ih len d]
    constructor
    · rintro (e|⟨w,b,r,k⟩)
      · exact ⟨z,_,by simp [drawing_cons],e⟩
      · have ne : w ≠ z := by
          rintro rfl
          have a : drawingAt zs g.2 w = none := Perm.forestAt_none _ len _ n
          simp [a] at r
        exact ⟨w,b,by rw [drawing_cons,ite_eq_right ne]; exact r,k⟩
    · rintro ⟨w,b,m,k⟩
      rw [drawing_cons] at m
      split at m
      · obtain rfl := Option.some.inj m
        exact .inl k
      · exact .inr ⟨_,_,m,k⟩

lemma flat_record (l : zs.length = Δ.length) (d : zs.Nodup) (g : CP ι Δ)
    (x : (seqGraph Δ).V) (r : (u,seqPath Δ x) ∈ (flatten g).vertices) :
    Record (drawingAt zs g) u (locate Δ zs x).z (locate Δ zs x).path := by
  induction Δ generalizing zs with
  | nil => exact Empty.elim x
  | cons A Δ ih =>
    obtain _ | ⟨z,zs⟩ := zs
    · simp at l
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have len : zs.length = Δ.length := by simpa using l
    rcases x with a|x
    · refine ⟨g.1,?_,Graph.left_record.mp r⟩
      change drawingAt (z :: zs) g z = _
      simp [drawing_cons]
    · obtain ⟨b,h,k⟩ := ih len d g.2 x (Graph.right_record.mp r)
      have ne : (locate Δ zs x).z ≠ z := fun e => n (e ▸ locate_mem len x)
      refine ⟨b,?_,k⟩
      change drawingAt (z :: zs) g (locate Δ zs x).z = _
      rw [drawing_cons,ite_eq_right ne]
      exact h

lemma erase_proves (p : Deriv Δ) : Perm.Proves (Perm.erase p) (listTarget Δ) := by
  have h := Perm.proves_erase p
  rw [slot_forest] at h
  exact h

/-- Conversely every addressed record comes from one flattened record.
Its path identifies the slot even when two formulas are equal. -/
lemma flat_back (l : zs.length = Δ.length) (g : CP ι Δ)
    (r : Record (drawingAt zs g) u z s) :
    ∃ t, (u,t) ∈ (flatten g).vertices ∧ ∀ x, seqPath Δ x = t →
      (locate Δ zs x).z = z ∧ (locate Δ zs x).path = s := by
  induction Δ generalizing zs with
  | nil => simp [Record,drawingAt,Perm.forestAt] at r
  | cons A Δ ih =>
    obtain _ | ⟨w,zs⟩ := zs
    · simp at l
    obtain ⟨b,h,k⟩ := r
    rw [drawing_cons] at h
    split at h
    · subst w
      obtain rfl := Option.some.inj h
      refine ⟨false :: s,Graph.left_record.mpr k,?_⟩
      rintro (x|x) e
      · exact ⟨rfl,(List.cons.inj e).2⟩
      · cases e
    · obtain ⟨t,m,a⟩ := ih (by simpa using l) g.2 ⟨_,h,k⟩
      refine ⟨true :: t,Graph.right_record.mpr m,?_⟩
      rintro (x|x) e
      · cases e
      · exact a x (List.cons.inj e).2

def placed (p : Deriv Δ) (f : p.Wire → ι) :=
  drawingAt (Perm.roots Δ.length) (direct p f)

lemma erase_direct (p : Deriv Δ) (f : p.Wire → ι) :
    Perm.direct (Perm.erase p) (f ∘ Perm.toPTWire p (Perm.roots Δ.length)) =
      placed p f := by
  erw [Perm.direct_eq_E (erase_proves p).1]
  have k := Perm.annotate_toPT p (Perm.roots_length _) (Perm.nice_roots _) f
  change Perm.annotate (Perm.erase p) (f ∘ Perm.toPTWire p _) = _ at k
  erw [k,placed,direct_eq_extract]
  funext z
  simp only [drawingAt,Perm.E,Perm.forestAt_map,E,Perm.forestAt_forestMap]

lemma flat_rename (p : Deriv Δ) (f : p.Wire ≃ ι) :
    flatten (direct p f) = (flatten (I p)).rename f := by
  rw [← flatten_rename,I,relabel_direct]
  rfl

lemma placed_record (p : Deriv Δ) (f : p.Wire ≃ ι) :
    Record (placed p f) u z s ↔ ∃ x : Vertex p, ends f x.val = u ∧
      row (slotsEquiv Δ ∘ leaf p) z x s := by
  constructor
  · intro h
    obtain ⟨t,m,b⟩ := flat_back (Perm.roots_length _) (direct p f) h
    obtain ⟨a,rfl⟩ := (ends f).surjective u
    rw [flat_rename,rename_record] at m
    let x : Vertex p := ⟨a,(I_support_iff p a).mp (mem_support.mpr ⟨t,m⟩)⟩
    exact ⟨x,rfl,b _ ((record_iff p x t).mp m).symm⟩
  · rintro ⟨x,rfl,m,n⟩
    subst z s
    apply flat_record (Perm.roots_length _) (Perm.nice_roots _).nodup _ (leaf p x)
    rw [flat_rename,rename_record]
    exact leaf_record p x

lemma placed_edge (p : Deriv Δ) (f : p.Wire ≃ ι) (x y : Vertex p) :
    Edge (placed p f) (ends f x.val) (ends f y.val) ↔ (proofGraph p).Adj x y := by
  rw [placed,← flat_edge (Perm.roots_length _) (Perm.nice_roots _).nodup,
    flat_rename,rename_link]
  rfl

lemma placed_live (p : Deriv Δ) (f : p.Wire ≃ ι) (h : Edge (placed p f) u v) :
    (∃ x : Vertex p, ends f x.val = u) ∧ (∃ y : Vertex p, ends f y.val = v) := by
  obtain ⟨a,rfl⟩ := (ends f).surjective u
  obtain ⟨b,rfl⟩ := (ends f).surjective v
  rw [placed,← flat_edge (Perm.roots_length _) (Perm.nice_roots _).nodup,
    flat_rename,rename_link] at h
  have c : (flatten (I p)).Closed := by rw [I_eq_E_EN]; exact flatten_closed _
  obtain ⟨i,j⟩ := LKStar.Image.closed_link c h
  exact ⟨⟨⟨a,(I_support_iff p a).mp i⟩,rfl⟩,⟨⟨b,(I_support_iff p b).mp j⟩,rfl⟩⟩

end PWS.LKStar.Units.Image
