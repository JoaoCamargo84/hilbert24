import ProofsWithoutSyntax.LKStarUnitECutSubst

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val PT)
open PWS.LKStar.Image (hit Represents recs Piece Together)
open PWS.LKStar.Atomic (expand Grows Tracks support_points mem_points)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Identifying the literal substitutions with the two projections -/

variable {N : NetAt L.ι} {M : NetAt R.ι}

theorem terms_spec (d : Decodes L.Γ L.g L.rows N) :
    (terms (N L.x)).Nodup ∧ (∀ i, i ∈ terms (N L.x) ↔ L.used i) := by
  have root (i) : (i,L.s) ∈ hit (L.rows L.x) ↔ L.used i := Port.atRoot_iff.symm
  cases e : N L.x with
  | none =>
    refine ⟨Multiset.nodup_zero,fun i => iff_of_false (Multiset.notMem_zero _) ?_⟩
    exact fun m => (d.live _).mpr ⟨(i,L.s),(root i).mpr m⟩ e
  | some v =>
    rcases v with ⟨A,t⟩
    have q : A = .lit L.a L.s := Option.some.inj ((d.type e).symm.trans L.lit)
    subst A
    have p := d.exactAt e
    change Represents _ _ (extract (.lit L.a L.s) t) at p
    rw [extract] at p
    have nd := p.piece.nd
    rw [support_points] at nd
    refine ⟨Multiset.Nodup.of_map _ nd,fun i => ?_⟩
    have h := (p.mem (u:=(i,L.s))).trans (root i)
    rw [mem_points] at h
    exact (and_iff_left rfl).symm.trans h

theorem allocate (ok : Allowed L R) (l : Decodes L.Γ L.g L.rows N)
    (r : Decodes R.Γ R.g R.rows M) : Allocation L.used N L.x M R.x where
  exactHit := fun i => ((terms_spec l).2 i).symm
  allowed := by
    intro i m e
    obtain ⟨j⟩ := ok ⟨⟨i,((terms_spec l).2 i).mp m⟩⟩
    have a := ((terms_spec r).2 _).mpr j.property
    rw [e] at a
    exact Multiset.notMem_zero _ a

lemma on_copy (i : L.Hit) (j : R.ι) (u : L.T) (b : Bool) :
    leftRel L R (cp i (j,b)) u ↔ R.atRoot (j,b) ∧ (i.val,b) = u := by
  unfold leftRel
  by_cases p : R.atRoot (j,b)
  · rw [proj_hit i p,Sum.inl.injEq,and_iff_right p]
  · simp [proj_cp i p,p]

lemma left_tracks (h : Frame L R Ω) (a : Allocation L.used N L.x M R.x)
    (r : Decodes R.Γ R.g R.rows M) (u : L.T) (n : ¬ L.atRoot u) :
    Tracks a.replace (leftRel L R) u := by
  rcases u with ⟨i,b⟩
  unfold Tracks Allocation.replace
  simp only
  split
  next m =>
    have d := (a.exactHit _).mpr m
    have k : b ≠ L.s := by rintro rfl; exact n d
    have sb : R.s = b := by rw [h.sign]; cases b <;> cases e : L.s <;> simp_all
    refine ⟨Multiset.Nodup.map (fun x y e => congrArg Prod.snd (Sum.inr.inj e)) (terms_spec r).1,?_⟩
    rintro ⟨w|⟨w,j⟩,t⟩
    · have ne : w.val ≠ i := fun e => w.property (e.symm ▸ d)
      simp [leftRel,proj,ne,Expansion.map]
    · change leftRel L R (cp w (j,t)) (i,b) ↔ _
      rw [on_copy]
      have e : R.atRoot (j,t) ↔ R.used j ∧ t = b := by
        refine ⟨fun hr => ⟨Port.used_of hr,(Port.root_info hr).2.trans sb⟩,?_⟩
        rintro ⟨z,rfl⟩
        rwa [← sb]
      simp [e,Expansion.map,Subtype.ext_iff,(terms_spec r).2]
      grind
  next m =>
    have d := mt (a.exactHit _).mp m
    refine ⟨by simp [Expansion.one],?_⟩
    rintro ⟨w|⟨w,j⟩,t⟩
    · simp [leftRel,proj,Expansion.one,Subtype.ext_iff]
    · have ne : w.val ≠ i := fun e => d (e ▸ w.property)
      change leftRel L R (cp w (j,t)) (i,b) ↔ _
      rw [on_copy]
      simp [ne,Expansion.one]

lemma right_tracks (i : L.Hit) (v : R.T) (n : ¬ R.atRoot v) :
    Tracks (fresh i) (rightRel L R i) v := by
  refine ⟨by simp [fresh,Expansion.one],fun u => ?_⟩
  have eq : rightRel L R i u v ↔ u = cp i v :=
    ⟨fun e => (proj_right e).2,fun e => e.symm ▸ proj_cp i n⟩
  rw [eq]
  rcases u with ⟨w,b⟩
  simp [cp,fresh,Expansion.one]

end PWS.LKStar.Units.Structural.Atomic
