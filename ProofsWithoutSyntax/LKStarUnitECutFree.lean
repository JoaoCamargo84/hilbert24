import ProofsWithoutSyntax.LKStarUnitECutErase
import ProofsWithoutSyntax.LKStarUnitDFreeF

/-! G7e. The literal cut with units extends the unit-free one.

The unit-free proposition, its proofs and its cut configurations embed
without changing sources, colours, roots or paths. The frames correspond in
both directions, and the calculated graphs agree. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Atomic.Free

open PWS.LKStar.Units.Image (Annals Signing row)
open PWS.LKStar.Units.Structural.Perm (Addr)
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Image (iso_of_signed)

variable {L R L' R' : LKStar.Atomic.Port} {Ω Γ : LKStar.Perm.ASeq} {ι : Type}

/-- Both ends of every colour are present in the unit-free image. -/
def sign {X : LKStar.Image.Annals Γ} (d : LKStar.Image.Signing X ι) :
    Signing (FromFree.annals X) ι where
  name := fun i => some (d.name i)
  e := d.e.symm.toEmbedding
  live := fun u => iff_of_true (d.e.symm.surjective u) (by simp [hasEnd])
  label := by
    intro x
    change X.W at x
    change (FromFree.site (X.h x)).label = _
    obtain ⟨u,rfl⟩ := d.e.surjective x
    rw [FromFree.site_label,d.label]
    change Graph.litLabel d.name u = Graph.unitLabel _ (d.e.symm (d.e u))
    rw [Equiv.symm_apply_apply]
    rfl
  colour := by
    intro x y
    change X.W at x y
    obtain ⟨u,rfl⟩ := d.e.surjective x
    obtain ⟨v,rfl⟩ := d.e.surjective y
    refine (d.colour u v).trans ?_
    change _ ↔ (d.e.symm (d.e u)).1 = (d.e.symm (d.e v)).1
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

def port (P : LKStar.Atomic.Port) : Port where
  Γ := FromFree.seq P.Γ
  x := P.x
  a := P.a
  s := P.s
  lit := by rw [FromFree.seq,P.lit]; rfl
  X := FromFree.annals P.X
  ι := P.ι
  d := sign P.d

lemma graph_free {X : LKStar.Image.Annals Γ} (d : LKStar.Image.Signing X ι) (u v : Token ι) :
    (sign d).C.Adj u v ↔ d.C.Adj u v := by
  rw [(sign d).edge_iff]
  constructor
  · rintro ⟨x,y,a,rfl,rfl⟩
    change X.W at x y
    change X.C.Adj x y at a
    change X.C.Adj (d.e (d.e.symm x)) (d.e (d.e.symm y))
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · exact fun a => ⟨d.e u,d.e v,a,d.e.symm_apply_apply u,d.e.symm_apply_apply v⟩

lemma rows_free {X : LKStar.Image.Annals Γ} (d : LKStar.Image.Signing X ι)
    (z : Addr) (u : Token ι) (s : Path) :
    (sign d).rows z u s ↔ LKStar.Image.row d.tips z u s := by
  constructor
  · rintro ⟨x,rfl,a,b⟩
    change X.W at x
    change (X.h x).z = z at a
    change (FromFree.site (X.h x)).path = s at b
    rw [FromFree.site_path] at b
    change (X.h (d.e (d.e.symm x))).z = z ∧ (X.h (d.e (d.e.symm x))).path = s
    rw [Equiv.apply_symm_apply]
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨d.e u,d.e.symm_apply_apply u,a,(FromFree.site_path _).trans b⟩

variable {P : LKStar.Atomic.Port}

lemma root_free (u : Token P.ι) : (port P).atRoot u ↔ P.atRoot u := by
  refine (Port.atRoot_iff (P:=port P) (u:=u)).trans ?_
  constructor
  · rintro ⟨s,m⟩; exact ((rows_free P.d _ _ _).mp m).1
  · intro m; exact ⟨_,(rows_free P.d _ _ _).mpr ⟨m,rfl⟩⟩

lemma used_free (i : P.ι) : (port P).used i ↔ P.used i := root_free (i,P.s)

def hits (P : LKStar.Atomic.Port) : (port P).Hit ≃ P.Hit := Equiv.subtypeEquivRight used_free
def rests (P : LKStar.Atomic.Port) : (port P).Rest ≃ P.Rest :=
  Equiv.subtypeEquivRight fun i => not_congr (used_free i)

theorem mult_free (P : LKStar.Atomic.Port) : (port P).mult = P.mult := Nat.card_congr (hits P)

def wires (L R : LKStar.Atomic.Port) :
    Wires (port L) (port R) ≃ LKStar.Atomic.Wires L R :=
  (rests L).sumCongr ((hits L).prodCongr (Equiv.refl R.ι))

def origin (L R : LKStar.Atomic.Port) :
    Origin (port L) (port R) → LKStar.Atomic.Origin L R
  | .inl u => .inl u
  | .inr (i,v) => .inr (hits L i,v)

lemma project (w : Ends (port L) (port R)) :
    LKStar.Atomic.proj L R (wires L R w.1,w.2) = origin L R (proj (port L) (port R) w) := by
  rcases w with ⟨i|⟨i,j⟩,b⟩
  · rfl
  change LKStar.Atomic.proj L R (LKStar.Atomic.cp (hits L i) (j,b)) =
    origin L R (proj (port L) (port R) (cp (R:=port R) i (j,b)))
  by_cases p : R.atRoot (j,b)
  · exact (LKStar.Atomic.proj_hit _ p).trans (congrArg (origin L R)
      (proj_hit (R:=port R) i ((root_free (P:=R) (j,b)).mpr p))).symm
  · exact (LKStar.Atomic.proj_cp _ p).trans (congrArg (origin L R)
      (proj_cp (R:=port R) i (mt (root_free (P:=R) (j,b)).mp p))).symm

/-- The frame of the embedded premises is the embedded frame, and no other
configuration of the embedded data satisfies the axioms of a frame. -/
theorem frame_iff : Frame (port L) (port R) (FromFree.seq Ω) ↔ LKStar.Atomic.Frame L R Ω := by
  have none_iff {Δ : LKStar.Perm.ASeq} {z} : FromFree.seq Δ z ≠ none ↔ Δ z ≠ none := by
    simp [FromFree.seq]
  have eq_iff {Δ Θ : LKStar.Perm.ASeq} {z} :
      FromFree.seq Δ z = FromFree.seq Θ z ↔ Δ z = Θ z :=
    (Option.map_injective FromFree.formula_inj).eq_iff
  constructor
  · intro h
    exact ⟨h.atom,h.sign,fun n m => eq_iff.mp (h.left n (none_iff.mpr m)),
      fun n m => eq_iff.mp (h.right n (none_iff.mpr m)),
      fun n m p q => h.apart n (none_iff.mpr m) p (none_iff.mpr q),
      fun m => (h.cover (none_iff.mpr m)).imp (And.imp_right none_iff.mp)
        (And.imp_right none_iff.mp)⟩
  · intro h
    exact ⟨h.atom,h.sign,fun n m => eq_iff.mpr (h.left n (none_iff.mp m)),
      fun n m => eq_iff.mpr (h.right n (none_iff.mp m)),
      fun n m p q => h.apart n (none_iff.mp m) p (none_iff.mp q),
      fun m => (h.cover (none_iff.mp m)).imp (And.imp_right none_iff.mpr)
        (And.imp_right none_iff.mpr)⟩

theorem allowed_iff : Allowed (port L) (port R) ↔ LKStar.Atomic.Allowed L R :=
  imp_congr (hits L).nonempty_congr (hits R).nonempty_congr

/-- The calculation with units extends the unit-free calculation. -/
theorem compose_free (h : LKStar.Atomic.Frame L R Ω) (ok : LKStar.Atomic.Allowed L R)
    (h' : Frame (port L) (port R) (FromFree.seq Ω)) (ok' : Allowed (port L) (port R)) :
    (compose h' ok').toData.Iso (FromFree.annals (LKStar.Atomic.compose h ok)).toData := by
  apply iso_of_signed (signOut h' ok') (sign (LKStar.Atomic.signOut h ok)) (wires L R)
  · intro u v
    rw [signOut_graph,graph_free]
    change _ ↔ (LKStar.Atomic.graphOf L R).Adj (wires L R u.1,u.2) (wires L R v.1,v.2)
    rw [adj_def,LKStar.Atomic.adj_def,project,project]
    rcases proj (port L) (port R) u with x|⟨i,x⟩ <;>
      rcases proj (port L) (port R) v with y|⟨j,y⟩
    · exact graph_free L.d x y
    · rfl
    · rfl
    · exact and_congr (hits L).injective.eq_iff.symm (graph_free R.d x y)
  · intro z u s
    rw [rows_free]
    change _ ↔ LKStar.Image.row h.tip z (wires L R u.1,u.2) s
    have e := project (L:=L) (R:=R) u
    cases a : proj (port L) (port R) u with
    | inl x =>
      rw [a] at e
      refine (h'.rows_left ok' a).trans ((rows_free L.d z x s).trans ?_)
      rw [LKStar.Image.row,h.left_tip e]
      rfl
    | inr q =>
      rcases q with ⟨i,y⟩
      rw [a] at e
      refine (h'.rows_right ok' a).trans ((rows_free R.d z y s).trans ?_)
      rw [LKStar.Image.row,h.right_tip e]
      rfl

/-- On the embedded fragment the relation with units is exactly the
unit-free relation, in both directions. -/
theorem compose_free_iff (h : LKStar.Atomic.Frame L R Ω) (ok : LKStar.Atomic.Allowed L R)
    (h' : Frame (port L) (port R) (FromFree.seq Ω)) (ok' : Allowed (port L) (port R))
    (Z : LKStar.Image.Annals Ω) :
    (compose h' ok').toData.Iso (FromFree.annals Z).toData ↔
      (LKStar.Atomic.compose h ok).toData.Iso Z.toData := by
  rw [← FromFree.annals_iso_iff]
  have a := compose_free h ok h' ok'
  exact ⟨LKStar.Image.iso_trans (LKStar.Image.iso_symm a),LKStar.Image.iso_trans a⟩

end PWS.LKStar.Units.Structural.Atomic.Free
