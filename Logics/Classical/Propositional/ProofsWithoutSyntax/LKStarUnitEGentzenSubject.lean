import ProofsWithoutSyntax.LKStarUnitEGentzenPrincipalSteps

/-! Subject reduction for a raw commutation schema. Its right-hand
typing certificate can always be derived from the marked receiver
and the opponent, independently of any continuation or solution. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Wide (Enumerates)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

variable {w t : Mask} {A B X Y : Formula} {p q Q r : Code} {s : Shuffle}
  {L M D E : Seq} {n : ℕ}

lemma Judges.undoEx (h : Free (.ex s p) L) : Free p (s.rev.act L) := by
  cases h with
  | ex _ g => rw [Shuffle.rev_act]; exact g

lemma Judges.divideMix (h : Free (.mix n p q) E) (d : E = L ++ M) (e : n = L.length) :
    Free p L ∧ Free q M := by
  cases h with
  | mix a b =>
    obtain ⟨rfl,rfl⟩ := List.append_inj d e
    exact ⟨a,b⟩

lemma Judges.divideTensor (h : Free (.tensor n p q) E)
    (d : E = conj X Y :: (L ++ M)) (e : n = L.length) :
    Free p (X::L) ∧ Free q (Y::M) := by
  cases h with
  | tensor a b =>
    obtain ⟨d,k⟩ := List.cons.inj d
    obtain ⟨rfl,rfl⟩ := conj.inj d
    obtain ⟨rfl,rfl⟩ := List.append_inj k e
    exact ⟨a,b⟩

lemma tensor_packets {j : Bool}
    (c : Charged A ((conj X Y,j)::(w ++ t)))
    (h : Free (.tensor w.length p q) (source ((conj X Y,j)::(w ++ t))))
    (g : Free Q (A.dual::D)) :
    LK (packet A D Q ((X,false)::w) p) (X::(rest w ++ D)) ∧
      LK (packet A D Q ((Y,false)::t) q) (Y::(rest t ++ D)) := by
  have b : Charged A w ∧ Charged A t :=
    charged_app.mp fun B m => c B (List.mem_cons_of_mem _ m)
  obtain ⟨l,r⟩ := h.divideTensor (X:=X) (Y:=Y) (L:=source w) (M:=source t)
    (by rw [src_cons,src_app]) src_len.symm
  exact ⟨packet_typed (charged_false.mpr b.1) l g, packet_typed (charged_false.mpr b.2) r g⟩

theorem Layer.typed (k : Layer A D Q w p r) (c : Charged A w)
    (h : Free p (source w)) (g : Free Q (A.dual::D)) : LK r (rest w ++ D) := by
  cases k with
  | one => exact ((Judges.one (allow:=False)).fill D).admitCuts
  | ax a => exact ((Judges.ax (allow:=False) a).fill D).admitCuts
  | plugL a e | plugR a e => subst A; exact g.admitCuts
  | ex s w p =>
    have i := h.undoEx
    rw [src_ex,Shuffle.rev_act] at i
    rw [← route_act]
    exact .ex _ (packet_typed (charged_ex s |>.mp c) i g)
  | wk B w p =>
    rw [src_cons] at h
    cases h with
    | wk _ i => exact .wk _ (packet_typed (charged_false.mp c) i g)
  | par X Y w p =>
    rw [src_cons] at h
    cases h with
    | par i =>
      exact .par (packet_typed (charged_false.mpr (charged_false.mpr (charged_false.mp c))) i g)
  | ctr X w p =>
    rw [src_cons] at h
    cases h with
    | ctr i => exact .ctr (packet_typed (charged_false.mpr c) i g)
  | split w p =>
    rw [src_cons] at h
    cases h with
    | ctr i => exact packet_typed (charged_true.mpr ⟨rfl,c⟩) i g
  | mix w t p q =>
    obtain ⟨a,b⟩ := h.divideMix (L:=source w) (M:=source t) src_app src_len.symm
    obtain ⟨l,r⟩ := charged_app.mp c
    rw [rest_app]
    exact (packet_typed l a g).fuse (packet_typed r b g)
  | tensor X Y w t p q =>
    obtain ⟨a,b⟩ := tensor_packets c h g
    rw [rest_false,rest_app]
    exact Judges.rebuild (X:=X) (Y:=Y) (L:=rest w) (M:=rest t) (D:=D) a b
  | focus X Y w t p q e =>
    subst A
    obtain ⟨a,b⟩ := tensor_packets c h g
    rw [rest_true,rest_app]
    exact (Judges.cut _ trivial (a.tensor b) g.admitCuts).triple

theorem Layer.step (k : Layer A D Q w p r) (c : Charged A w)
    (h : Free p (source w)) (g : Free Q (A.dual::D)) :
    Step (busy w) (rest w ++ D) (packet A D Q w p) r :=
  .layer c h g k (k.typed c h g)

end PWS.LKStar.Units.Structural.Gentzen
