import ProofsWithoutSyntax.LKStarUnitEmbed
import ProofsWithoutSyntax.LKStarUnitCanon
import ProofsWithoutSyntax.LKStarCanon

/-! Compatibility of the raw forest translation and the comparisons of G3 and G4. -/

namespace PWS.LKStar.Units.UnitFree

variable {Γ : LKStar.Seq} {ι κ : Type}

/-- Only the type index changes. Keep literal names, multiplicities,
ordered children and the side of each default. -/
def tree : (A : LKStar.Formula) → LKStar.Tree ι A → Tree ι (formula A)
  | .lit _ _, x => x
  | .conj A B, s => Expansion.map (Prod.map (tree A) (tree B)) s
  | .disj A _, .left x => OrTree.left (tree A x)
  | .disj _ B, .right y => OrTree.right (tree B y)
  | .disj A B, .both x y => OrTree.both (tree A x) (tree B y)

def forest : {Γ : LKStar.Seq} → LKStar.Net ι Γ → Net ι (seq Γ)
  | [], _ => ()
  | A :: _, n => (tree A n.1, forest n.2)

private lemma collect_map {α β : Type} (s : Multiset α) (f : α → β)
    (g : β → Graph ι) (h : α → Graph ι) (e : ∀ a, g (f a) = h a) :
    Graph.collect (s.map f) g = Graph.collect s h := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => rw [Multiset.map_cons,Graph.collect_cons,Graph.collect_cons,e,ih]

theorem extract_tree (A : LKStar.Formula) (x : LKStar.Tree ι A) :
    extract (formula A) (tree A x) = LKStar.extract A x := by
  induction A with
  | lit => rfl
  | disj A B ih ik =>
    cases x <;> simp only [formula,tree,extract,LKStar.extract,ih,ik]
  | conj A B ih ik =>
    simp only [formula,tree,extract,LKStar.extract,Expansion.map]
    apply collect_map
    intro w
    exact congrArg₂ (Graph.fork true) (ih w.1) (ik w.2)

theorem E_forest (n : LKStar.Net ι Γ) : E (forest n) = drawing (LKStar.E n) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => exact congrArg₂ Prod.mk (extract_tree a n.1) (ih n.2)

theorem EN_embed (p : LKStar.Deriv Γ) :
    Forest.map (Tree.rename (wires p)) (EN (embed p)) = forest (LKStar.EN p) := by
  symm
  apply E_injective
  · rw [← flatten_support,E_forest,flatten_drawing,LKStar.flatten_support]
    exact LKStar.EN_nodup p
  · rw [E_forest,← E_rename,← I_eq_E_EN,I_embed,LKStar.I_eq_E_EN]

private lemma trace_eq (p : LKStar.Deriv Γ) (f : p.Wire → ι) :
    direct (embed p) (f ∘ wires p) = drawing (LKStar.direct p f) :=
  trace_embed p f

theorem cpIso_iff (p q : LKStar.Deriv Γ) :
    CPIso (I (embed p)) (I (embed q)) ↔ LKStar.CPIso (LKStar.I p) (LKStar.I q) := by
  constructor
  · rintro ⟨e,h⟩
    let a := (wires p).symm.trans (e.trans (wires q))
    refine ⟨a,?_⟩
    unfold LKStar.I
    rw [LKStar.Perm.deriv_direct_comp]
    apply drawing_injective
    rw [← trace_eq,← trace_eq]
    unfold I at h
    rw [direct_rename] at h
    have he := congrArg (Forest.map (fun _ => Graph.rename (wires q))) h
    rw [direct_rename,direct_rename] at he
    simpa [a,Function.comp_def] using he
  · rintro ⟨e,h⟩
    let a := (wires p).trans (e.trans (wires q).symm)
    refine ⟨a,?_⟩
    unfold I
    rw [direct_rename]
    unfold LKStar.I at h
    rw [LKStar.Perm.deriv_direct_comp] at h
    have he := congrArg (LKStar.Forest.map (fun _ => Graph.rename (wires q).symm)) h
    rw [LKStar.Perm.deriv_direct_comp,LKStar.Perm.deriv_direct_comp] at he
    have hd := congrArg drawing he
    rw [← trace_eq,← trace_eq] at hd
    simp [Function.comp_def] at hd
    exact hd

theorem netIso_iff (p q : LKStar.Deriv Γ) :
    NetIso (EN (embed p)) (EN (embed q)) ↔ LKStar.NetIso (LKStar.EN p) (LKStar.EN q) := by
  rw [← cpIso_iff_netIso,cpIso_iff,LKStar.cpIso_iff_netIso]

theorem annalsIso_iff (p q : LKStar.Deriv Γ) :
    (toCombinatorialProof (embed p)).toData.Iso (toCombinatorialProof (embed q)).toData ↔
      (LKStar.toCombinatorialProof p).toData.Iso (LKStar.toCombinatorialProof q).toData := by
  rw [annalsIso_iff_netIso,netIso_iff,LKStar.annalsIso_iff_netIso]

theorem permEq_iff (p q : LKStar.Deriv Γ) :
    Perm.PermEq (Perm.erase (embed p)) (Perm.erase (embed q)) ↔
      LKStar.Perm.PermEq (LKStar.Perm.erase p) (LKStar.Perm.erase q) := by
  rw [← annalsIso_iff_permEq,annalsIso_iff,LKStar.Perm.annalsIso_iff_permEq]

end PWS.LKStar.Units.UnitFree
