import ProofsWithoutSyntax.LKStarShortestCore

/-!
# A lower bound from the position of a surviving endpoint

Over a conjunction-free conclusion every identity is literal. Each step
down a path in the conclusion requires a distinct unary inference, even
in full LK, where contraction on disjunction is available.
-/

namespace PWS.LKStar.Shortest
open Perm Weak Weak.Full Image PWS.LKStar.Formula

variable {ι : Type} {Γ : ASeq} {u : WPT} {p : FPT} {r : URule} {x z : Addr}
  {N : Drawing ι} {n : ℕ} {s : Path} {mix : Bool}

def Flat : Formula → Prop
  | .lit .. => True
  | .disj A B => Flat A ∧ Flat B
  | .conj .. => False

def FlatAt (Γ : ASeq) := ∀ z A, Γ z = some A → Flat A

lemma flat_un (a : r.fseq x Γ ≠ none) (b : Γ x = none)
    (h : FlatAt (unOp r x (r.fseq x Γ) Γ)) : FlatAt Γ := by
  obtain ⟨B,e⟩ := Option.ne_none_iff_exists'.mp a
  have k := h x B (by simp [unOp,e])
  intro z A f
  have ne : z ≠ x := by rintro rfl; simp [b] at f
  by_cases m : z ∈ r.digits.map (· :: x)
  · cases r <;> simp [URule.digits] at m
    · subst z
      simp [URule.fseq,f] at e
      subst B
      exact k.1
    · subst z
      simp [URule.fseq,f] at e
      subst B
      exact k.2
    · cases l : Γ (0::x) <;> cases j : Γ (1::x) <;> simp [URule.fseq,l,j] at e
      subst B
      rcases m with rfl|rfl
      · rw [l,Option.some.injEq] at f
        subst A
        exact k.1
      · rw [j,Option.some.injEq] at f
        subst A
        exact k.2
    · cases l : Γ (2::x) <;> cases j : Γ (3::x) <;> simp [URule.fseq,l,j] at e
      obtain ⟨rfl,rfl⟩ := e
      rcases m with rfl|rfl <;> simp_all
  · exact h z A (by simp only [unOp,ite_eq_right ne,ite_eq_right m,f])

def Short (n : ℕ) (g : Graph ι) := ∀ v ∈ g.vertices, v.2.length ≤ n
def Bounded (n : ℕ) (N : Drawing ι) := ∀ z g, N z = some g → Short n g

lemma Short.mono {g : Graph ι} {m : ℕ} (b : Short n g) (h : n ≤ m) : Short m g :=
  fun v e => (b v e).trans h

lemma short_empty : Short n (Graph.empty : Graph ι) := by simp [Short,Graph.empty]

lemma short_fork {g k : Graph ι} (b : Short n g) (c : Short n k) :
    Short (n+1) (Graph.fork false g k) := by
  intro v h
  simp only [Graph.fork,Multiset.mem_add,Multiset.mem_map] at h
  rcases h with ⟨⟨a,t⟩,d,rfl⟩|⟨⟨a,t⟩,d,rfl⟩
  · exact Nat.succ_le_succ (b _ d)
  · exact Nat.succ_le_succ (c _ d)

lemma short_un (b : Bounded n N) {g : Graph ι} (h : r.graph x N = some g) :
    Short (n+1) g := by
  cases r with
  | or₀ =>
    cases e : N (0::x) <;> simp [URule.graph,e] at h
    subst g
    exact short_fork (b _ _ e) short_empty
  | or₁ =>
    cases e : N (1::x) <;> simp [URule.graph,e] at h
    subst g
    exact short_fork short_empty (b _ _ e)
  | or₂ =>
    cases e : N (0::x) <;> cases k : N (1::x) <;> simp [URule.graph,e,k] at h
    subst g
    exact short_fork (b _ _ e) (b _ _ k)
  | ctr =>
    cases e : N (2::x) <;> cases k : N (3::x) <;> simp [URule.graph,e,k] at h
    subst g
    intro v d
    rcases Multiset.mem_add.mp d with i|i
    · exact Nat.le_succ_of_le (b _ _ e v i)
    · exact Nat.le_succ_of_le (b _ _ k v i)

theorem path_bound (h : p.WF) (o : p.Ordinary) (l : FlatAt p.concl)
    (f : p.Wire → ι) : Bounded (unaries p) (Full.lax p f) := by
  induction p with
  | star | mark => cases o
  | ident x y A =>
    have a := l x A (by simp [FPT.concl,axOp])
    have b := l y A.dual (by simp [FPT.concl,axOp,h.2.symm])
    cases A
    · exact False.elim h.1
    · exact False.elim a
    · exact False.elim b
  | and x p q _ _ =>
    obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp h.2.2.1
    obtain ⟨B,j⟩ := Option.ne_none_iff_exists'.mp h.2.2.2.1
    exact False.elim (l x (conj A B) (by simp [FPT.concl,andOp,andSeq,andV,e,j]))
  | ax x y a =>
    intro z g e
    simp only [Full.lax,axOp] at e
    split_ifs at e <;> simp at e <;> subst g <;> simp [Short,Graph.point]
  | wk x A t ih =>
    have c : FlatAt t.concl := by
      intro z B e
      have ne : z ≠ x := by rintro rfl; simp [h.2] at e
      exact l z B (by simp [FPT.concl,addRoot,ne,e])
    intro z g d
    by_cases i : z = x
    · simp [Full.lax,addRoot,i] at d
      subst g
      exact short_empty
    · exact ih h.1 o c f z g (by simpa [Full.lax,addRoot,i] using d)
  | mix p q ip iq =>
    have a : FlatAt p.concl := fun z A e => l z A (by simp [FPT.concl,mixOp,e])
    have b : FlatAt q.concl := by
      intro z A e
      have j := (h.2.2 z).resolve_right (by simp [e])
      exact l z A (by simp [FPT.concl,mixOp,j,e])
    intro z g d
    simp only [Full.lax,mixOp] at d
    cases i : Full.lax p (f ∘ Sum.inl) z with
    | none =>
      exact (iq h.2.1 o.2 b (f ∘ Sum.inr) z g (by simpa [i] using d)).mono
        (Nat.le_add_left _ _)
    | some k =>
      simp [i] at d
      subst g
      exact (ip h.1 o.1 a _ _ _ i).mono (Nat.le_add_right _ _)
  | un r x t ih =>
    have j := ih h.1 o (flat_un h.2.1 h.2.2 l) f
    intro z g d
    simp only [Full.lax,unOp] at d
    split_ifs at d
    · exact short_un j d
    · exact (j z g d).mono (Nat.le_succ _)

/-- Read a path from one hub. Its length bounds unary steps in every
ordinary full representative of the same strict proof. -/
theorem endpoint_lower (h : WProves u Γ) (l : FlatAt Γ)
    {a : Token u.Wire} (hit : Record (Weak.CP u) a z s)
    (m : n ∈ fullLengths mix (Weak.toCombinatorialProof h)) :
    width Γ + s.length ≤ n + 1 := by
  obtain ⟨p,hp,o,_,i,rfl⟩ := m
  obtain ⟨w,k,⟨e,d⟩⟩ := Full.normalize_exists hp o
  have t := Full.toCombinatorialProof_indep hp o k ⟨e,d⟩
  obtain ⟨j,_,r⟩ := (Weak.annalsIso_iff_hubIso h k).mp (iso_trans i t)
  obtain ⟨g,b,c⟩ := hit
  specialize r z
  rw [b,Option.map_some] at r
  have v : (Prod.map j id a,s) ∈ (g.rename j).vertices :=
    Multiset.mem_map.mpr ⟨(a,s),c,rfl⟩
  change some (g.rename j) = (Weak.Ilax w z).map (Graph.keep (Weak.LiveWires w)) at r
  cases y : Weak.Ilax w z with
  | none => simp [y] at r
  | some G =>
    rw [y,Option.map_some,Option.some.injEq] at r
    rw [r] at v
    have E := (Full.ofW_lax w id).symm.trans (d _ _)
    have a' := path_bound hp.1 o (hp.2.1.symm ▸ l) ((id ∘ ofWWire w) ∘ e)
    rw [← E] at a'
    exact (Nat.add_le_add_left (a' z G y _ (Graph.keep_record.mp v).1) _).trans
      (root_bound hp o)

end PWS.LKStar.Shortest
