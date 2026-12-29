module

public import ProofsWithoutSyntax.LKStarUnitRecovery

/-! Match unordered sums over a common alphabet. Equal images have a joint
labelling, with no choice of order on a multiset. -/

@[expose] public section

namespace PWS.LKStar.Units

variable {α β γ δ : Type} {ι κ : Type} {Γ : Seq}

/-- Pair corresponding summands, removing one occurrence at a time. -/
private theorem zipMulti {f : α → γ} {g : β → γ} (l : δ → α) (r : δ → β)
    (h : ∀ x y, f x = g y → ∃ z, l z = x ∧ r z = y)
    (s : Multiset α) (t : Multiset β) (e : s.map f = t.map g) :
    ∃ u : Multiset δ, u.map l = s ∧ u.map r = t := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    have : t = 0 := by simpa using e.symm
    exact ⟨0,rfl,this.symm⟩
  | cons a s ih =>
    rw [Multiset.map_cons] at e
    obtain ⟨b,hb,eq⟩ := Multiset.mem_map.mp
      (show f a ∈ t.map g by rw [← e]; exact Multiset.mem_cons_self _ _)
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.map_cons,eq,Multiset.cons_inj_right] at e
    obtain ⟨u,hu,hv⟩ := ih t e
    obtain ⟨z,hx,hy⟩ := h a b eq.symm
    exact ⟨z ::ₘ u, by rw [Multiset.map_cons,hx,hu], by rw [Multiset.map_cons,hy,hv]⟩

private theorem zipSum {f : α → γ} {g : β → γ} (l : δ → α) (r : δ → β)
    (h : ∀ x y, f x = g y → ∃ z, l z = x ∧ r z = y)
    (s : Expansion α) (t : Expansion β) (e : s.map f = t.map g) :
    ∃ u : Expansion δ, u.map l = s ∧ u.map r = t := by
  obtain ⟨u,hu,hv⟩ := zipMulti l r h s.terms t.terms (congrArg Expansion.terms e)
  have ne : u ≠ 0 := fun eq => s.nonempty (by rw [← hu,eq,Multiset.map_zero])
  exact ⟨⟨u,ne⟩,by cases s; cases hu; rfl,by cases t; cases hv; rfl⟩

abbrev Pull (f : ι → α) (g : κ → α) := {u : ι × κ // f u.1 = g u.2}
variable {f : ι → α} {g : κ → α}

def fstName (u : Pull f g) := u.val.1
def sndName (u : Pull f g) := u.val.2

theorem zipTree (f : ι → α) (g : κ → α) (A : Formula) (s : Tree ι A) (t : Tree κ A)
    (e : Tree.rename f A s = Tree.rename g A t) :
    ∃ z : Tree (Pull f g) A, Tree.rename fstName A z = s ∧ Tree.rename sndName A z = t := by
  induction A with
  | top => exact ⟨⟨(s,t),e⟩,rfl,rfl⟩
  | bot => cases s
  | lit => exact zipSum _ _ (fun x y h => ⟨⟨(x,y),h⟩,rfl,rfl⟩) s t e
  | conj A B ih ik =>
    apply zipSum (Prod.map (Tree.rename fstName A) (Tree.rename fstName B))
      (Prod.map (Tree.rename sndName A) (Tree.rename sndName B)) _ s t e
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨x,hx,hy⟩ := ih a c (congrArg Prod.fst h)
    obtain ⟨y,hz,hw⟩ := ik b d (congrArg Prod.snd h)
    exact ⟨(x,y),Prod.ext hx hz,Prod.ext hy hw⟩
  | disj A B ih ik =>
    cases s <;> cases t <;> simp only [Tree.rename, reduceCtorEq] at e
    · obtain ⟨x,rfl,rfl⟩ := ih _ _ (OrTree.left.inj e)
      exact ⟨OrTree.left x,rfl,rfl⟩
    · obtain ⟨y,rfl,rfl⟩ := ik _ _ (OrTree.right.inj e)
      exact ⟨OrTree.right y,rfl,rfl⟩
    · obtain ⟨x,rfl,rfl⟩ := ih _ _ (OrTree.both.inj e).1
      obtain ⟨y,rfl,rfl⟩ := ik _ _ (OrTree.both.inj e).2
      exact ⟨OrTree.both x y,rfl,rfl⟩

abbrev relabel (f : ι → κ) (n : Net ι Γ) : Net κ Γ := Forest.map (Tree.rename f) n

theorem zipNet (f : ι → α) (g : κ → α) (s : Net ι Γ) (t : Net κ Γ)
    (e : relabel f s = relabel g t) :
    ∃ z : Net (Pull f g) Γ, relabel fstName z = s ∧ relabel sndName z = t := by
  induction Γ with
  | nil => exact ⟨(),rfl,rfl⟩
  | cons A Γ ih =>
    obtain ⟨x,hx,hy⟩ := zipTree f g A s.1 t.1 (congrArg Prod.fst e)
    obtain ⟨y,hz,hw⟩ := ih s.2 t.2 (congrArg Prod.snd e)
    exact ⟨(x,y),Prod.ext hx hz,Prod.ext hy hw⟩

end PWS.LKStar.Units
