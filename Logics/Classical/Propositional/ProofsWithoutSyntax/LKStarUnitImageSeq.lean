import ProofsWithoutSyntax.LKStarUnitImagePorts

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph
open Ports (flip)

variable {ι : Type} {name : ι → Option ℕ} {A B : Formula}
  {l m k : List (Val ι)} {a b v : Val ι} {x y : Token ι}

/-- Formula rank charged once to each token of the current root. -/
def rank : Formula → ℕ
  | .lit .. | .top | .bot => 1
  | .conj a b | .disj a b => rank a + rank b + 1

lemma rank_pos (a : Formula) : 0 < rank a := by cases a <;> simp [rank]

def weight (v : Val ι) := v.toks.card * rank v.1 + (v.toks.card - 1)

def cost (l : List (Val ι)) := (l.map weight).sum

lemma toks_pos (v : Val ι) : 0 < v.toks.card :=
  Multiset.card_pos.mpr (by
    obtain ⟨x,h⟩ := extract_nonempty v.1 v.2
    intro e
    change x ∈ v.toks at h
    rw [e] at h
    simp at h)

lemma weight_pos (v : Val ι) : 0 < weight v :=
  Nat.add_pos_left (Nat.mul_pos (toks_pos _) (rank_pos _)) _

@[simp] lemma cost_cons (v : Val ι) (l : List (Val ι)) :
    cost (v :: l) = weight v + cost l := rfl

lemma cost_perm (h : l.Perm m) : cost l = cost m := (h.map _).sum_eq

lemma weight_left (a : Val ι) (B : Formula) : weight a < weight (left a B) := by
  have := toks_pos a
  simp only [weight,toks_left,show (left a B).1 = disj a.1 B from rfl,rank,Nat.mul_add,mul_one]
  omega

lemma weight_right (A : Formula) (b : Val ι) : weight b < weight (right A b) := by
  have := toks_pos b
  simp only [weight,toks_right,show (right A b).1 = disj A b.1 from rfl,rank,Nat.mul_add,mul_one]
  omega

lemma weight_both (a b : Val ι) : weight a + weight b < weight (both a b) := by
  have := toks_pos a
  simp only [weight,toks_both,Multiset.card_add,
    show (both a b).1 = disj a.1 b.1 from rfl,rank,Nat.mul_add,Nat.add_mul,mul_one]
  omega

lemma weight_ctr (c : Contractible A) (s t : Tree ι A) :
    weight ⟨A,s⟩ + weight ⟨A,t⟩ < weight ⟨A,contract c s t⟩ := by
  have hs := toks_pos (ι := ι) ⟨A,s⟩
  have ht := toks_pos (ι := ι) ⟨A,t⟩
  simp only [weight,toks_ctr,Multiset.card_add,Nat.add_mul]
  simp only [Perm.Val.toks] at *
  omega

lemma cost_and (a b : Val ι) (l m : List (Val ι)) :
    cost (a :: l) + cost (b :: m) < cost (andVal a b :: (l ++ m)) := by
  have e : weight a + weight b < weight (andVal a b) := by
    have := toks_pos a
    simp only [weight,toks_and,Multiset.card_add,
      show (andVal a b).1 = conj a.1 b.1 from rfl,rank,Nat.mul_add,Nat.add_mul,mul_one]
    omega
  have k : cost (l ++ m) = cost l + cost m := by simp [cost]
  simp only [cost_cons,k]
  omega

def Smaller (name : ι → Option ℕ) (l : List (Val ι)) : Prop :=
  ∀ m, cost m < cost l → Raw name m → m ≠ [] → Build m

lemma Smaller.perm (j : Smaller name l) (e : l.Perm m) : Smaller name m := by
  unfold Smaller at *
  rwa [← cost_perm e]

lemma reduce_ctr {s t : Tree ι A} {c : Contractible A}
    (h : Raw name (⟨A,contract c s t⟩ :: l)) (ih : Smaller name (⟨A,contract c s t⟩ :: l)) :
    Build (⟨A,contract c s t⟩ :: l) := by
  apply Build.ctr c s t
  apply ih _ _ h.unCtr (by simp)
  simp only [cost_cons]
  have := weight_ctr c s t
  omega

lemma reduce_head (h : Raw name (v :: l)) (ih : Smaller name (v :: l))
    (r : ¬ (Literal v ∨ Tensor v)) : Build (v :: l) := by
  rcases v with ⟨(⟨n,s⟩|_|_|⟨A,B⟩|⟨A,B⟩),t⟩
  · change Expansion ι at t
    obtain ⟨u,rfl⟩ := Perm.Bracket.ofExpansion t
    cases u with
    | leaf i => exact (r (.inl (.inl ⟨n,s,i,rfl⟩))).elim
    | node p q => exact reduce_ctr (ι := ι) (A := lit n s) (l := l) (c := .atom) (s := p.total) (t := q.total) h ih
  · exact (r (.inl (.inr ⟨t,rfl⟩))).elim
  · exact Empty.elim t
  · change Expansion (Tree ι A × Tree ι B) at t
    obtain ⟨u,rfl⟩ := Perm.Bracket.ofExpansion t
    cases u with
    | leaf w => exact (r (.inr ⟨⟨A,w.1⟩,⟨B,w.2⟩,rfl⟩)).elim
    | node p q => exact reduce_ctr (ι := ι) (A := conj A B) (l := l) (c := .tensor) (s := p.total) (t := q.total) h ih
  · change OrTree (Tree ι A) (Tree ι B) at t
    cases t with
    | left x =>
      let a : Val ι := ⟨A,x⟩
      exact Build.left (a := a) B (ih (a :: l)
        (Nat.add_lt_add_right (weight_left a B) _) (Raw.unLeft (a := a) (B := B) h) (by simp))
    | right y =>
      let b : Val ι := ⟨B,y⟩
      exact Build.right (b := b) A (ih (b :: l)
        (Nat.add_lt_add_right (weight_right A b) _) (Raw.unRight (b := b) (A := A) h) (by simp))
    | both x y =>
      let a : Val ι := ⟨A,x⟩
      let b : Val ι := ⟨B,y⟩
      have e : cost (a :: b :: l) < cost (both a b :: l) := by
        simp only [cost_cons]
        have := weight_both a b
        omega
      exact Build.both (a := a) (b := b)
        (ih _ e (Raw.unBoth (a := a) (b := b) h) (by simp))

lemma pair_build (n : ℕ) (s : Bool) (i : ι) : Build [atom n s i,atom n (!s) i] := by
  cases s
  · exact build_ax n i
  · exact (build_ax n i).perm (List.Perm.swap _ _ _)

lemma pair_closed (n : ℕ) (s : Bool) (i : ι) : Paired name [atom n s i,atom n (!s) i] := by
  intro u hu _
  simp only [bag_cons,toks_atom,bag_nil,add_zero,Multiset.mem_add,Multiset.mem_singleton] at *
  rcases hu with rfl|rfl <;> simp [Ports.flip]

lemma literal_base (h : Raw name l) (ih : Smaller name l)
    (ne : l ≠ []) (all : ∀ v ∈ l, Literal v) : Build l := by
  obtain _|⟨v,l⟩ := l
  · contradiction
  rcases all v (by simp) with ⟨n,s,i,rfl⟩|⟨i,rfl⟩
  · have m : (i,s) ∈ bag (atom n s i :: l) := by simp
    have g := h.paired _ m (by simp [h.head.atom_name])
    have k : (i,!s) ∈ bag l := by simpa [Ports.flip] using g
    obtain ⟨v,hv,x⟩ := bag_mem.mp k
    have lt : ∃ n' s' i', v = atom n' s' i' := by
      refine (all v (List.mem_cons_of_mem _ hv)).resolve_right ?_
      rintro ⟨j,rfl⟩
      have e := (h.tail _ hv).truth_name
      rw [toks_truth,Multiset.mem_singleton] at x
      have d := (Prod.mk.inj x).1
      have g := h.head.atom_name
      rw [d,e] at g
      contradiction
    obtain ⟨n',s',i',rfl⟩ := lt
    rw [toks_atom,Multiset.mem_singleton] at x
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj x
    have e := Option.some.inj (h.head.atom_name.symm.trans (h.tail _ hv).atom_name)
    subst n'
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hv
    have r : (atom n s i :: (p ++ atom n (!s) i :: q)).Perm
        ([atom n s i,atom n (!s) i] ++ (p ++ q)) := List.Perm.cons _ List.perm_middle
    have j := ih.perm r
    apply Build.perm _ r.symm
    by_cases z : p ++ q = []
    · rw [z,List.append_nil]
      exact pair_build _ _ _
    apply (pair_build n s i).mix
    apply j _ _ ((h.perm r).mixTail (pair_closed n s i)) z
    change cost (p ++ q) < weight (atom n s i) + (weight (atom n (!s) i) + cost (p ++ q))
    have := weight_pos (atom n s i)
    omega

  · by_cases z : l = []
    · subst l
      exact build_one i
    have closed : Paired name [truth i] := by
      intro u m
      simp only [bag_cons,bag_nil,add_zero,toks_truth,Multiset.mem_singleton] at m
      subst u
      simp [h.head.truth_name]
    exact (build_one i).mix (ih l (by rw [cost_cons]; have := weight_pos (truth i); omega)
      (h.mixTail (l := [truth i]) closed) z)

/-- Sequentialization uses only the structural conditions on a raw forest. -/
theorem build_of_raw (h : Raw name l) (ne : l ≠ []) : Build l := by
  suffices ∀ n, ∀ l : List (Val ι), cost l = n → Raw name l → l ≠ [] → Build l from
    this _ _ rfl h ne
  clear h ne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l e h ne
    have j : Smaller name l := fun m lt => ih (cost m) (lt.trans_eq e) m rfl
    by_cases f : Frontier l
    · by_cases tn : (tensors l).Nonempty
      · obtain ⟨a,b,r,s,pm,u,v⟩ := split_tensor h f tn
        have lt := cost_and a b r s
        have ja := j.perm pm
        exact ((ja _ (by omega : cost (a :: r) < _) u (by simp)).tensor
          (ja _ (by omega : cost (b :: s) < _) v (by simp))).perm pm.symm
      apply literal_base h j ne
      intro v m
      exact (f v m).resolve_right (fun g => tn ⟨v,m,g⟩)
    · unfold Frontier at f
      obtain ⟨v,n⟩ := not_forall.mp f
      obtain ⟨m,b⟩ := not_imp.mp n
      obtain ⟨p,q,rfl⟩ := List.append_of_mem m
      exact (reduce_head (h.perm List.perm_middle) (j.perm List.perm_middle) b).perm
        List.perm_middle.symm

/-- Labels are injective and their image consists of precisely the active wires. -/
theorem sequentialize {Γ : Seq} (n : Net ι Γ) (h : Raw name (vals n)) (ne : vals n ≠ []) :
    ∃ (p : Deriv Γ) (f : p.Wire → ι), Function.Injective f ∧ annotate p f = n ∧
      ∀ u ∈ bag (vals n), u.1 ∈ Set.range f := by
  obtain ⟨p,f,rfl⟩ := (build_vals n).mp (build_of_raw h ne)
  exact ⟨p,f,injective_of_bag _ _ h.distinct,rfl,fun u => mem_annotate p f⟩

theorem expansion_of_raw {Γ : Seq} (n : Net ι Γ) (h : Raw name (vals n))
    (ne : vals n ≠ []) (all : ∀ i, (i,false) ∈ bag (vals n)) : IsExpansionNet n := by
  obtain ⟨p,f,i,e,m⟩ := sequentialize n h ne
  have s : Function.Surjective f := fun w => m (w,false) (all _)
  exact ⟨p,Equiv.ofBijective f ⟨i,s⟩,e⟩

end PWS.LKStar.Units.Image
