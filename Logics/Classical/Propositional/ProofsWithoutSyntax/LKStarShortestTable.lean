import ProofsWithoutSyntax.LKStarShortestStock
import ProofsWithoutSyntax.LKStarShortestCell

/-!
# Finite dynamic program for least cost

Each round keeps at most one cost per labelled drawing state. Intermediate
states have no hub condition. All comparisons to the specified proof
are made only after completing the given target.
-/
noncomputable section
open scoped Classical
namespace PWS.LKStar.Shortest.DP
open Perm Weak Weak.Full Image Cell

abbrev Table := Finset (Cell × ℕ)

def emit (P : Prop) (c : Cell) (k : ℕ) : Table :=
  if P then {(c,k)} else ∅

def step (s : Mode) (K : Stock) (R : Table) : Table :=
  (K.biUnion fun a => K.biUnion fun b =>
    emit (InitOK s a.1 b.1 a.2) (initial a.1 b.1 a.2) 1) ∪
  (R.biUnion fun u =>
    (K.biUnion fun a => emit (u.1.seq a.1 = none) (blank a.1 a.2 u.1) (u.2+1)) ∪
    ((actions K).biUnion fun a =>
      emit (UnaryOK s a.1 a.2 u.1) (unary a.1 a.2 u.1) (u.2+1)) ∪
    (R.biUnion fun v =>
      emit (s.mix = true ∧ Perm.Disj u.1.seq v.1.seq) (Cell.join u.1 v.1) (u.2+v.2+1) ∪
      K.biUnion fun a =>
        emit (ForkOK a.1 u.1 v.1) (fork a.1 u.1 v.1) (u.2+v.2+1)))

def trim (R : Table) : Table :=
  R.filter fun w => ∀ v ∈ R, v.1 = w.1 → w.2 ≤ v.2

def table (s : Mode) : ℕ → Stock → Table
  | 0, _ => ∅
  | h+1, K => trim (step s K (table s h (grow K)))

variable {s : Mode} {K : Stock} {R : Table} {c d : Cell} {n m h : ℕ}
  {x y : Addr} {A B : Formula} {r : URule} {p q : FPT}

lemma emit_mem {P : Prop} {e : Cell × ℕ} : e ∈ emit P c n ↔ P ∧ e = (c,n) := by
  unfold emit
  split <;> simp_all

lemma step_mem {e : Cell × ℕ} :
    e ∈ step s K R ↔
      (∃ a ∈ K, ∃ b ∈ K, InitOK s a.1 b.1 a.2 ∧ e = (initial a.1 b.1 a.2,1)) ∨
      ∃ u ∈ R,
        ((∃ a ∈ K, u.1.seq a.1 = none ∧ e = (blank a.1 a.2 u.1,u.2+1)) ∨
         (∃ a ∈ actions K, UnaryOK s a.1 a.2 u.1 ∧ e = (unary a.1 a.2 u.1,u.2+1))) ∨
        ∃ v ∈ R, ((s.mix = true ∧ Perm.Disj u.1.seq v.1.seq) ∧
            e = (Cell.join u.1 v.1,u.2+v.2+1)) ∨
          (∃ a ∈ K, ForkOK a.1 u.1 v.1 ∧ e = (fork a.1 u.1 v.1,u.2+v.2+1)) := by
  simp only [step,Finset.mem_union,Finset.mem_biUnion,emit_mem]

lemma trim_le (e : (c,n) ∈ R) : ∃ k ≤ n, (c,k) ∈ trim R := by
  let T := R.filter fun w => w.1 = c
  have m : (c,n) ∈ T := Finset.mem_filter.mpr ⟨e,rfl⟩
  obtain ⟨⟨d,k⟩,b,l⟩ := Finset.exists_min_image T Prod.snd ⟨_,m⟩
  obtain ⟨a,g⟩ := Finset.mem_filter.mp b
  change d = c at g
  subst d
  exact ⟨k,l _ m,Finset.mem_filter.mpr ⟨a,fun v i z => l _ (Finset.mem_filter.mpr ⟨i,z⟩)⟩⟩

lemma unique_cost (a : (c,n) ∈ trim R) (b : (c,m) ∈ trim R) : n = m := by
  obtain ⟨x,l⟩ := Finset.mem_filter.mp a
  obtain ⟨y,k⟩ := Finset.mem_filter.mp b
  exact Nat.le_antisymm (l _ y rfl) (k _ x rfl)

def Sound (s : Mode) (R : Table) :=
  ∀ e ∈ R, ∃ p : FPT, Valid s p ∧ Shows p e.1 ∧ size p = e.2

lemma step_sound (g : Sound s R) : Sound s (step s K R) := by
  intro e input
  rcases step_mem.mp input with ⟨u,_,v,_,l,rfl⟩|⟨u,i,t⟩
  · exact valid_init l
  obtain ⟨p,h,j,k⟩ := g _ i
  rcases t with (⟨a,_,b,rfl⟩|⟨a,_,b,rfl⟩)|⟨v,w,d⟩
  · exact ⟨_,valid_wk h j b a.2,j.blank ..,congrArg Nat.succ k⟩
  · exact ⟨_,valid_un h j b,j.unary ..,congrArg Nat.succ k⟩
  obtain ⟨q,l,f,z⟩ := g _ w
  rcases d with ⟨⟨m,b⟩,rfl⟩|⟨a,_,b,rfl⟩
  · exact ⟨_,valid_join h l j f m b,j.join f,congrArg Nat.succ (congrArg₂ Nat.add k z)⟩
  · exact ⟨_,valid_fork h l j f b,j.fork f _,congrArg Nat.succ (congrArg₂ Nat.add k z)⟩

theorem table_sound (s : Mode) (h : ℕ) (K : Stock) : Sound s (table s h K) := by
  induction h generalizing K with
  | zero => simp [table,Sound]
  | succ h ih =>
    intro e a
    rw [table] at a
    exact step_sound (K:=K) (ih (grow K)) _ (Finset.mem_filter.mp a).1

end PWS.LKStar.Shortest.DP
