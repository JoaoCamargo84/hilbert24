import ProofsWithoutSyntax.LKStarShortestTable

/-!
# Coverage despite removal of dominated costs
-/
namespace PWS.LKStar.Shortest.DP
open Perm Weak Weak.Full Image Cell PWS.LKStar.Formula

variable {s : Mode} {K : Stock} {c : Cell} {k h : ℕ} {p : FPT}

def CoversAt (s : Mode) (h : ℕ) (K : Stock) (p : FPT) :=
  ∃ c k, (c,k) ∈ table s h K ∧ Shows p c ∧ k ≤ size p

lemma retain (i : Shows p c) (b : k ≤ size p)
    (a : (c,k) ∈ step s K (table s h (grow K))) : CoversAt s (h+1) K p := by
  obtain ⟨l,e,f⟩ := trim_le a
  exact ⟨c,l,by rw [table]; exact f,i,e.trans b⟩

lemma valid_pos (o : p.Ordinary) : 0 < size p := by
  cases p <;> simp_all [FPT.Ordinary,size]

/-- Every proof of cost at most h is represented up to bijective
wire labels by a retained state of cost at most that of the proof.
A retention step does not need to preserve the derivation. -/
theorem table_covers (v : Valid s p) (b : size p ≤ h) (e : stocks K p.concl) :
    CoversAt s h K p := by
  induction h generalizing p K with
  | zero => exact False.elim ((Nat.not_lt_of_ge b) (valid_pos v.2.1))
  | succ h ih =>
    obtain ⟨w,o,j,m⟩ := v
    cases p with
    | star | mark => cases o
    | ax x y a =>
      have d : x ≠ y := w
      have l := e x (lit a false) (by simp [FPT.concl,axOp])
      have r := e y (lit a true) (by simp [FPT.concl,axOp,d.symm])
      exact retain (initial_ax x y a) (le_refl _) (step_mem.mpr
        (.inl ⟨_,l,_,r,⟨d,.inl ⟨a,rfl⟩⟩,rfl⟩))
    | ident x y A =>
      have l := e x A (by simp [FPT.concl,axOp])
      have r := e y A.dual (by simp [FPT.concl,axOp,w.2.symm])
      exact retain (initial_id x y A) (le_refl _) (step_mem.mpr
        (.inl ⟨_,l,_,r,⟨w.2,.inr ⟨j,w.1⟩⟩,rfl⟩))
    | wk x A p =>
      have t := e x A (by simp [FPT.concl,addRoot])
      obtain ⟨c,k,a,i,l⟩ := ih (p:=p) ⟨w.1,o,j,m⟩ (Nat.le_of_succ_le_succ b)
        (stocks_wk (x:=x) (A:=A) e w.2)
      have z : c.seq x = none := by rw [← i.1]; exact w.2
      exact retain (i.blank x A) (Nat.succ_le_succ l) (step_mem.mpr
        (.inr ⟨_,a,.inl (.inl ⟨_,t,z,rfl⟩)⟩))
    | un r x p =>
      obtain ⟨t,u⟩ := stocks_un (x:=x) (r:=r) e w.2.1 w.2.2
      obtain ⟨c,k,a,i,l⟩ := ih (p:=p) ⟨w.1,o,j.1,m⟩ (Nat.le_of_succ_le_succ b) u
      have z : UnaryOK s x r c := by
        rw [UnaryOK,← i.1]
        exact ⟨w.2.1,w.2.2,j.2⟩
      exact retain (i.unary x r) (Nat.succ_le_succ l) (step_mem.mpr
        (.inr ⟨_,a,.inl (.inr ⟨_,t,z,rfl⟩)⟩))
    | mix p q =>
      have f : s.mix = true := m.resolve_right (by simp [fMixes])
      obtain ⟨l,r⟩ := stocks_split e w.2.2
      rw [size] at b
      obtain ⟨c,k,a,i,u⟩ := ih (p:=p) ⟨w.1,o.1,j.1,.inl f⟩ (by omega) (stocks_grow l)
      obtain ⟨d,n,g,z,t⟩ := ih (p:=q) ⟨w.2.1,o.2,j.2,.inl f⟩ (by omega) (stocks_grow r)
      have dis : Perm.Disj c.seq d.seq := by rw [← i.1,← z.1]; exact w.2.2
      exact retain (i.join z) (Nat.succ_le_succ (Nat.add_le_add u t)) (step_mem.mpr
        (.inr ⟨_,a,.inr ⟨_,g,.inl ⟨⟨f,dis⟩,rfl⟩⟩⟩))
    | and x p q =>
      obtain ⟨hp,hq,b₀,b₁,e₀,e₁,dis⟩ := w
      obtain ⟨⟨A,y⟩,l,r⟩ := stocks_and (x:=x) e dis b₀ b₁ e₀ e₁
      have pair : Allows s.mix (fMixes p) ∧ Allows s.mix (fMixes q) := by
        rcases m with t|t
        · exact ⟨.inl t,.inl t⟩
        · rw [fMixes] at t
          exact ⟨.inr (by omega),.inr (by omega)⟩
      rw [size] at b
      obtain ⟨c,k,a,i,u⟩ := ih (p:=p) ⟨hp,o.1,j.1,pair.1⟩ (by omega) l
      obtain ⟨d,n,g,z,t⟩ := ih (p:=q) ⟨hq,o.2,j.2,pair.2⟩ (by omega) r
      have f : ForkOK x c d := by
        rw [ForkOK,← i.1,← z.1]
        exact ⟨b₀,b₁,e₀,e₁,dis⟩
      exact retain (i.fork z x) (Nat.succ_le_succ (Nat.add_le_add u t)) (step_mem.mpr
        (.inr ⟨_,a,.inr ⟨_,g,.inr ⟨_,y,f,rfl⟩⟩⟩))

end PWS.LKStar.Shortest.DP
