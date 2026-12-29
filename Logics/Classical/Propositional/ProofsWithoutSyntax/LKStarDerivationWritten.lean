import ProofsWithoutSyntax.LKStarDerivationAnnals
import ProofsWithoutSyntax.LKStarDerivationConnect

/-! # Every addressed proof is written by a list derivation

Fix an ordinary proof tree of full LK over an addressed target, and any
enumeration of this target. There is a cut-free list derivation whose
addressed tree is exactly the given one. So list derivations with cuts
can start from all ordinary addressed proofs, and nothing is changed in
the translation, not even the names of the wires. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula
open Image hiding hit blanks ends
open Compound Cell
open Gentzen
open Perm (Addr ASeq Nice URule axOp unOp andOp mixOp Disj)
open Weak.Full (FPT FProves FGood idt)

variable {A B C : Formula} {L M K : Seq} {p q : Raw} {Γ : ASeq} {x y z : Addr}
  {zs ws xs ys : List Addr} {t s : FPT} {r : URule}

/-! ## The sockets of the premises -/

lemma sockets_un (h : (FPT.un r x t).WF) (e : Enumerates (FPT.un r x t).concl (x::ys)) :
    Enumerates t.concl (r.digits.map (·::x) ++ ys) := by
  obtain ⟨_,f,n⟩ := h
  obtain ⟨d,m⟩ := e
  obtain ⟨nx,dy⟩ := List.nodup_cons.mp d
  have off : ∀ z ∈ ys, z ≠ x ∧ z ∉ r.digits.map (·::x) := by
    intro z hz
    refine ⟨fun e => nx (e ▸ hz),fun k => (m z).mp (List.mem_cons_of_mem _ hz) ?_⟩
    have a : z ≠ x := fun e => nx (e ▸ hz)
    simp only [FPT.concl,unOp,ite_eq_right a,ite_eq_left k]
  refine ⟨List.nodup_append.mpr ⟨?_,dy,fun a ha b hb e => (off b hb).2 (e ▸ ha)⟩,fun z => ?_⟩
  · refine List.Nodup.map (fun a b e => (List.cons.inj e).1) ?_
    cases r <;> simp [URule.digits]
  rw [List.mem_append]
  constructor
  · rintro (k|k)
    · exact URule.finput_ne_none f k
    · obtain ⟨a,b⟩ := off z k
      have c := (m z).mp (List.mem_cons_of_mem _ k)
      simpa only [FPT.concl,unOp,ite_eq_right a,ite_eq_right b] using c
  · intro k
    by_cases b : z ∈ r.digits.map (·::x)
    · exact .inl b
    have a : z ≠ x := fun e => k (e ▸ n)
    refine .inr ((List.mem_cons.mp ((m z).mpr ?_)).resolve_left a)
    simpa only [FPT.concl,unOp,ite_eq_right a,ite_eq_right b] using k

lemma sockets_mix (d : Disj t.concl s.concl) (e : Enumerates t.concl xs)
    (f : Enumerates s.concl ys) : Enumerates (FPT.mix t s).concl (xs ++ ys) := by
  refine ⟨List.nodup_append.mpr ⟨e.1,f.1,fun a ha b hb k => ?_⟩,fun z => ?_⟩
  · subst k
    exact (d a).elim ((e.2 a).mp ha) ((f.2 a).mp hb)
  · rw [List.mem_append,e.2,f.2]
    simp only [FPT.concl,mixOp,ne_eq,Option.or_eq_none_iff,not_and_or]

lemma sockets_and (h : (FPT.and x t s).WF) (e : Enumerates t.concl ((0::x)::xs))
    (f : Enumerates s.concl ((1::x)::ys)) :
    Enumerates (FPT.and x t s).concl (x::(xs ++ ys)) := by
  obtain ⟨_,_,h₀,h₁,hx,hx',d⟩ := h
  obtain ⟨n₀,e₁⟩ := List.nodup_cons.mp e.1
  obtain ⟨n₁,f₁⟩ := List.nodup_cons.mp f.1
  have el : ∀ z ∈ xs, t.concl z ≠ none := fun z m => (e.2 z).mp (List.mem_cons_of_mem _ m)
  have fl : ∀ z ∈ ys, s.concl z ≠ none := fun z m => (f.2 z).mp (List.mem_cons_of_mem _ m)
  refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨e₁,f₁,fun a ha b hb k => ?_⟩⟩,fun z => ?_⟩
  · rw [List.mem_append]
    rintro (m|m)
    · exact el x m hx
    · exact fl x m hx'
  · subst k
    exact (d a).elim (el a ha) (fl a hb)
  by_cases a : z = x
  · subst z
    have k := Weak.Full.andSeq_live h₀ h₁
    simpa [FPT.concl,andOp] using k
  by_cases b : z = 0::x
  · subst z
    have k : (0::x) ∉ ys := fun m => (d _).elim h₀ (fl _ m)
    simp [FPT.concl,andOp,a,n₀,k]
  by_cases c : z = 1::x
  · subst z
    have k : (1::x) ∉ xs := fun m => (d _).elim (el _ m) h₁
    simp [FPT.concl,andOp,a,n₁,k]
  have u := e.2 z
  have v := f.2 z
  simp only [List.mem_cons,b,c,false_or] at u v
  have k : (FPT.and x t s).concl z = (t.concl z).or (s.concl z) := by
    simp only [FPT.concl,andOp,ite_eq_right a,ite_eq_right b,ite_eq_right c]
  rw [k,List.mem_cons,List.mem_append,u,v]
  simp only [a,false_or,ne_eq,Option.or_eq_none_iff,not_and_or]

/-! ## The derivation -/

/-- It is enough to write the tree at one enumeration. The others only
need an exchange below. -/
lemma turned (h : p.Free K) (n : Nice ws) (e : ws.length = K.length) (c : p.write ws = t)
    (u : Boundary t.concl zs L) : ∃ q : Raw, q.Free L ∧ q.write zs = t := by
  have v : Boundary t.concl ws K := ⟨n,e,by rw [← c]; exact (h.printed n e).eq.symm⟩
  obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm ((List.perm_ext_iff_of_nodup v.enum.1 u.enum.1).mpr
    fun z => (v.enum.2 z).trans (u.enum.2 z).symm)
  obtain rfl := (boundary_act v s).unique u
  exact ⟨.ex s p,.ex s h,by rw [Raw.write,Shuffle.rev_act]; exact c⟩

lemma target_of (g : FGood t) : Target t.concl := ⟨g.2,tree_finite t⟩

/-- A boundary of a good tree with one given socket at the front. -/
lemma front (g : FGood t) (h : t.concl x ≠ none) :
    ∃ ys A M, Boundary t.concl (x::ys) (A::M) := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨ys,e⟩ := enumerate_first (target_of g) a
  obtain ⟨_,u⟩ := Stepwise.boundary_of g.2 e
  obtain ⟨M,rfl⟩ := Stepwise.boundary_head u a
  exact ⟨ys,A,M,u⟩

lemma two_sockets (n : x ≠ y) (A B : Formula) : Enumerates (axOp x y A B) [x,y] := by
  refine ⟨by simpa using n,fun z => ?_⟩
  by_cases k : z = x
  · simp [axOp,k]
  by_cases m : z = y
  · subst m; simp [axOp,k]
  · simp [axOp,k,m]

/-- **Every ordinary proof of an addressed target is written by a cut-free
list derivation, at every enumeration.** The two trees are equal. -/
theorem written (g : FGood t) (o : t.Ordinary) (u : Boundary t.concl zs L) :
    ∃ p : Raw, p.Free L ∧ p.write zs = t := by
  induction t generalizing zs L with
  | ax a b n =>
    have w : Boundary (FPT.ax a b n).concl [a,b] [lit n false,lit n true] := by
      have e : table [a,b] [lit n false,lit n true] = (FPT.ax a b n).concl := rfl
      exact ⟨enum_nice g.2 (two_sockets g.1 _ _),rfl,e⟩
    exact turned (p:=.ax n) (.ax n) w.nice w.len rfl u
  | ident a b A =>
    have w : Boundary (FPT.ident a b A).concl [a,b] [A,A.dual] := by
      have e : table [a,b] [A,A.dual] = (FPT.ident a b A).concl := rfl
      exact ⟨enum_nice g.2 (two_sockets g.1.2 _ _),rfl,e⟩
    refine turned (p:=.ident A) (.ident A) w.nice w.len ?_ u
    have c := g.1.1
    cases A with
    | lit => exact c.elim
    | conj | disj => rfl
  | un r x t i =>
    have live : (FPT.un r x t).concl x ≠ none := by simpa [FPT.concl,unOp] using g.1.2.1
    obtain ⟨ys,C,M,w⟩ := front g live
    have e := sockets_un g.1 w.enum
    obtain ⟨K,v⟩ := Stepwise.boundary_of g.un.2 e
    obtain ⟨p,h,k⟩ := i g.un o v
    cases r with
    | or₀ B =>
      obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp ((e.2 (0::x)).mp (by simp [URule.digits]))
      obtain ⟨M',rfl⟩ := Stepwise.boundary_head v a
      exact turned (p:=.orL B p) (.orL B h) w.nice (by simpa [URule.digits] using v.len)
        (by rw [Raw.write]; exact congrArg _ k) u
    | or₁ A =>
      obtain ⟨B,a⟩ := Option.ne_none_iff_exists'.mp ((e.2 (1::x)).mp (by simp [URule.digits]))
      obtain ⟨M',rfl⟩ := Stepwise.boundary_head v a
      exact turned (p:=.orR A p) (.orR A h) w.nice (by simpa [URule.digits] using v.len)
        (by rw [Raw.write]; exact congrArg _ k) u
    | or₂ =>
      obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp ((e.2 (0::x)).mp (by simp [URule.digits]))
      obtain ⟨M',rfl⟩ := Stepwise.boundary_head v a
      obtain _ | ⟨B,M'⟩ := M'
      · simpa [URule.digits] using v.len
      exact turned (p:=.par p) (.par h) w.nice (by simpa [URule.digits] using v.len)
        (by rw [Raw.write]; exact congrArg _ k) u
    | ctr =>
      obtain ⟨A,a,b⟩ := Weak.Full.fctr_seq_ne_none g.1.2.1
      obtain ⟨M',rfl⟩ := Stepwise.boundary_head v a
      obtain _ | ⟨B,M'⟩ := M'
      · simpa [URule.digits] using v.len
      have m := v.map
      simp only [URule.digits,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.cons.injEq] at m
      obtain rfl : A = B := by
        have c := m.2.1
        rw [b] at c
        exact Option.some.inj c
      exact turned (p:=.ctr p) (.ctr h) w.nice (by simpa [URule.digits] using v.len)
        (by rw [Raw.write]; exact congrArg _ k) u
  | and x t s i j =>
    obtain ⟨g₁,g₂⟩ := g.and
    obtain ⟨xs,A,M,v⟩ := front g₁ g.1.2.2.1
    obtain ⟨ys,B,N,w⟩ := front g₂ g.1.2.2.2.1
    obtain ⟨p,h,k⟩ := i g₁ o.1 v
    obtain ⟨q,f,m⟩ := j g₂ o.2 w
    have e := sockets_and g.1 v.enum w.enum
    have a : xs.length = M.length := by simpa using v.len
    have b : ys.length = N.length := by simpa using w.len
    exact turned (.tensor h f) (enum_nice g.2 e) (by simp [a,b])
      (by rw [Raw.write_tensor a,k,m]) u
  | mix t s i j =>
    obtain ⟨g₁,g₂⟩ := g.mix
    obtain ⟨xs,ex⟩ := enumerate (tree_finite t)
    obtain ⟨ys,ey⟩ := enumerate (tree_finite s)
    obtain ⟨M,v⟩ := Stepwise.boundary_of g₁.2 ex
    obtain ⟨N,w⟩ := Stepwise.boundary_of g₂.2 ey
    obtain ⟨p,h,k⟩ := i g₁ o.1 v
    obtain ⟨q,f,m⟩ := j g₂ o.2 w
    exact turned (.mix h f) (enum_nice g.2 (sockets_mix g.1.2.2 ex ey)) (by simp [v.len,w.len])
      (by rw [Raw.write_mix v.len,k,m]) u
  | wk x A t i =>
    obtain ⟨ys,e⟩ := enumerate (tree_finite t)
    obtain ⟨M,v⟩ := Stepwise.boundary_of g.wk.2 e
    obtain ⟨p,h,k⟩ := i g.wk o v
    have n : x ∉ ys := fun m => (e.2 x).mp m g.1.2
    have f : Enumerates (FPT.wk x A t).concl (x::ys) := by
      refine ⟨List.nodup_cons.mpr ⟨n,e.1⟩,fun z => ?_⟩
      by_cases a : z = x
      · simp [FPT.concl,Weak.addRoot,a]
      · rw [List.mem_cons,e.2]
        simp [FPT.concl,Weak.addRoot,a]
    exact turned (p:=.wk A p) (.wk A h) (enum_nice g.2 f) (by simp [v.len])
      (by rw [Raw.write]; exact congrArg _ k) u
  | star => exact o.elim
  | mark => exact o.elim

/-- The same for proofs of a named target. The addressed tree of the
derivation is the given proof itself. -/
theorem written_paper (P : Paper Γ) (u : Boundary Γ zs L) :
    ∃ (p : Raw) (h : p.Free L), (h.paper u).tree = P.tree := by
  obtain ⟨p,h,e⟩ := written P.proves.good P.ord (P.proves.2.1.symm ▸ u)
  exact ⟨p,h,e⟩

end PWS.LKStar.Derivation
