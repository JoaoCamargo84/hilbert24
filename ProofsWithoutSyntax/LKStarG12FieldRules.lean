import ProofsWithoutSyntax.LKStarG12FieldRot

/-! # c3: marks that pass other rules, for sets of roots

These schemes hold for every choice in which a mark does not look at the forgotten sets. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Field.Fd

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak (addRoot)
open PWS.LKStar.Syn.Need (i₀ i₁)

variable {κ τ : Type} {M : Fd κ τ} {p q t : MPT} {x y z : Addr} {A B : Formula} {r r' : URule}
  {u v w s : Fs κ τ} {k : κ}

lemma b_un_ne (n : z ≠ x) (a : z ≠ i₀ r::x) (b : z ≠ i₁ r::x) : (M.un r x u).b z = u.b z :=
  funext fun _ => propext ((mem_un n).trans (and_iff_left ⟨a,b⟩))

/-- A mark on an independent root passes a unary rule. -/
lemma mark_un (h : MGood (.mark y (.un r x p))) (n : y ≠ x) :
    M.eval (.mark y (.un r x p)) s ↔ M.eval (.un r x (.mark y p)) s := by
  have k (d : ℕ) : y ≠ d::x := by rintro rfl; exact h.1.2 (h.mark.child_none h.mark.un_seq _)
  constructor
  · rintro ⟨⟨u,e,rfl⟩,m⟩
    rw [b_un_ne n (k _) (k _)] at m
    exact ⟨u,⟨e,m⟩,rfl⟩
  · rintro ⟨u,⟨e,m⟩,rfl⟩
    exact ⟨⟨u,e,rfl⟩,by rw [b_un_ne n (k _) (k _)]; exact m⟩

lemma mark_comm : M.eval (.mark y (.mark x p)) s ↔ M.eval (.mark x (.mark y p)) s := and_right_comm

lemma mark_idem : M.eval (.mark x (.mark x p)) s ↔ M.eval (.mark x p) s :=
  ⟨fun k => k.1,fun k => ⟨k,k.2⟩⟩

variable (L : M.Laws) (mk : ∀ {a b}, M.Same a b → (M.marks a ↔ M.marks b))
include L mk

lemma mark_mixL (h : MGood (.mark y (.mix p q))) (a : p.concl y ≠ none) :
    M.eval (.mark y (.mix p q)) s ↔ M.eval (.mix (.mark y p) q) s := by
  have no {v} (f : M.eval q v) := absent L h.mark.mix.2.1 ((h.mark.1.2.2 y).resolve_left a) f
  constructor
  · rintro ⟨⟨u,v,e,f,d,rfl⟩,m⟩
    exact ⟨u,v,⟨e,(mk (same_mix (no f))).mp m⟩,f,d,rfl⟩
  · rintro ⟨u,v,⟨e,m⟩,f,d,rfl⟩
    exact ⟨⟨u,v,e,f,d,rfl⟩,(mk (same_mix (no f))).mpr m⟩

lemma mark_mixR (h : MGood (.mark y (.mix p q))) (a : q.concl y ≠ none) :
    M.eval (.mark y (.mix p q)) s ↔ M.eval (.mix p (.mark y q)) s := by
  have no {v} (f : M.eval p v) := absent L h.mark.mix.1.1 ((h.mark.1.2.2 y).resolve_right a) f
  constructor
  · rintro ⟨⟨u,v,e,f,d,rfl⟩,m⟩
    exact ⟨u,v,e,⟨f,(mk (same_mix' (no e))).mp m⟩,d,rfl⟩
  · rintro ⟨u,v,e,⟨f,m⟩,d,rfl⟩
    exact ⟨⟨u,v,e,f,d,rfl⟩,(mk (same_mix' (no e))).mpr m⟩

lemma mark_andL (h : MGood (.mark y (.and x p q))) (a : p.concl y ≠ none) (n : y ≠ 0::x) :
    M.eval (.mark y (.and x p q)) s ↔ M.eval (.and x (.mark y p) q) s := by
  have w := h.mark
  have nx : y ≠ x := by rintro rfl; exact a w.1.2.2.2.2.1
  have i : Indep y x := (roots_indep w.2 w.and_self h.1.2 nx.symm).symm
  have no {v} (f : M.eval q v) := absent L w.and.2.1 ((w.1.2.2.2.2.2.2 y).resolve_left a) f
  have S {u v} (f : M.eval q v) : M.Same ((M.and x u v).b y) (u.b y) := fun k h => by
    simp [Fs.b,mem_and nx,h,no f k,i.ne_cons]
  constructor
  · rintro ⟨⟨u,v,e,f,d,c,rfl⟩,m⟩
    exact ⟨u,v,⟨e,(mk (S f)).mp m⟩,f,d,c,rfl⟩
  · rintro ⟨u,v,⟨e,m⟩,f,d,c,rfl⟩
    exact ⟨⟨u,v,e,f,d,c,rfl⟩,(mk (S f)).mpr m⟩

lemma mark_andR (h : MGood (.mark y (.and x p q))) (a : q.concl y ≠ none) (n : y ≠ 1::x) :
    M.eval (.mark y (.and x p q)) s ↔ M.eval (.and x p (.mark y q)) s := by
  have w := h.mark
  have nx : y ≠ x := by rintro rfl; exact a w.1.2.2.2.2.2.1
  have i : Indep y x := (roots_indep w.2 w.and_self h.1.2 nx.symm).symm
  have no {v} (f : M.eval p v) := absent L w.and.1.1 ((w.1.2.2.2.2.2.2 y).resolve_right a) f
  have S {u v} (f : M.eval p u) : M.Same ((M.and x u v).b y) (v.b y) := fun k h => by
    simp [Fs.b,mem_and nx,h,no f k,i.ne_cons]
  constructor
  · rintro ⟨⟨u,v,e,f,d,c,rfl⟩,m⟩
    exact ⟨u,v,e,⟨f,(mk (S e)).mp m⟩,d,c,rfl⟩
  · rintro ⟨u,v,e,⟨f,m⟩,d,c,rfl⟩
    exact ⟨⟨u,v,e,f,d,c,rfl⟩,(mk (S e)).mpr m⟩

end PWS.LKStar.G12.Field.Fd
