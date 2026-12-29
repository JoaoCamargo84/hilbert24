import ProofsWithoutSyntax.LKStarShortestRules

/-!
# Drawing states, including the uncollected part

A state stores the forest of formulas, a number of wires and the
labelled lax drawing. It contains no tree of rule applications.
Use consecutive labels for the two inputs of a binary operation.
-/
noncomputable section
namespace PWS.LKStar.Shortest.DP
open Perm Weak Weak.Full Image PWS.LKStar.Formula

structure Cell where
  seq : ASeq
  wires : ℕ
  ink : Drawing (Fin wires)

namespace Cell

def initial (x y : Addr) (A : Formula) : Cell :=
  let f := Fintype.equivFin (Leaf A)
  ⟨axOp x y A A.dual,_,axOp x y (idPos A f) (idNeg A f)⟩

def blank (x : Addr) (A : Formula) (c : Cell) : Cell :=
  ⟨addRoot x A c.seq,_,addRoot x .empty c.ink⟩

def unary (x : Addr) (r : URule) (c : Cell) : Cell :=
  ⟨unOp r x (r.fseq x c.seq) c.seq,_,unOp r x (r.graph x c.ink) c.ink⟩

def number (c d : Cell) := Fintype.equivFin (Fin c.wires ⊕ Fin d.wires)
def lhs (c d : Cell) := renameD (number c d ∘ Sum.inl) c.ink
def rhs (c d : Cell) := renameD (number c d ∘ Sum.inr) d.ink

def join (c d : Cell) : Cell :=
  ⟨mixOp c.seq d.seq,_,mixOp (lhs c d) (rhs c d)⟩

def fork (x : Addr) (c d : Cell) : Cell :=
  ⟨andOp x (andSeq x c.seq d.seq) c.seq d.seq,_,
   andOp x (andV (Graph.fork true) x (lhs c d) (rhs c d)) (lhs c d) (rhs c d)⟩

def InitOK (s : Mode) (x y : Addr) (A : Formula) :=
  x ≠ y ∧ ((∃ a, A = lit a false) ∨ (s.full = true ∧ Compound A))

def UnaryOK (s : Mode) (x : Addr) (r : URule) (c : Cell) :=
  r.fseq x c.seq ≠ none ∧ c.seq x = none ∧ permits s r x c.seq

def ForkOK (x : Addr) (c d : Cell) :=
  c.seq (0::x) ≠ none ∧ d.seq (1::x) ≠ none ∧
    c.seq x = none ∧ d.seq x = none ∧ Perm.Disj c.seq d.seq

end Cell

open Cell
variable {p q : FPT} {x y : Addr} {c d : Cell} {r : URule} {A : Formula} {s : Mode}

/-- Only the correctness proof relates states to derivations. -/
def Shows (p : FPT) (c : Cell) :=
  p.concl = c.seq ∧ ∃ e : p.Wire ≃ Fin c.wires, Full.lax p e = c.ink

lemma initial_ax (x y : Addr) (a : ℕ) :
    Shows (.ax x y a) (initial x y (lit a false)) :=
  ⟨rfl,Fintype.equivFin (Leaf (lit a false)),rfl⟩

lemma initial_id (x y : Addr) (A : Formula) :
    Shows (.ident x y A) (initial x y A) := ⟨rfl,Fintype.equivFin (Leaf A),rfl⟩

lemma Shows.blank (h : Shows p c) (x : Addr) (A : Formula) :
    Shows (.wk x A p) (Cell.blank x A c) := by
  obtain ⟨b,e,f⟩ := h
  refine ⟨by simp only [FPT.concl,b,Cell.blank],e,?_⟩
  change addRoot x .empty (Full.lax p e) = _
  rw [f]
  rfl

lemma Shows.unary (h : Shows p c) (x : Addr) (r : URule) :
    Shows (.un r x p) (Cell.unary x r c) := by
  obtain ⟨b,e,f⟩ := h
  refine ⟨by simp only [FPT.concl,b,Cell.unary],e,?_⟩
  change unOp r x (r.graph x (Full.lax p e)) (Full.lax p e) = _
  rw [f]
  rfl

lemma rename_ink {ι κ : Type} {f : p.Wire → ι} {M : Drawing ι}
    (a : Full.lax p f = M) (j : ι → κ) : Full.lax p (j ∘ f) = renameD j M := by
  subst M
  funext z
  exact Full.lax_comp p f j z

lemma Shows.join (h : Shows p c) (i : Shows q d) : Shows (.mix p q) (Cell.join c d) := by
  obtain ⟨b,e,f⟩ := h
  obtain ⟨a,j,g⟩ := i
  refine ⟨by simp only [FPT.concl,b,a,Cell.join],(Equiv.sumCongr e j).trans (number c d),?_⟩
  change mixOp (Full.lax p ((number c d ∘ Sum.inl) ∘ e))
    (Full.lax q ((number c d ∘ Sum.inr) ∘ j)) = _
  rw [rename_ink f,rename_ink g]
  rfl

lemma Shows.fork (h : Shows p c) (i : Shows q d) (x : Addr) :
    Shows (.and x p q) (Cell.fork x c d) := by
  obtain ⟨b,e,f⟩ := h
  obtain ⟨a,j,g⟩ := i
  refine ⟨by simp only [FPT.concl,b,a,Cell.fork],(Equiv.sumCongr e j).trans (number c d),?_⟩
  let L := Full.lax p ((number c d ∘ Sum.inl) ∘ e)
  let R := Full.lax q ((number c d ∘ Sum.inr) ∘ j)
  change andOp x (andV (Graph.fork true) x L R) L R = _
  unfold L R
  rw [rename_ink f,rename_ink g]
  rfl

lemma valid_init (h : InitOK s x y A) :
    ∃ p, Valid s p ∧ Shows p (initial x y A) ∧ size p = 1 := by
  obtain ⟨e,⟨a,rfl⟩|⟨b,g⟩⟩ := h
  · exact ⟨.ax x y a,⟨e,trivial,trivial,.inr rfl⟩,initial_ax ..,rfl⟩
  · exact ⟨.ident x y A,⟨⟨g,e⟩,trivial,b,.inr rfl⟩,initial_id ..,rfl⟩

lemma valid_wk (v : Valid s p) (h : Shows p c) (e : c.seq x = none) (A : Formula) :
    Valid s (.wk x A p) :=
  ⟨⟨v.1,by rw [h.1]; exact e⟩,v.2.1,v.2.2⟩

lemma valid_un (v : Valid s p) (h : Shows p c) (e : UnaryOK s x r c) :
    Valid s (.un r x p) := by
  rw [UnaryOK,← h.1] at e
  exact ⟨⟨v.1,e.1,e.2.1⟩,v.2.1,⟨v.2.2.1,e.2.2⟩,v.2.2.2⟩

lemma valid_join (v : Valid s p) (w : Valid s q) (h : Shows p c) (i : Shows q d)
    (m : s.mix = true) (e : Perm.Disj c.seq d.seq) : Valid s (.mix p q) :=
  ⟨⟨v.1,w.1,by rw [h.1,i.1]; exact e⟩,⟨v.2.1,w.2.1⟩,⟨v.2.2.1,w.2.2.1⟩,.inl m⟩

lemma valid_fork (v : Valid s p) (w : Valid s q) (h : Shows p c) (i : Shows q d)
    (e : ForkOK x c d) : Valid s (.and x p q) := by
  unfold ForkOK at e
  rw [← h.1,← i.1] at e
  refine ⟨⟨v.1,w.1,e⟩,⟨v.2.1,w.2.1⟩,⟨v.2.2.1,w.2.2.1⟩,?_⟩
  by_cases j : s.mix = true
  · exact .inl j
  · exact .inr (by rw [fMixes,v.2.2.2.resolve_left j,w.2.2.2.resolve_left j])

end PWS.LKStar.Shortest.DP
