import ProofsWithoutSyntax.LKStarUnitAnnals

/-! The canonical embedding of unit-free syntax. The original occurrence slots, literal signs and axiom names survive exchange and concatenation. -/

namespace PWS.LKStar.Units.UnitFree

variable {Γ Δ : LKStar.Seq} {A : LKStar.Formula} {ι κ : Type}

def formula : LKStar.Formula → Formula
  | .lit n b => .lit n b
  | .conj A B => .conj (formula A) (formula B)
  | .disj A B => .disj (formula A) (formula B)

abbrev seq (Γ : LKStar.Seq) := Γ.map formula

theorem toFm_formula (A : LKStar.Formula) : toFm (formula A) = LKStar.toFm A := by
  induction A with
  | lit n b => cases b <;> rfl
  | conj _ _ h k | disj _ _ h k => simp only [formula,toFm,LKStar.toFm,h,k]

theorem target (Γ : LKStar.Seq) : seqGraph (seq Γ) = LKStar.seqGraph Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp only [seq,List.map_cons,seqGraph,LKStar.seqGraph,toFm_formula] at *
                   rw [ih]

def swap : {Γ Δ : LKStar.Seq} → LKStar.Swap Γ Δ → Swap (seq Γ) (seq Δ)
  | _, _, .here => .here
  | _, _, .keep s => .keep (swap s)

def can : {A : LKStar.Formula} → LKStar.Contractible A → Contractible (formula A)
  | _, .atom => .atom
  | _, .tensor => .tensor

def drawing : {Γ : LKStar.Seq} → LKStar.CP ι Γ → CP ι (seq Γ)
  | [], _ => ()
  | _ :: _, d => (d.1, drawing d.2)

theorem drawing_injective : Function.Injective (drawing (ι := ι) (Γ := Γ)) := by
  induction Γ with
  | nil => exact fun _ _ _ => rfl
  | cons a Γ ih =>
    intro x y h
    have he := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    exact Prod.ext he (ih ht)

theorem flatten_drawing (d : LKStar.CP ι Γ) : flatten (drawing d) = LKStar.flatten d := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg (Graph.fork false d.1) (ih d.2)

private lemma exchange (s : LKStar.Swap Γ Δ) (d : LKStar.CP ι Γ) :
    Forest.exchange (swap s) (drawing d) = drawing (LKStar.Forest.exchange s d) := by
  induction s with
  | here => rfl
  | keep _ ih => exact congrArg (Prod.mk _) (ih d.2)

structure Named (Γ : Seq) (α : Type) where
  proof : Deriv Γ
  wire : proof.Wire ≃ α

def trace {Γ : Seq} {α : Type} (p : Named Γ α) (f : α → ι) : CP ι Γ :=
  direct p.proof (f ∘ p.wire)

private def align {Γ Δ : Seq} {α : Type} (h : Γ = Δ) (p : Named Γ α) : Named Δ α :=
  h ▸ p

private def transport {Γ Δ : Seq} (h : Γ = Δ) (d : CP ι Γ) : CP ι Δ := h ▸ d

private lemma trace_align {Γ Δ : Seq} {α : Type} (h : Γ = Δ) (p : Named Γ α) (f : α → ι) :
    trace (align h p) f = transport h (trace p f) := by cases h; rfl

private lemma transport_cons {Γ Δ : Seq} {a : Formula} (h : Γ = Δ) (g : Graph ι) (d : CP ι Γ) :
    transport (congrArg (List.cons a) h) (g,d) = (g,transport h d) := by cases h; rfl

private lemma append (d : LKStar.CP ι Γ) (e : LKStar.CP ι Δ) :
    transport (List.map_append (f := formula) (l₁ := Γ) (l₂ := Δ)).symm
      (Forest.append (drawing d) (drawing e)) = drawing (LKStar.Forest.append d e) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    exact (transport_cons (a := formula a) (List.map_append (f := formula) (l₁ := Γ) (l₂ := Δ)).symm d.1 (Forest.append (drawing d.2) (drawing e))).trans
      (congrArg (Prod.mk _) (ih d.2))

def embedNamed : {Γ : LKStar.Seq} → (p : LKStar.Deriv Γ) → Named (seq Γ) p.Wire
  | _, .ax a => ⟨.ax a,Equiv.refl _⟩
  | _, .ex s p => ⟨.ex (swap s) (embedNamed p).proof,(embedNamed p).wire⟩
  | _, .or₀ B p => ⟨.or₀ (formula B) (embedNamed p).proof,(embedNamed p).wire⟩
  | _, .or₁ A p => ⟨.or₁ (formula A) (embedNamed p).proof,(embedNamed p).wire⟩
  | _, .or₂ p => ⟨.or₂ (embedNamed p).proof,(embedNamed p).wire⟩
  | _, .ctr c p => ⟨.ctr (can c) (embedNamed p).proof,(embedNamed p).wire⟩
  | _, @LKStar.Deriv.mix Γ Δ p q =>
    align (List.map_append (f := formula) (l₁ := Γ) (l₂ := Δ)).symm
      ⟨.mix (embedNamed p).proof (embedNamed q).proof,
        Equiv.sumCongr (embedNamed p).wire (embedNamed q).wire⟩
  | _, @LKStar.Deriv.and Γ Δ A B p q =>
    align (congrArg (List.cons (Formula.conj (formula A) (formula B)))
      (List.map_append (f := formula) (l₁ := Γ) (l₂ := Δ)).symm)
      ⟨.and (embedNamed p).proof (embedNamed q).proof,
        Equiv.sumCongr (embedNamed p).wire (embedNamed q).wire⟩

abbrev embed (p : LKStar.Deriv Γ) := (embedNamed p).proof
abbrev wires (p : LKStar.Deriv Γ) : (embed p).Wire ≃ p.Wire := (embedNamed p).wire

theorem trace_embed (p : LKStar.Deriv Γ) (f : p.Wire → ι) :
    trace (embedNamed p) f = drawing (LKStar.direct p f) := by
  induction p with
  | ax => rfl
  | ex s p ih => exact (congrArg (Forest.exchange (swap s)) (ih f)).trans (exchange s _)
  | or₀ _ p ih | or₁ _ p ih | or₂ p ih | ctr _ p ih =>
    change p.Wire → ι at f
    simp only [trace, embedNamed, direct, LKStar.direct,drawing]
    unfold trace at ih
    erw [ih f]
    rfl
  | mix p q ih ik =>
    change p.Wire ⊕ q.Wire → ι at f
    erw [embedNamed, trace_align]
    simp only [trace, direct,LKStar.direct]
    unfold trace at ih ik
    erw [ih (f ∘ Sum.inl), ik (f ∘ Sum.inr)]
    exact append _ _
  | @and Γ Δ A B p q ih ik =>
    change p.Wire ⊕ q.Wire → ι at f
    erw [embedNamed, trace_align]
    simp only [trace,direct,LKStar.direct]
    unfold trace at ih ik
    erw [ih (f ∘ Sum.inl), ik (f ∘ Sum.inr)]
    let x := LKStar.direct p (f ∘ Sum.inl)
    let y := LKStar.direct q (f ∘ Sum.inr)
    exact (transport_cons (a := Formula.conj (formula A) (formula B))
      (List.map_append (f := formula) (l₁ := Γ) (l₂ := Δ)).symm
      (Graph.fork true x.1 y.1) (Forest.append (drawing x.2) (drawing y.2))).trans
      (congrArg (Prod.mk _) (append x.2 y.2))

theorem I_embed (p : LKStar.Deriv Γ) :
    Forest.map (fun _ => Graph.rename (wires p)) (I (embed p)) = drawing (LKStar.I p) :=
  (direct_rename (wires p) (embed p) id).trans (trace_embed p id)

theorem records_embed (p : LKStar.Deriv Γ) :
    (flatten (I (embed p))).rename (wires p) = LKStar.flatten (LKStar.I p) := by
  rw [← flatten_rename,I_embed,flatten_drawing]

end PWS.LKStar.Units.UnitFree
