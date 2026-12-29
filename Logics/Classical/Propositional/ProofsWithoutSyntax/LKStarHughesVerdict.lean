import ProofsWithoutSyntax.LKStarHughesTwin

/-!
# Early collection and G8b on small cuts, by evaluation

`verdict` compares all results with garbage collection before every step with the results
of G8b, for a cut between two derivations. `Trial.agree`, `Trial.partly` and
`Trial.apart` say what its values mean.
-/

noncomputable section

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals strongProof)
open Atomic (StrongAt)
open Linking

/-! ## Cuts between derivations -/

/-- A cut on A between two derivations. A lies at the root [0] of the first conclusion, and
its dual at the root [1] of the second. -/
structure Trial where
  A : Formula
  x : PT
  y : PT

namespace Trial

/-- What is left of the two conclusions. -/
def rest (k : Trial) : ASeq := Eval.residue k.x.concl k.y.concl [0] [1]

/-- Both derivations are Mix-free, and their conclusions meet only in the cut formula. -/
structure Cut (k : Trial) : Prop where
  left : Perm.Proves k.x k.x.concl
  right : Perm.Proves k.y k.y.concl
  free : MixFree.mixes k.x = 0 ∧ MixFree.mixes k.y = 0
  frame : Compound.Frame k.x.concl k.y.concl k.rest [0] [1] k.A
  fin : (Image.rootsOf k.rest).Finite

variable {k : Trial}

/-- Z is a result with garbage collection before every step. -/
def Early (h : k.Cut) (Z : Annals k.rest) : Prop :=
  EliminateEarly h.frame (strongProof h.left) (strongProof h.right) Z

/-- Z is a result of G8b. -/
def Large (h : k.Cut) (Z : Annals k.rest) : Prop :=
  Compound.Reduce h.frame (strongProof h.left) (strongProof h.right) Z

/-- Z is a result with garbage collection at the end. -/
def Late (h : k.Cut) (Z : Annals k.rest) : Prop :=
  EliminateLate h.frame (strongProof h.left) (strongProof h.right) Z

/-- Collection before every step has exactly the results of G8b. -/
def Agree (k : Trial) : Prop := ∃ h : k.Cut, ∀ Z, Early h Z ↔ Large h Z

/-- Some results with collection before every step are results of G8b, and some are not. -/
def Partly (k : Trial) : Prop :=
  ∃ h : k.Cut, (∃ Z, Early h Z ∧ Large h Z) ∧ ∃ Z, Early h Z ∧ ¬ Large h Z

/-- No result with collection before every step is a result of G8b. -/
def Apart (k : Trial) : Prop := ∃ h : k.Cut, ∀ Z, Early h Z → ¬ Large h Z

lemma early_exists (h : k.Cut) : ∃ Z, Early h Z := eliminateEarly_total h.frame h.fin _ _

lemma agree_partly (a : k.Agree) (b : k.Partly) : False := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,_,Z,e,n⟩ := b
  exact n ((a Z).mp e)

lemma agree_apart (a : k.Agree) (b : k.Apart) : False := by
  obtain ⟨h,a⟩ := a
  obtain ⟨_,b⟩ := b
  obtain ⟨Z,e⟩ := early_exists h
  exact b Z e ((a Z).mp e)

lemma partly_apart (a : k.Partly) (b : k.Apart) : False := by
  obtain ⟨_,⟨Z,e,l⟩,_⟩ := a
  obtain ⟨_,b⟩ := b
  exact b Z e l

end Trial

namespace Eval

variable {C : Tab} {G H K : Ctx} {A : Formula} {x y : PT}

/-! ## The setting of a cut -/

/-- The formulas at the cut c on A and at the cuts that arise from it. -/
def plan : Formula → ℕ → Ctx
  | .lit x s, c => [(c,conj (lit x s) (lit x !s))]
  | .conj A B, c => (c,conj (conj A B) (disj A.dual B.dual)) ::
      app (plan A (low c)) (plan B (high c))
  | .disj A B, c => (c,conj (disj A B) (conj A.dual B.dual)) ::
      app (plan A (low c)) (plan B (high c))

/-- The formulas of a cut elimination. The cut is at the root [7] with the code 128. -/
def scheme (A : Formula) (K : Ctx) : ℕ → Formula := look (app K (plan A 128))

def isAt (c : ℕ) (G : Ctx) (A : Formula) : Bool :=
  Option.rec false (fun B => eqv B A) (find c G)

def composite : Formula → Bool
  | .lit _ _ => false
  | _ => true

/-- The conclusions G and H can be cut on A. -/
def ready (A : Formula) (G H K : Ctx) : Bool :=
  cond (cond (flat G) (flat H) false)
    (cond (cond (isAt 1 G A) (isAt 2 H A.dual) false)
      (cond (cond (separate (drop 1 G) (drop 2 H)) (cond (flat K) (find 128 K).isNone false) false)
        (cond (composite A) (cond (cuts (scheme A K) A 128) (forms (scheme A K) K) false) false)
        false) false) false

/-- The two conclusions, if the derivations are correct and can be cut. -/
def setting (k : Trial) : Option (Ctx × Ctx) :=
  Option.rec none (fun G => Option.rec none (fun H =>
    cond (ready k.A G H (remain 1 2 G H)) (some (G,H)) none) (check k.y)) (check k.x)

/-- The tables of all runs, with garbage collection before every step if g is the hub. -/
def play (A : Formula) (x y : PT) (K : Ctx) (g : (ℕ → Formula) → Tab → Tab) : List Tab :=
  runs (scheme A K) (g (scheme A K)) 8 [128] (join 128 1 2 (table x) (table y))

/-- The first leaf in the list that can be the only one of its sign. -/
def seek (G H K : Ctx) (U V : Tab) (l : List (Place × Bool)) : Option Tab :=
  List.rec none (fun q _ r => cond (scarce G H K U V (!q.2) q.1)
    (some (sparse K (!q.2) q.1)) r) l

/-- The table of all results of G8b. -/
def target (A : Formula) (G H K : Ctx) (U V J : Tab) : Option Tab :=
  cond (cond (lone 1 A U) (cond (lone 2 A.dual V) (through 128 J) false) false)
    (some (travel 128 J)) (seek G H K U V (places K))

lemma isAt_spec {c : ℕ} (h : isAt c G A = true) : seqOf G (dec c) = some A := by
  rw [seqOf_dec]
  unfold isAt at h
  cases e : find c G with
  | none => rw [e] at h; cases h
  | some B => rw [e] at h; rw [eqv_iff.mp h]

lemma strong_free {Γ : ASeq} (p : Perm.Proves x Γ) (b : Basic x) : StrongAt (strongProof p) 0 :=
  ⟨x,p,b.free,Image.iso_refl _⟩

lemma seek_spec {U V : Tab} {l : List (Place × Bool)} (h : seek G H K U V l = some C) :
    ∃ s m, scarce G H K U V s m = true ∧ C = sparse K s m := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    change cond (scarce G H K U V (!q.2) q.1) (some (sparse K (!q.2) q.1))
      (seek G H K U V l) = _ at h
    cases t : scarce G H K U V (!q.2) q.1 <;> rw [t] at h
    · exact ih h
    · exact ⟨_,_,t,(Option.some.inj h).symm⟩

lemma target_spec {U V J : Tab} (h : target A G H K U V J = some C) :
    (lone 1 A U = true ∧ lone 2 A.dual V = true ∧ through 128 J = true ∧ C = travel 128 J) ∨
      ∃ s m, scarce G H K U V s m = true ∧ C = sparse K s m := by
  unfold target at h
  cases e : cond (lone 1 A U) (cond (lone 2 A.dual V) (through 128 J) false) false with
  | true =>
    rw [e] at h
    obtain ⟨a,b⟩ := both_of e
    obtain ⟨b,c⟩ := both_of b
    exact .inl ⟨a,b,c,(Option.some.inj h).symm⟩
  | false =>
    rw [e,Bool.cond_false] at h
    exact .inr (seek_spec h)

/-- The frame f is a cut on A between the conclusions G and H. -/
structure Scene (G H : Ctx) {Γ Δ Ω : ASeq} {i j : Addr} (f : Compound.Frame Γ Δ Ω i j A) :
    Prop where
  first : Γ = seqOf G
  second : Δ = seqOf H
  rest : Ω = seqOf (remain 1 2 G H)
  ports : i = dec 1 ∧ j = dec 2
  ready : ready A G H (remain 1 2 G H) = true

namespace Scene

variable {Γ Δ Ω : ASeq} {i j : Addr} {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ}
  {Q : Annals Δ}

lemma parts (s : Scene G H f) : flat G = true ∧ flat H = true ∧
    flat (remain 1 2 G H) = true ∧ find 128 (remain 1 2 G H) = none ∧ composite A = true ∧
      cuts (scheme A (remain 1 2 G H)) A 128 = true ∧
        forms (scheme A (remain 1 2 G H)) (remain 1 2 G H) = true := by
  obtain ⟨a,r⟩ := both_of s.ready
  obtain ⟨_,r⟩ := both_of r
  obtain ⟨b,r⟩ := both_of r
  obtain ⟨_,b⟩ := both_of b
  obtain ⟨c,r⟩ := both_of r
  exact ⟨(both_of a).1,(both_of a).2,(both_of b).1,Option.isNone_iff_eq_none.mp (both_of b).2,c,
    both_of r⟩

lemma incomp (s : Scene G H f) : Perm.Incomp Ω := by
  rw [s.rest]; exact flat_incomp s.parts.2.2.1

/-- All results with garbage collection before every step. -/
theorem early (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table) :
    (∀ Z, EliminateEarly f P Q Z → ∃ R ∈ play A x y (remain 1 2 G H) hub,
      R = [] ∨ (ofAnnals Z).Shows R.table) ∧
    ∀ R ∈ play A x y (remain 1 2 G H) hub,
      R = [] ∨ ∃ Z, EliminateEarly f P Q Z ∧ (ofAnnals Z).Shows R.table := by
  obtain ⟨_,_,a,b,_,c,d⟩ := s.parts
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,_⟩ := s
  exact all_early f (flat_clear (n:=7) a b) p q (cuts_spec c) (forms_spec d) 8

/-- All results with garbage collection at the end. -/
theorem late (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table) :
    (∀ Z, EliminateLate f P Q Z → ∃ R ∈ play A x y (remain 1 2 G H) (fun _ T => T),
      R = [] ∨ (ofAnnals Z).Shows R.table) ∧
    ∀ R ∈ play A x y (remain 1 2 G H) (fun _ T => T),
      R = [] ∨ ∃ Z, EliminateLate f P Q Z ∧ (ofAnnals Z).Shows R.table := by
  obtain ⟨_,_,a,b,_,c,d⟩ := s.parts
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,_⟩ := s
  exact all_late f (flat_clear (n:=7) a b) p q (cuts_spec c) (forms_spec d) 8

/-- All results of G8b for Mix-free proofs. -/
theorem large (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table) (fp : StrongAt P 0) (fq : StrongAt Q 0)
    (t : target A G H (remain 1 2 G H) (table x) (table y)
      (join 128 1 2 (table x) (table y)) = some C) (Z : Annals Ω) :
    Compound.Reduce f P Q Z ↔ (ofAnnals Z).Shows C.table := by
  obtain ⟨g,h,a,b,k,_⟩ := s.parts
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,_⟩ := s
  have shows_ (Z) (l : Compound.Reduce f P Q Z) : (ofAnnals Z).Shows C.table := by
    have l : Compound.Large Compound.graphs (dec 1) (dec 2) P Q Z := by
      cases A with
      | lit => cases k
      | conj | disj => exact l
    rcases target_spec t with ⟨u,v,w,rfl⟩|⟨s,m,u,rfl⟩
    · exact single_result f (flat_clear (n:=7) a b) p q u v w l
    · exact scarce_result f (flat_incomp g) (flat_incomp h) fp fq p q u l
  obtain ⟨Z₀,l⟩ := Compound.reduce_total f ⟨flat_incomp g,seqOf_finite G⟩
    ⟨flat_incomp h,seqOf_finite H⟩ (flat_incomp a)
    ((Examples.strong_links (flat_incomp g) _ 0).mp fp).2.1
    ((Examples.strong_links (flat_incomp h) _ 0).mp fq).2.1
  exact ⟨shows_ Z,fun k => (Compound.reduce_congr (Image.iso_refl _) (Image.iso_refl _)
    (ofAnnals_iso.mp (shows_iso (shows_ _ l) k))).mp l⟩

end Scene

/-- What a correct setting gives. -/
theorem setting_spec {k : Trial} (h : setting k = some (G,H)) :
    ∃ c : k.Cut, Scene G H c.frame ∧ Basic k.x ∧ Basic k.y := by
  unfold setting at h
  cases i : check k.x with
  | none => rw [i] at h; cases h
  | some G' =>
    cases j : check k.y with
    | none => rw [i,j] at h; cases h
    | some H' =>
      rw [i,j] at h
      change cond (ready k.A G' H' (remain 1 2 G' H')) (some (G',H')) none = _ at h
      cases r : ready k.A G' H' (remain 1 2 G' H') with
      | false => rw [r] at h; cases h
      | true =>
        rw [r] at h
        cases h
        obtain ⟨wx,bx,ex⟩ := check_spec i
        obtain ⟨wy,by_,ey⟩ := check_spec j
        obtain ⟨r₁,r'⟩ := both_of r
        obtain ⟨r₂,r'⟩ := both_of r'
        obtain ⟨p₁,p₂⟩ := both_of r₂
        have r₃ := (both_of (both_of r').1).1
        have d₁ : dec 1 = [0] := dec_code [0]
        have d₂ : dec 2 = [1] := dec_code [1]
        have e : k.rest = seqOf (remain 1 2 G H) := by
          change residue k.x.concl k.y.concl [0] [1] = _
          rw [ex,ey,← residue_eq,d₁,d₂]
        have frame : Compound.Frame k.x.concl k.y.concl k.rest [0] [1] k.A := by
          refine residue_frame ?_ ?_ fun z u v => ?_
          · rw [ex,← d₁]; exact isAt_spec p₁
          · rw [ey,← d₂]; exact isAt_spec p₂
          · rw [ex,ey]
            exact remain_apart r₃ z (by rw [d₁]; exact u) (by rw [d₂]; exact v)
        have c : k.Cut := ⟨⟨wx,rfl,by rw [ex]; exact flat_incomp (both_of r₁).1⟩,
          ⟨wy,rfl,by rw [ey]; exact flat_incomp (both_of r₁).2⟩,⟨bx.free,by_.free⟩,frame,
          by rw [e]; exact seqOf_finite _⟩
        exact ⟨c,⟨ex,ey,e,⟨d₁.symm,d₂.symm⟩,r⟩,bx,by_⟩

/-! ## The verdict -/

/-- Whether some table of the list is C, and whether some other table is not. There is no
answer if a run was too long. -/
def summary (C : Tab) (L : List Tab) : Option (Bool × Bool) :=
  List.rec (some (false,false)) (fun R _ r => Option.rec none (fun s =>
    cond (Nat.beq (size R) 0) none (cond (twin R C) (some (true,s.2)) (some (s.1,true)))) r) L

lemma summary_spec {L : List Tab} {a b : Bool} (h : summary C L = some (a,b)) :
    (∀ R ∈ L, R ≠ []) ∧ (a = true ↔ ∃ R ∈ L, twin R C = true) ∧
      (b = true ↔ ∃ R ∈ L, twin R C = false) := by
  induction L generalizing a b with
  | nil => cases h; simp
  | cons R L ih =>
    have step (r) (e : summary C L = r) : summary C (R :: L) = Option.rec none (fun s =>
        cond (Nat.beq (size R) 0) none (cond (twin R C) (some (true,s.2)) (some (s.1,true)))) r := by
      rw [← e]; rfl
    cases e : summary C L with
    | none => rw [step _ e] at h; cases h
    | some s =>
      rw [step _ e] at h
      obtain ⟨c,d⟩ := s
      obtain ⟨i,j,k⟩ := ih e
      have ne : R ≠ [] := by rintro rfl; cases h
      have nz : Nat.beq (size R) 0 = false := beq_false.mpr fun q => ne (by
        rw [size_eq] at q; exact List.length_eq_zero_iff.mp q)
      change cond (Nat.beq (size R) 0) none (cond (twin R C) (some (true,d)) (some (c,true))) = _ at h
      rw [nz,Bool.cond_false] at h
      rw [List.exists_mem_cons_iff,List.exists_mem_cons_iff,← j,← k]
      cases t : twin R C <;> rw [t] at h <;> cases h <;>
        exact ⟨List.forall_mem_cons.mpr ⟨ne,i⟩,by simp,by simp⟩

/-- Compare all results of early collection with those of G8b. -/
def outcome (A : Formula) (x y : PT) (G H K : Ctx) : Option (Bool × Bool) :=
  Option.rec none (fun C => summary C (play A x y K hub))
    (target A G H K (table x) (table y) (join 128 1 2 (table x) (table y)))

/-- The first component says whether some result with collection before every step is one of
G8b, and the second whether some result is not. -/
def verdict (k : Trial) : Option (Bool × Bool) :=
  Option.rec none (fun s => outcome k.A k.x k.y s.1 s.2 (remain 1 2 s.1 s.2)) (setting k)

/-- The meaning of the evaluation. -/
theorem outcome_spec {Γ Δ Ω : ASeq} {i j : Addr} {a b : Bool} {f : Compound.Frame Γ Δ Ω i j A}
    {P : Annals Γ} {Q : Annals Δ} (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table) (fp : StrongAt P 0) (fq : StrongAt Q 0)
    (h : outcome A x y G H (remain 1 2 G H) = some (a,b)) :
    (∀ Y Z, Compound.Reduce f P Q Y → Compound.Reduce f P Q Z → Y.toData.Iso Z.toData) ∧
      (a = true ↔ ∃ Z, EliminateEarly f P Q Z ∧ Compound.Reduce f P Q Z) ∧
      (b = true ↔ ∃ Z, EliminateEarly f P Q Z ∧ ¬ Compound.Reduce f P Q Z) := by
  unfold outcome at h
  cases t : target A G H (remain 1 2 G H) (table x) (table y)
    (join 128 1 2 (table x) (table y)) with
  | none => rw [t] at h; cases h
  | some C =>
    rw [t] at h
    have h : summary C _ = some (a,b) := h
    obtain ⟨all,back⟩ := s.early p q
    have large := s.large p q fp fq t
    obtain ⟨ne,sa,sb⟩ := summary_spec h
    have same {Z : Annals Ω} {R : Tab} (z : (ofAnnals Z).Shows R.table) :
        Compound.Reduce f P Q Z ↔ twin R C = true := by
      rw [large Z,twin_iff]
      exact ⟨shows_same z,fun k => z.like k⟩
    refine ⟨fun Y Z u v => ofAnnals_iso.mp (shows_iso ((large Y).mp u) ((large Z).mp v)),
      sa.trans ⟨fun ⟨R,m,k⟩ => ?_,fun ⟨Z,e,k⟩ => ?_⟩,sb.trans ⟨fun ⟨R,m,k⟩ => ?_,fun ⟨Z,e,k⟩ => ?_⟩⟩
    · obtain ⟨Z,e,z⟩ := (back R m).resolve_left (ne R m)
      exact ⟨Z,e,(same z).mpr k⟩
    · obtain ⟨R,m,z⟩ := all Z e
      exact ⟨R,m,(same (z.resolve_left (ne R m))).mp k⟩
    · obtain ⟨Z,e,z⟩ := (back R m).resolve_left (ne R m)
      exact ⟨Z,e,fun l => Bool.false_ne_true (k.symm.trans ((same z).mp l))⟩
    · obtain ⟨R,m,z⟩ := all Z e
      exact ⟨R,m,Bool.eq_false_iff.mpr fun l => k ((same (z.resolve_left (ne R m))).mpr l)⟩

end Eval

namespace Trial

variable {k : Trial}

/-- The meaning of a verdict. -/
theorem verdict_spec {a b : Bool} (h : Eval.verdict k = some (a,b)) : ∃ c : k.Cut,
    (∀ Y Z, Large c Y → Large c Z → Y.toData.Iso Z.toData) ∧
      (a = true ↔ ∃ Z, Early c Z ∧ Large c Z) ∧ (b = true ↔ ∃ Z, Early c Z ∧ ¬ Large c Z) := by
  unfold Eval.verdict at h
  cases i : Eval.setting k with
  | none => rw [i] at h; cases h
  | some s =>
    rw [i] at h
    obtain ⟨c,s,bx,by_⟩ := Eval.setting_spec (G:=s.1) (H:=s.2) i
    exact ⟨c,Eval.outcome_spec s (Eval.strong_shows c.left bx) (Eval.strong_shows c.right by_)
      (Eval.strong_free c.left bx) (Eval.strong_free c.right by_) h⟩

theorem agree (h : Eval.verdict k = some (true,false)) : k.Agree := by
  obtain ⟨c,one,a,b⟩ := verdict_spec h
  have sub (Z) (e : Early c Z) : Large c Z :=
    by_contra fun n => Bool.false_ne_true (b.mpr ⟨Z,e,n⟩)
  obtain ⟨Z,e,l⟩ := a.mp rfl
  exact ⟨c,fun Y => ⟨sub Y,fun m => (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _)
    (one Z Y l m)).mp e⟩⟩

theorem partly (h : Eval.verdict k = some (true,true)) : k.Partly := by
  obtain ⟨c,_,a,b⟩ := verdict_spec h
  exact ⟨c,a.mp rfl,b.mp rfl⟩

theorem apart (h : Eval.verdict k = some (false,true)) : k.Apart := by
  obtain ⟨c,_,a,_⟩ := verdict_spec h
  exact ⟨c,fun Z e l => Bool.false_ne_true (a.mpr ⟨Z,e,l⟩)⟩

end Trial

end PWS.LKStar.Hughes
