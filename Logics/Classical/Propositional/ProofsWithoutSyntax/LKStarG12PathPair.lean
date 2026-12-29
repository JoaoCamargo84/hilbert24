import ProofsWithoutSyntax.LKStarG12PathPaint

/-!
# A product of input paths at a signed leaf
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Fibres

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {κ : Type} [DecidableEq κ] {Γ Δ Ω : ASeq} {c : Addr} {A B : Formula}
  {T : Table κ} {w v : Word κ} {X : Linking Γ} {Y : Linking Δ}

open Strand

abbrev Pieces (T : Table κ) (w : Word κ) :=
  Language T w ⊕ Language T w × Language T w

def bundle (c : Addr) : Pieces T w → Strand κ
  | .inl i => plain i.val
  | .inr (i,j) => pair c i.val j.val

omit [DecidableEq κ] in
lemma bundle_inj : Function.Injective (bundle (T:=T) (w:=w) c) := by
  rintro (i|⟨i,j⟩) (k|⟨k,l⟩) e <;> simp [bundle] at e
  · exact congrArg _ (Subtype.ext e)
  · exact congrArg _ (Prod.ext (Subtype.ext e.1) (Subtype.ext e.2))

lemma bundle_range (t : Bool) (x : Strand κ) :
    fits T (.point c t :: w) x ↔
    ∃ i : Pieces T w, (tests T w).Slot c t i ∧ bundle c i = x := by
  constructor
  · cases x with
    | plain x =>
      simp only [fits]
      rintro ⟨m,p⟩
      exact ⟨.inl ⟨x,m⟩,p,rfl⟩
    | pair z x y =>
      simp only [fits]
      rintro ⟨rfl,m,n,g⟩
      exact ⟨.inr (⟨x,m⟩,⟨y,n⟩),g,rfl⟩
    | _ => simp [fits]
  · rintro ⟨i,k,rfl⟩
    rcases i with x|⟨x,y⟩
    · simp only [bundle,fits]
      exact ⟨x.property,k⟩
    · simp only [bundle,fits]
      exact ⟨trivial,x.property,y.property,k⟩

lemma bundle_site (i : Pieces T w) b :
    (bundle c i).site T b = ((tests T w).literal c).loc (i,b) := by
  rcases i with i|⟨i,j⟩
  · rfl
  simp only [bundle,Strand.site,Table.literal,Table.source,tests,Table.pick,queries]
  by_cases k : (j.val.site T b).1 = c <;> simp [k]

lemma bundle_near (i : Pieces T w) b (j : Pieces T w) d :
    (bundle c i).near T b (bundle c j) d = ((tests T w).literal c).adj (i,b) (j,d) := by
  rcases i with x|⟨x,y⟩ <;> rcases j with z|⟨z,r⟩ <;>
    simp only [bundle,near,Table.literal,Table.source,tests,Table.pick,queries] <;>
    try rfl
  · by_cases k : (r.val.site T d).1 = c <;> simp [Table.sheet,k]
  · by_cases k : (y.val.site T b).1 = c <;> simp [Table.sheet,k]
  · by_cases k : (y.val.site T b).1 = c <;> by_cases m : (r.val.site T d).1 = c <;>
      simp [Table.sheet,k,m,Subtype.val_inj]

lemma Reads.literal (a : Reads X T w) {x : ℕ} {s : Bool}
    (h : Γ c = some (conj (lit x s) (lit x (!s)))) (b : Bool) :
    Reads (X.literal h b) T (.point c (cond b (!s) s) :: w) :=
  read_range (R:=(tests T w).literal c) (bundle c) bundle_inj (bundle_range _)
    bundle_site bundle_near
    (fun _ i m => Shows.literal (T:=tests T w) a h b i m)

end PWS.LKStar.G12.Fibres
