import ProofsWithoutSyntax.LKStarG12Criteria

/-!
# A certified finite comparison using the number of terms
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

open Hughes Hughes.Linking Fibres
open Image (Annals)

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula}
  {f : Frame Γ Δ Ω i j A} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
  {L : List ℕ} {n m : ℕ} {full : Bool}

abbrev portTable (_f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ) (c : Addr) :=
  (indices X).encode (indices Y) i j c

/-- A finite certificate for a single incidence class. The rectangle
tests must be sharp at the specified weight. The number of terms alone
need not determine incidence on arbitrary inputs.

The short form (full = false) supplies witnesses only. It can settle
a comparison only if there are both equal and unequal weights. -/
structure Scale (f : Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ)
    (n : ℕ) (L : List ℕ) (full : Bool) : Prop where
  finite : {z | Ω z ≠ none}.Finite
  weight : ∀ c, Clear Ω c → ∀ w, Complete (portTable f X Y c) Ω c A true w →
    Detect i j X Y (fun zs => ReadsAt Ω zs (portTable f X Y c) w) →
    Nat.card (Language (portTable f X Y c) w) = n
  single : ∀ c, Clear Ω c → ∀ w, Complete (portTable f X Y c) Ω c A true w →
    Detect i j X Y (fun zs => ReadsAt Ω zs (portTable f X Y c) w) →
    ¬ Detect i j X Y (fun zs l => ¬ Recognized Ω c A (portTable f X Y c) zs l)
  witness : ∀ c, Clear Ω c → ∀ m ∈ L, ∃ w, Complete (portTable f X Y c) Ω c A true w ∧
    Nat.card (Language (portTable f X Y c) w) = m ∧
    (m = n → Detect i j X Y (fun zs => ReadsAt Ω zs (portTable f X Y c) w))
  complete : full = true → ∀ c, Clear Ω c → ∀ w, Complete (portTable f X Y c) Ω c A true w →
    Nat.card (Language (portTable f X Y c) w) ∈ L ∧
    (Nat.card (Language (portTable f X Y c) w) = n →
      Detect i j X Y (fun zs => ReadsAt Ω zs (portTable f X Y c) w))
  nonempty : L ≠ []

def Enough (n : ℕ) (L : List ℕ) (full : Bool) : Prop :=
  full = true ∨ n ∈ L ∧ ∃ m ∈ L, m ≠ n

instance : Decidable (Enough n L full) := by unfold Enough; infer_instance

theorem Scale.exact (s : Scale f X Y n L full) (ok : Enough n L full) :
    Exact f X Y ↔ ∀ m ∈ L, m = n := by
  constructor
  · intro a m p
    obtain ⟨c,h⟩ := exists_clear s.finite
    obtain ⟨w,b,e,_⟩ := s.witness c h m p
    exact e.symm.trans (s.weight c h w b ((a c h).1 w b))
  · intro k c h
    have r : full = true := ok.resolve_right (by
      rintro ⟨_,m,p,t⟩
      exact t (k m p))
    have all : Covers i j X Y Ω c A (portTable f X Y c) := by
      intro w b
      obtain ⟨m,t⟩ := s.complete r c h w b
      exact t (k _ m)
    obtain ⟨m,p⟩ := List.exists_mem_of_ne_nil _ s.nonempty
    obtain ⟨w,b,_⟩ := s.witness c h m p
    exact ⟨all,s.single c h w b (all w b)⟩

theorem Scale.intersect (s : Scale f X Y n L full) (ok : Enough n L full) :
    Intersect f X Y ↔ n ∈ L := by
  constructor
  · intro a
    rcases ok with k|k
    · obtain ⟨c,h⟩ := exists_clear s.finite
      obtain ⟨zs,ws,x,l,y,m,g,d,u,t,v,r,p⟩ := a c h
      -- Recognition may use a different word at each colouring.
      have e := s.complete k c h
      by_contra miss
      have z : ∀ w, Complete (portTable f X Y c) Ω c A true w →
          ¬ Detect i j X Y (fun zs => ReadsAt Ω zs (portTable f X Y c) w) :=
        fun w j t => miss ((s.weight c h w j t) ▸ (e w j).1)
      obtain ⟨a,b,j,w,dw,bw⟩ := spectrum_forces.mp p
      exact z w dw ⟨zs,ws,x,l,y,m,g,d,u,t,v,r,spectrum_forces.mpr ⟨a,b,j,bw⟩⟩
    · exact k.1
  · intro p c h
    obtain ⟨w,b,_,a⟩ := s.witness c h _ p
    obtain ⟨zs,ws,x,l,y,m,g,d,u,t,v,r,F,G,i,j⟩ := a rfl
    exact ⟨zs,ws,x,l,y,m,g,d,u,t,v,r,F,G,i,fun l m p q => ⟨w,b,j l m p q⟩⟩

def decideExact (s : Scale f X Y n L full) (ok : Enough n L full) :
    Decidable (Exact f X Y) :=
  decidable_of_iff (∀ m ∈ L, m = n) (s.exact ok).symm

def decideIntersect (s : Scale f X Y n L full) (ok : Enough n L full) :
    Decidable (Intersect f X Y) :=
  decidable_of_iff (n ∈ L) (s.intersect ok).symm

end PWS.LKStar.G12.Probes
