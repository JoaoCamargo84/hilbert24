import ProofsWithoutSyntax.LKStarUnitECompoundConstant

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)

/-! ## The literal clause has the full G8a domain

The ports are arbitrary unit Annals proofs. The constant clause below has
the same domain. Neither uses an image test. -/

open PWS.LKStar.Units.Image (Site Annals Signing JoinOK joinOK_of_iso signing)
open PWS.LKStar.Units.Structural.Image (FiniteRoots)
open PWS.LKStar.Units.Structural.Atomic (Port Allowed Same compose Decodes)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
variable {Γ Δ Ω : ASeq} {i j : Addr} {a : ℕ} {s : Bool} {A : Formula}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' : Annals Ω}
  {L R L' R' : Port} {ι : Type}

theorem Frame.atom (f : Frame Γ Δ Ω i j (lit a s)) (X : Annals Γ) (Y : Annals Δ) :
    Atomic.Frame (Port.of X f.first) (Port.of Y (a:=a) (s:=!s) f.second) Ω :=
  ⟨rfl,rfl,f.left,f.right,f.apart,f.cover⟩

def Go (f : Atomic.Frame L R Ω) (Z : Annals Ω) :=
  ∃ k : Allowed L R, (compose f k).toData.Iso Z.toData

def G8a (f : Atomic.Frame L R Ω) (Z : Annals Ω) := Go f Z ∨ Go f.swap Z

theorem G8a.total (f : Atomic.Frame L R Ω) : ∃ Z, G8a f Z := by
  rcases Atomic.choose_side L R with k|k
  · exact ⟨_,.inl ⟨k,iso_refl _⟩⟩
  · exact ⟨_,.inr ⟨k,iso_refl _⟩⟩

theorem G8a.sound {f : Atomic.Frame L R Ω} (r : G8a f Z)
    (l : JoinOK L.X) (m : JoinOK R.X) : JoinOK Z := by
  rcases r with ⟨k,e⟩|⟨k,e⟩
  · exact joinOK_of_iso e (Atomic.compose_joinOK f k l m)
  · exact joinOK_of_iso e (Atomic.compose_joinOK f.swap k m l)

lemma Go.map {f : Atomic.Frame L R Ω} (r : Go f Z)
    (l : Same L L') (m : Same R R') (f' : Atomic.Frame L' R' Ω)
    (e : Z.toData.Iso Z'.toData) : Go f' Z' := by
  obtain ⟨k,g⟩ := r
  have k' := (Atomic.allowed_congr l m).mp k
  exact ⟨k',iso_trans (iso_symm (Atomic.compose_congr l m f k f' k')) (iso_trans g e)⟩

theorem G8a.map {f : Atomic.Frame L R Ω} (r : G8a f Z)
    (l : Same L L') (m : Same R R') (f' : Atomic.Frame L' R' Ω)
    (e : Z.toData.Iso Z'.toData) : G8a f' Z' :=
  r.imp (fun h => h.map l m f' e) (fun h => h.map m l f'.swap e)

theorem G8a.congr (f : Atomic.Frame L R Ω) (f' : Atomic.Frame L' R' Ω)
    (l : Same L L') (m : Same R R') : G8a f Z ↔ G8a f' Z := by
  have rev {U V : Port} (d : Same U V) : Same V U := by
    obtain ⟨Γ,i,a,s,h,X,t,n⟩ := U
    obtain ⟨Δ,j,b,r,g,Y,u,k⟩ := V
    obtain ⟨e,c,m⟩ := d
    change Γ = Δ at c; subst Δ
    exact ⟨e.symm,rfl,iso_symm m⟩
  exact ⟨fun r => r.map l m f' (iso_refl _),fun r => r.map (rev l) (rev m) f (iso_refl _)⟩

/-! ## Comparison with raw forest operations -/

lemma decoded_picture [Finite ι] {d : Signing X ι} {N : NetAt ι}
    (r : Decodes Γ d.C d.rows N) : Picture X N := picture_of_matches r.matches

/-- Direct expansion substitution, including erasure. The comparison with
Z mentions neither the composing graph nor the port maps. -/
def Substitution (_f : Atomic.Frame L R Ω) (Z : Annals Ω) :=
  ∃ (k : Allowed L R) (N : NetAt L.ι) (M : NetAt R.ι)
      (d : Decodes L.Γ L.g L.rows N) (e : Decodes R.Γ R.g R.rows M),
    Picture Z (Atomic.substitute (Atomic.allocate k d e))

theorem atomic_extraction (f : Atomic.Frame L R Ω) (k : Allowed L R)
    {N : NetAt L.ι} {M : NetAt R.ι} (d : Decodes L.Γ L.g L.rows N)
    (e : Decodes R.Γ R.g R.rows M) :
    (compose f k).toData.Iso Z.toData ↔
      Picture Z (Atomic.substitute (Atomic.allocate k d e)) := by
  have p : Picture (compose f k) (Atomic.substitute (Atomic.allocate k d e)) :=
    picture_of_matches (Atomic.substitute_decodes' f k d e).matches
  exact ⟨p.map,p.iso⟩

lemma Go.substitute {f : Atomic.Frame L R Ω} (l : JoinOK L.X) (m : JoinOK R.X) :
    Go f Z ↔ Substitution f Z := by
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨N,d⟩ := Atomic.decode L.d l
    obtain ⟨M,e⟩ := Atomic.decode R.d m
    exact ⟨k,N,M,d,e,(atomic_extraction f k d e).mp g⟩
  · rintro ⟨k,N,M,d,e,h⟩
    exact ⟨k,(atomic_extraction f k d e).mpr h⟩

/-- Keep a forest of X with no tree at the cut address. No tree of the
other premise is used. -/
def Discards (i : Addr) (X : Annals Γ) (Z : Annals Ω) :=
  ∃ (ι : Type) (_ : Finite ι) (d : Signing X ι) (N : NetAt ι),
    Decodes Γ d.C d.rows N ∧ N i = none ∧ Picture Z N

lemma blank_decode {d : Signing X ι} {N : NetAt ι} (r : Decodes Γ d.C d.rows N) :
    N i = none ↔ Blank X i := by
  constructor
  · intro n x m
    exact (r.live i).mpr ⟨d.e x,_,x,rfl,m,rfl⟩ n
  · intro b
    by_contra n
    obtain ⟨u,s,x,_,m,_⟩ := (r.live i).mp n
    exact b x m

theorem Erases.discard (f : Frame Γ Δ Ω i j A) (h : JoinOK X) :
    Erases i X Z ↔ Discards i X Z := by
  constructor
  · rintro ⟨b,k⟩
    obtain ⟨d⟩ := signing X
    have fin : Finite _ := Finite.of_injective (fun i => (d.representative i).choose) (by
      intro i j h
      have a := (d.representative i).choose_spec
      have b := (d.representative j).choose_spec
      rw [show (d.representative i).choose = _ from h] at a
      exact congrArg Prod.fst (a.symm.trans b))
    obtain ⟨N,r⟩ := Atomic.decode d h
    exact ⟨_,fin,d,N,r,(blank_decode r).mpr b,
      (picture_keeps (decoded_picture r) (f.fit b)).mpr k⟩
  · rintro ⟨ι,fin,d,N,r,n,p⟩
    have b := (blank_decode r).mp n
    exact ⟨b,(picture_keeps (decoded_picture r) (f.fit b)).mp p⟩

end PWS.LKStar.Units.Structural.Compound
