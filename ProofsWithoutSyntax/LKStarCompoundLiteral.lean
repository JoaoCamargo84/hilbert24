import ProofsWithoutSyntax.LKStarCompoundLarge

noncomputable section
open scoped Classical

namespace PWS.LKStar.Compound

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Addr ASeq Val NetAt)

/-! ## The literal clause has the full G8a domain -/

open Atomic (Port Allowed Same compose)
variable {Γ Δ Ω : ASeq} {i j : Addr} {a : ℕ} {s : Bool}
  {X X' : Annals Γ} {Y Y' : Annals Δ} {Z Z' : Annals Ω}
  {L R L' R' : Port}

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
    obtain ⟨Γ,i,a,s,h,X,t,n,w⟩ := U
    obtain ⟨Δ,j,b,r,g,Y,u,k,v⟩ := V
    obtain ⟨e,c,m⟩ := d
    change Γ = Δ at c; subst Δ
    exact ⟨e.symm,rfl,iso_symm m⟩
  exact ⟨fun r => r.map l m f' (iso_refl _),fun r => r.map (rev l) (rev m) f (iso_refl _)⟩

/-- Exact extraction from a raw forest with no unused wire names.
This comparison mentions neither the composing graph nor the port maps. -/
def Extracts {ι : Type} (U : NetAt ι) (Z : Annals Ω) :=
  ∃ e : Token ι ≃ Z.W,
    (∀ u z s, Weak.Record (Perm.E U) u z s ↔ row Z.h z (e u) s) ∧
    (∀ u v, Weak.Edge (Perm.E U) u v ↔ Z.C.Adj (e u) (e v)) ∧
    (∀ u v, u.1 = v.1 ↔ Z.colouring.r (e u) (e v))

/-- Direct expansion substitution, including erasure. -/
def Substitution (_f : Atomic.Frame L R Ω) (Z : Annals Ω) :=
  ∃ (k : Allowed L R) (N : NetAt L.ι) (M : NetAt R.ι)
      (d : Decodes L.g L.tip N) (e : Decodes R.g R.tip M),
    Extracts (Atomic.substitute (Atomic.allocate k d e)) Z

theorem atomic_extraction (f : Atomic.Frame L R Ω) (k : Allowed L R)
    {N : NetAt L.ι} {M : NetAt R.ι} (d : Decodes L.g L.tip N) (e : Decodes R.g R.tip M) :
    (compose f k).toData.Iso Z.toData ↔
      Extracts (Atomic.substitute (Atomic.allocate k d e)) Z := by
  obtain ⟨r,a,c⟩ := Atomic.substitute_extract f k d e
  constructor
  · rintro ⟨j,b,v,m⟩
    let g : Atomic.Ends L R ≃ Z.W := j
    have u (x) : Z.h (g x) = f.tip x := m x
    refine ⟨g,?_,fun x y => (a x y).trans (b x y),
      fun x y => (c x y).symm.trans (v x y)⟩
    intro x z s
    rw [r]; simp only [row,u]
  · rintro ⟨j,b,v,m⟩
    refine ⟨j,fun x y => (a x y).symm.trans (v x y),
      fun x y => (c x y).trans (m x y),?_⟩
    intro x
    have h := (b x _ _).mp ((r x _ _).mpr ⟨rfl,rfl⟩)
    exact Weak.Site.unique h.1 h.2

lemma Go.substitute {f : Atomic.Frame L R Ω} (l : JoinOK L.X) (m : JoinOK R.X) :
    Go f Z ↔ Substitution f Z := by
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨N,d⟩ := L.d.decode l
    obtain ⟨M,e⟩ := R.d.decode m
    exact ⟨k,N,M,d,e,(atomic_extraction f k d e).mp g⟩
  · rintro ⟨k,N,M,d,e,h⟩
    exact ⟨k,(atomic_extraction f k d e).mpr h⟩

end PWS.LKStar.Compound
