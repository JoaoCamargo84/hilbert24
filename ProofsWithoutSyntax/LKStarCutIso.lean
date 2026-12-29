import ProofsWithoutSyntax.LKStarCutTarget

noncomputable section
open scoped Classical

namespace PWS.LKStar.Atomic

open Image Graph
open Weak (Site target)
open Perm (Addr ASeq)
open Ports (flip)

variable {L R L' R' : Port} {Ω : ASeq}

/-! ## Independence of all choices of input representatives -/

structure Rename (L L' : Port) where
  e : L.ι ≃ L'.ι
  addr : L.x = L'.x
  pol : L.s = L'.s
  adj : ∀ u v, L.g.Adj u v ↔ L'.g.Adj (e u.1,u.2) (e v.1,v.2)
  root : ∀ u : L.T, (L'.tip (e u.1,u.2)).z = (L.tip u).z
  path : ∀ u : L.T, (L'.tip (e u.1,u.2)).path = (L.tip u).path

/-- The transport is only along equality of the fixed target sequents. -/
def Same (L L' : Port) : Prop :=
  L.x = L'.x ∧ ∃ e : L.Γ = L'.Γ, (e ▸ L.X : Annals L'.Γ).toData.Iso L'.X.toData

lemma same_of_iso {Γ : ASeq} {x : Addr} {a : ℕ} {s : Bool}
    {X X' : Annals Γ} (m : Γ x = some (.lit a s)) (i : X.toData.Iso X'.toData) :
    Same (Port.of X m) (Port.of X' m) := ⟨rfl,rfl,i⟩

theorem Same.rename (i : Same L L') : Nonempty (Rename L L') := by
  obtain ⟨Γ,x,a,s,h,X,ι,d⟩ := L
  obtain ⟨Δ,y,b,t,k,Y,κ,g⟩ := L'
  change x = y ∧ ∃ e : Γ = Δ, (e ▸ X : Annals Δ).toData.Iso Y.toData at i
  obtain ⟨rfl,rfl,m⟩ := i
  cases Option.some.inj (h.symm.trans k)
  change X.toData.Iso Y.toData at m
  obtain ⟨φ,adj,col,over⟩ := m
  let p : Token ι ≃ Token κ := (d.e.trans φ).trans g.e.symm
  have key (u) : g.e (p u) = φ (d.e u) := g.e.apply_symm_apply _
  have loc (u) : g.tips (p u) = d.tips u := by
    change Y.h (g.e (p u)) = X.h (d.e u)
    rw [key]; exact over _
  have pair (u v) : u.1 = v.1 ↔ (p u).1 = (p v).1 := by
    rw [← d.colour,← g.colour,key,key]
    exact col _ _
  let f (j : ι) := (p (j,false)).1
  have rep (u : Token ι) : p u = (f u.1,u.2) := by
    refine Prod.ext ((pair u (u.1,false)).mp rfl) ?_
    have r := (g.label (p u)).symm.trans ((congrArg Site.label (loc u)).trans (d.label u))
    cases e : (p u).2 <;> cases n : u.2 <;> first | rfl | simp [litLabel,e,n] at r
  have inj : Function.Injective f := fun i j m => (pair (i,false) (j,false)).mpr m
  have sur : Function.Surjective f := by
    intro j
    obtain ⟨u,e⟩ := p.surjective (j,false)
    rw [rep] at e
    exact ⟨_,congrArg Prod.fst e⟩
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,rfl,rfl,?_,?_,?_⟩
  · intro u v
    change d.C.Adj u v ↔ g.C.Adj (f u.1,u.2) (f v.1,v.2)
    rw [← rep,← rep]
    change X.C.Adj _ _ ↔ Y.C.Adj (g.e (p u)) (g.e (p v))
    rw [key,key]
    exact adj _ _
  · intro u
    exact congrArg Site.z ((congrArg g.tips (rep u)).symm.trans (loc u))
  · intro u
    exact congrArg Site.path ((congrArg g.tips (rep u)).symm.trans (loc u))

namespace Rename
variable (l : Rename L L') (r : Rename R R')

lemma atRoot (l : Rename L L') (u : L.T) :
    L'.atRoot (l.e u.1,u.2) ↔ L.atRoot u := by
  rw [Port.atRoot,Port.atRoot,l.root,l.addr]

lemma used (l : Rename L L') (i : L.ι) : L.used i ↔ L'.used (l.e i) := by
  unfold Port.used
  rw [← l.pol]
  exact (l.atRoot (i,L.s)).symm

def hitEquiv : L.Hit ≃ L'.Hit := l.e.subtypeEquiv l.used

def restEquiv : L.Rest ≃ L'.Rest :=
  l.e.subtypeEquiv (fun i => not_congr (l.used i))

def wires : Wires L R ≃ Wires L' R' :=
  l.restEquiv.sumCongr (l.hitEquiv.prodCongr r.e)

def origin : Origin L R → Origin L' R'
  | .inl u => .inl (l.e u.1,u.2)
  | .inr (i,v) => .inr (l.hitEquiv i,r.e v.1,v.2)

lemma project (w : Ends L R) :
    proj L' R' (l.wires r w.1,w.2) = origin l r (proj L R w) := by
  rcases w with ⟨i|⟨i,j⟩,b⟩
  · rfl
  change proj L' R' (cp (l.hitEquiv i) (r.e j,b)) = origin l r (proj L R (cp i (j,b)))
  by_cases p : R.atRoot (j,b)
  · rw [proj_hit _ ((r.atRoot (j,b)).mpr p),proj_hit i p]; rfl
  · rw [proj_cp _ (mt (r.atRoot (j,b)).mp p),proj_cp i p]; rfl

lemma rel_iff (u v : Origin L R) :
    rel L R u v ↔ rel L' R' (l.origin r u) (l.origin r v) := by
  rcases u with x|⟨i,x⟩ <;> rcases v with y|⟨j,y⟩
  · exact l.adj x y
  · rfl
  · rfl
  · exact and_congr l.hitEquiv.injective.eq_iff.symm (r.adj x y)

theorem congr (l : Rename L L') (r : Rename R R')
    (h : Frame L R Ω) (ok : Allowed L R) (h' : Frame L' R' Ω) (ok' : Allowed L' R') :
    (compose h ok).toData.Iso (compose h' ok').toData := by
  refine ⟨(l.wires r).prodCongr (Equiv.refl Bool),?_,?_,?_⟩
  · intro u v
    change Ends L R at u v
    change (graphOf L R).Adj u v ↔ (graphOf L' R').Adj (l.wires r u.1,u.2) (l.wires r v.1,v.2)
    rw [adj_def,adj_def,l.project,l.project]
    exact l.rel_iff r _ _
  · exact fun u v => (l.wires r).injective.eq_iff.symm
  · intro u
    change Ends L R at u
    change h'.tip (l.wires r u.1,u.2) = h.tip u
    have e := l.project r u
    cases a : proj L R u with
    | inl x =>
      rw [a] at e
      rw [h'.left_tip e,h.left_tip a]
      exact Site.unique (l.root x) (l.path x)
    | inr q =>
      rcases q with ⟨i,y⟩
      rw [a] at e
      rw [h'.right_tip e,h.right_tip a]
      exact Site.unique (r.root y) (r.path y)

end Rename

theorem compose_congr (l : Same L L') (r : Same R R')
    (h : Frame L R Ω) (ok : Allowed L R) (h' : Frame L' R' Ω) (ok' : Allowed L' R') :
    (compose h ok).toData.Iso (compose h' ok').toData :=
  l.rename.some.congr r.rename.some h ok h' ok'

end PWS.LKStar.Atomic
