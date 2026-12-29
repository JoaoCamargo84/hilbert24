import ProofsWithoutSyntax.LKStarMcKinleyFigure

/-!
# Carbone's separated combinatorial proofs

A. Carbone, A new mapping between combinatorial proofs and sequent calculus proofs read out
from logical flow graphs, Information and Computation 208 (2010), 500–509. A combinatorial
proof is separated if no link joins two literals on different sides of a conjunction.

On p. 508, item 2, the paper says that every separated combinatorial proof is the translation
of a proof in LK. Its own Figure 5 refutes this. On p. 505 it says that one can always
construct a proof in LK with the same links. The second example refutes this.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Carbone

open PWS.LKStar.Formula
open Image (Annals JoinOK hit down row)
open Perm (Addr ASeq)
open Atomic (FullImage)
open Linking

variable {Γ : ASeq}

/-- Definition 10. No link joins two literals on different sides of a conjunction. -/
def Separated (X : Annals Γ) : Prop :=
  ∀ u v, X.colouring.r u v → ¬ (Weak.target Γ).Adj (X.h u) (X.h v)

/-- The same links between the same literals. The edges can differ. -/
def SameLinks (X Y : Annals Γ) : Prop :=
  ∃ φ : X.W ≃ Y.W, (∀ u v, X.colouring.r u v ↔ Y.colouring.r (φ u) (φ v)) ∧
    ∀ u, Y.h (φ u) = X.h u

lemma same_root {a b : Weak.Site Γ} (h : (Weak.target Γ).Adj a b) : a.z = b.z := by
  cases h with | here _ _ => rfl

/-- It suffices that every link joins two different formulas of the sequent. -/
lemma separated_of_roots {X : Linking Γ} (n : Nonempty X.ι) (l : X.Lifts Set.univ)
    (h : ∀ u v : Token X.ι, u.1 = v.1 → u ≠ v → (X.loc u).1 ≠ (X.loc v).1) :
    Separated (X.proof n l) := by
  intro u v e a
  by_cases q : u = v
  · subst q; exact (Weak.target Γ).irrefl a
  · exact h u v e q ((congrArg Prod.fst (X.site_loc u)).symm.trans
      ((same_root a).trans (congrArg Prod.fst (X.site_loc v))))

/-! ## Figure 5 -/

namespace Fig5

/-- ¬p ∧ ¬p, ¬q, ¬q, ¬q, (q ∨ q) ∧ ((p ∧ q) ∨ r), with p, q and r as 0, 1 and 2. -/
def form : Addr → Formula
  | [0] => conj (lit 0 true) (lit 0 true)
  | [1] | [2] | [3] => lit 1 true
  | _ => conj (disj (lit 1 false) (lit 1 false)) (disj (conj (lit 0 false) (lit 1 false)) (lit 2 false))

def goal : ASeq := fun z =>
  if z = [0] ∨ z = [1] ∨ z = [2] ∨ z = [3] ∨ z = [4] then some (form z) else none

/-- Link k is the link k + 1 of the figure. Its primed end is the one with `true`. -/
def table : Table (Fin 5) where
  loc
    | (0,false) => ([4],[true,false,false]) | (0,true) => ([0],[false])
    | (1,false) => ([4],[true,false,false]) | (1,true) => ([0],[true])
    | (2,false) => ([4],[false,true]) | (2,true) => ([1],[])
    | (3,false) => ([4],[true,false,true]) | (3,true) => ([2],[])
    | (4,false) => ([4],[false,false]) | (4,true) => ([3],[])
  adj u v := decide ((u,v) ∈ edges ∨ (v,u) ∈ edges)
where
  /-- 1' ∧ 2', 3', 4', 5', ((5 ∧ 2) ∨ (3 ∧ 1)) ∧ 4 -/
  edges : List (Token (Fin 5) × Token (Fin 5)) :=
    [((0,true),(1,true)),((4,false),(1,false)),((2,false),(0,false)),((3,false),(0,false)),
      ((3,false),(1,false)),((3,false),(2,false)),((3,false),(4,false))]

lemma fits : table.Fits form (fun k => if k.val < 2 then 0 else 1)
    (fun k => if k.val < 2 then 1 else 0) where
  leaf := by
    rintro ⟨⟨_|_|_|_|_|k,l⟩,_|_⟩
    all_goals first | rfl | exact absurd l (by omega)
  symm := by decide +kernel
  hom := by decide +kernel
  p4 := by decide +kernel
  col := by decide +kernel
  nice := by decide +kernel

lemma at_goal : ∀ u, goal (table.loc u).1 = some (form (table.loc u).1) := by decide +kernel

lemma forms : Forms goal form := by
  intro z B h
  unfold goal at h
  split_ifs at h
  exact (Option.some.inj h).symm

lemma live : ∀ k, ¬ table.Bad form (fun _ => True) k := by decide +kernel

lemma lifts : (Table.linking fits at_goal).Lifts Set.univ :=
  (Table.linking_shows fits at_goal).lifts forms live

/-- The combinatorial proof. -/
def proof : Annals goal := (Table.linking fits at_goal).proof ⟨(0 : Fin 5)⟩ lifts

theorem separated : Separated proof := by
  have h : ∀ u v : Token (Fin 5), u.1 = v.1 → u ≠ v → (table.loc u).1 ≠ (table.loc v).1 := by
    decide +kernel
  exact separated_of_roots _ lifts h

/-- The vertices 5 and 1 are both adjacent to 4, but not to each other. -/
theorem fails : ¬ JoinOK proof := by
  intro h
  have t := (ofAnnals_proof _ ⟨(0 : Fin 5)⟩ lifts).tight rfl ((joinOK_iff_tight _).mp h)
  have a := t (x:=((4 : Fin 5),false)) (y:=((0 : Fin 5),false)) (w:=((3 : Fin 5),false))
    (show table.adj (4,false) (3,false) = true by decide +kernel)
    (show table.adj (3,false) (0,false) = true by decide +kernel)
    (inside_part (by decide)) ((raw_at (at_goal (4,false))).mpr
      ⟨rfl,(meet_iff ⟨_,fits.leaf (4,false)⟩ ⟨_,fits.leaf (0,false)⟩).mpr (by decide +kernel)⟩)
  have : table.adj (4,false) (0,false) = false := by decide +kernel
  exact absurd (show table.adj (4,false) (0,false) = true from a) (by rw [this]; simp)

/-- The translation from proofs in LK to separated combinatorial proofs is not surjective.
This holds with weakening and Mix, so also for the smaller calculus of the paper. -/
theorem not_surjective : Separated proof ∧ ¬ FullImage proof :=
  ⟨separated,fun h => fails h.weak.join⟩

end Fig5

/-! ## Links that come from no proof in LK -/

namespace Links

/-- ¬p ∧ ¬q, ¬p, ¬q, ¬r, p ∧ (q ∧ r), with p, q and r as 0, 1 and 2. -/
def form : Addr → Formula
  | [0] => conj (lit 0 true) (lit 1 true)
  | [1] => lit 0 true
  | [2] => lit 1 true
  | [3] => lit 2 true
  | _ => conj (lit 0 false) (conj (lit 1 false) (lit 2 false))

def goal : ASeq := fun z =>
  if z = [0] ∨ z = [1] ∨ z = [2] ∨ z = [3] ∨ z = [4] then some (form z) else none

/-- The links 0 and 1 are on p, 2 and 3 on q, and 4 on r. The links 0 and 3 end in ¬p ∧ ¬q. -/
def table : Table (Fin 5) where
  loc
    | (0,false) => ([4],[false]) | (0,true) => ([0],[false])
    | (1,false) => ([4],[false]) | (1,true) => ([1],[])
    | (2,false) => ([4],[true,false]) | (2,true) => ([2],[])
    | (3,false) => ([4],[true,false]) | (3,true) => ([0],[true])
    | (4,false) => ([4],[true,true]) | (4,true) => ([3],[])
  adj u v := decide ((u,v) ∈ edges ∨ (v,u) ∈ edges)
where
  /-- The seven edges. -/
  edges : List (Token (Fin 5) × Token (Fin 5)) :=
    [((0,true),(3,true)),((0,false),(2,false)),((1,false),(3,false)),((4,false),(0,false)),
      ((4,false),(1,false)),((4,false),(2,false)),((4,false),(3,false))]

lemma fits : table.Fits form (fun k => if k.val < 2 then 0 else if k.val < 4 then 1 else 2)
    (fun k => if k = 0 ∨ k = 3 then 1 else 0) where
  leaf := by
    rintro ⟨⟨_|_|_|_|_|k,l⟩,_|_⟩
    all_goals first | rfl | exact absurd l (by omega)
  symm := by decide +kernel
  hom := by decide +kernel
  p4 := by decide +kernel
  col := by decide +kernel
  nice := by decide +kernel

lemma at_goal : ∀ u, goal (table.loc u).1 = some (form (table.loc u).1) := by decide +kernel

lemma forms : Forms goal form := by
  intro z B h
  unfold goal at h
  split_ifs at h
  exact (Option.some.inj h).symm

lemma live : ∀ k, ¬ table.Bad form (fun _ => True) k := by decide +kernel

lemma lifts : (Table.linking fits at_goal).Lifts Set.univ :=
  (Table.linking_shows fits at_goal).lifts forms live

/-- The combinatorial proof. -/
def proof : Annals goal := (Table.linking fits at_goal).proof ⟨(0 : Fin 5)⟩ lifts

theorem separated : Separated proof := by
  have h : ∀ u v : Token (Fin 5), u.1 = v.1 → u ≠ v → (table.loc u).1 ≠ (table.loc v).1 := by
    decide +kernel
  exact separated_of_roots _ lifts h

/-- Only link 4 ends over r. So the test connects everything over p ∧ (q ∧ r), and the ends of
the links 0 and 3 are adjacent there and in ¬p ∧ ¬q. Then these two links carry a perfect
matching, and the colouring is not nice. -/
theorem no_joinOK (Y : Annals goal) (t : JoinOK Y) : ¬ SameLinks proof Y := by
  rintro ⟨φ,col,hh⟩
  let g : Token (Fin 5) → Y.W := φ
  have inj : Function.Injective g := φ.injective
  have sur : ∀ y : Y.W, ∃ u, g u = y := φ.surjective
  have loc (u) : (Y.h (g u)).z = (table.loc u).1 ∧ (Y.h (g u)).path = (table.loc u).2 := by
    have s : Hughes.loc (Y.h (g u)) = table.loc u := by
      rw [show Y.h (g u) = (Table.linking fits at_goal).site u from hh u]
      exact (Table.linking fits at_goal).site_loc u
    exact ⟨congrArg Prod.fst s,congrArg Prod.snd s⟩
  have root {u v} (a : Y.C.Adj (g u) (g v)) : (table.loc u).1 = (table.loc v).1 := by
    rw [← (loc u).1,← (loc v).1]; exact same_root (Y.isSkewFibration.1 a)
  have mem {z : Addr} {s : Path} (u) (e : table.loc u = (z,s)) : row Y.h z (g u) s :=
    ⟨(loc u).1.trans (congrArg Prod.fst e),(loc u).2.trans (congrArg Prod.snd e)⟩
  have back {z : Addr} {s : Path} {u} (r : row Y.h z (g u) s) : table.loc u = (z,s) :=
    Prod.ext ((loc u).1.symm.trans r.1) ((loc u).2.symm.trans r.2)
  obtain ⟨J,-,K,-⟩ := t [4] _ rfl
  obtain ⟨M,-⟩ := t [0] _ rfl
  have onlyR : ∀ u s, table.loc u = ([4],true::true::s) → u = (4,false) := by
    rintro ⟨⟨_|_|_|_|_|k,l⟩,_|_⟩ s e <;>
      first | rfl | exact absurd l (by omega) | (simp [table] at e)
  have overQR : ∀ u s, table.loc u = ([4],true::s) →
      u = (4,false) ∨ (∃ s', s = false::s') := by
    rintro ⟨⟨_|_|_|_|_|k,l⟩,_|_⟩ s e <;>
      first | exact .inl rfl | exact absurd l (by omega) | (simp [table] at e; done) |
        (simp [table] at e; exact .inr ⟨[],e.symm⟩)
  -- Everything over q is adjacent to the vertex over r.
  have toR (y : Y.W) (h : y ∈ hit (down (down (row Y.h [4]) true) false)) :
      Y.C.Adj y (g (4,false)) := by
    obtain ⟨w,⟨s,r⟩,a⟩ := K.crosses false y h
    obtain ⟨u,rfl⟩ := sur w
    obtain rfl := onlyR u s (back r)
    exact a
  have p0 : g (0,false) ∈ hit (down (row Y.h [4]) false) := ⟨[],mem _ rfl⟩
  have q3 : g (3,false) ∈ hit (down (row Y.h [4]) true) := ⟨[false],mem _ rfl⟩
  have a3 : Y.C.Adj (g (3,false)) (g (4,false)) := toR _ ⟨[],mem _ rfl⟩
  have H0 : g (0,false) ∈ hit (row Y.h [4]) := ⟨_,mem _ rfl⟩
  have H3 : g (3,false) ∈ hit (row Y.h [4]) := ⟨_,mem _ rfl⟩
  have H4 : g (4,false) ∈ hit (row Y.h [4]) := ⟨_,mem _ rfl⟩
  -- So the ends over p and q are in one component, and the test makes them adjacent.
  have front : Y.C.Adj (g (0,false)) (g (3,false)) := by
    refine J.full _ p0 _ q3 fun S c m => ?_
    obtain ⟨w,⟨s,r⟩,a⟩ := J.crosses false _ p0
    obtain ⟨u,rfl⟩ := sur w
    have w' : g u ∈ S := c H0 ⟨_,r⟩ a m
    have r4 : g (4,false) ∈ S := by
      rcases overQR u s (back r) with rfl|⟨s',rfl⟩
      · exact w'
      · exact c ⟨_,r⟩ H4 (toR _ ⟨s',r⟩) w'
    exact c H4 H3 a3.symm r4
  -- The ends in ¬p ∧ ¬q are the only ones there.
  have rear : Y.C.Adj (g (0,true)) (g (3,true)) := by
    obtain ⟨w,⟨s,r⟩,a⟩ := M.crosses false (g (0,true)) ⟨[],mem _ rfl⟩
    obtain ⟨u,rfl⟩ := sur w
    have : ∀ u s, table.loc u = ([0],true::s) → u = (3,true) := by
      rintro ⟨⟨_|_|_|_|_|k,l⟩,_|_⟩ s e <;>
        first | rfl | exact absurd l (by omega) | (simp [table] at e)
    obtain rfl := this u s (back r)
    exact a
  let U : Set Y.W := {y | ∃ u : Token (Fin 5), (u.1 = 0 ∨ u.1 = 3) ∧ g u = y}
  refine Y.isNice.2 U ?_ ⟨⟨_,(0,false),.inl rfl,rfl⟩,?_⟩
  · rintro _ ⟨u,m,rfl⟩
    have cls : colourClass Y.colouring (g u) = {g (u.1,false),g (u.1,true)} := by
      ext y
      obtain ⟨v,rfl⟩ := sur y
      change Y.colouring.r (φ u) (φ v) ↔ _
      rw [← col u v]
      change u.1 = v.1 ↔ (g v = g (u.1,false) ∨ g v = g (u.1,true))
      rw [inj.eq_iff,inj.eq_iff]
      rcases v with ⟨k,_|_⟩ <;> simp [eq_comm]
    rw [cls]
    refine ⟨Set.ncard_pair fun e => by simpa using inj e,?_⟩
    rintro _ (rfl|rfl)
    · exact ⟨(u.1,false),m,rfl⟩
    · exact ⟨(u.1,true),m,rfl⟩
  · have key (k l : Fin 5) (hk : (k = 0 ∧ l = 3) ∨ (k = 3 ∧ l = 0)) (b : Bool)
        (a : Y.C.Adj (g (k,b)) (g (l,b))) : ∃! y, y ∈ U ∧ Y.C.Adj (g (k,b)) y := by
      refine ⟨g (l,b),⟨⟨_,by rcases hk with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp,rfl⟩,a⟩,?_⟩
      rintro _ ⟨⟨v,m,rfl⟩,e⟩
      have : ∀ k l : Fin 5, ((k = 0 ∧ l = 3) ∨ (k = 3 ∧ l = 0)) → ∀ b, ∀ v : Token (Fin 5),
          (v.1 = 0 ∨ v.1 = 3) → (table.loc (k,b)).1 = (table.loc v).1 → v = (k,b) ∨ v = (l,b) := by
        decide +kernel
      rcases this k l hk b v m (root e) with rfl|rfl
      · exact (Y.C.irrefl e).elim
      · rfl
    rintro _ ⟨⟨k,b⟩,m,rfl⟩
    rcases m with rfl|rfl
    · exact key 0 3 (.inl ⟨rfl,rfl⟩) b (by cases b; exacts [front,rear])
    · exact key 3 0 (.inr ⟨rfl,rfl⟩) b (by cases b; exacts [front.symm,rear.symm])

/-- No proof in LK, with or without weakening and Mix, translates to a combinatorial proof with
the links of this separated one, whatever its edges are. So the construction in the proof of
Theorem 11 is not always possible. -/
theorem construction_fails : Separated proof ∧
    ∀ (p : Weak.Full.FPT) (hp : Weak.Full.FProves p goal) (o : p.Ordinary),
      ¬ SameLinks proof (Weak.Full.toCombinatorialProof hp o) :=
  ⟨separated,fun p hp o => no_joinOK _ (FullImage.weak ⟨p,hp,o,Image.iso_refl _⟩).join⟩

end Links

end PWS.LKStar.Hughes.Carbone
