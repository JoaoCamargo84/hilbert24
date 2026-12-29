import ProofsWithoutSyntax.LKStarG12ReserveStep
import ProofsWithoutSyntax.LKStarHughesMixFree

/-!
# Pulling restricted lifting through the two branches of a conjunction
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A B : Formula} {c i j : Addr} {b : Bool}
  {X : Linking Γ} {Y : Linking Δ} {S : Set Loc} {K : Set X.ι}
  {L : Set (X.ι ⊕ Y.ι)} {M : Set Y.ι} {P : Addr → Prop}

lemma lifts_on (h : X.LiftsIn S K)
    (ok : ∀ u : Token X.ι, u.1 ∈ K → ∀ y, (raw Γ).Adj (X.loc u) y → y ∈ S) :
    X.Lifts K := fun u m y e => h m (ok u m y e) e

lemma inside_lifts (h : Off P X K) (k : Inside P X K) : X.Lifts K :=
  lifts_on h fun u m y e => (show P y.1 from e.1 ▸ k u m)

variable (f : Plant Γ Ω i c false A B) (g : Plant Δ Ω j c true A B)

lemma lift_left (h : (X.conjoin Y f g).LiftsIn S L) :
    X.LiftsIn (plant i c false ⁻¹' S) (Sum.inl ⁻¹' L) := by
  rintro ⟨k,s⟩ m y my r
  obtain ⟨a,t⟩ := (raw_leaf r).2
  obtain ⟨⟨n|n,x⟩,mn,e,o⟩ := h (u:=(.inl k,s)) m my ((f.adj (X.leaf (k,s)) t).mpr r)
  · exact ⟨(n,x),mn,e,fun z => o ((f.adj (X.leaf (n,x)) t).mpr z)⟩
  · exact (o (f.across g t (Y.leaf (n,x)) (r.1.symm.trans e.1) e.2).symm).elim

lemma lift_right (h : (X.conjoin Y f g).LiftsIn S L) :
    Y.LiftsIn (plant j c true ⁻¹' S) (Sum.inr ⁻¹' L) := by
  rintro ⟨k,s⟩ m y my r
  obtain ⟨a,t⟩ := (raw_leaf r).2
  obtain ⟨⟨n|n,x⟩,mn,e,o⟩ := h (u:=(.inr k,s)) m my ((g.adj (Y.leaf (k,s)) t).mpr r)
  · exact (o (f.across g (X.leaf (n,x)) t e.1 (r.1.symm.trans e.2))).elim
  · exact ⟨(n,x),mn,e,fun z => o ((g.adj (Y.leaf (n,x)) t).mpr z)⟩

lemma reach_iff (h : Off P (X.conjoin Y f g) L) (z : P c) :
    X.Reaches (Sum.inl ⁻¹' L) i ↔ Y.Reaches (Sum.inr ⁻¹' L) j := by
  constructor
  · rintro ⟨⟨k,s⟩,m,e⟩
    obtain ⟨p,a,t⟩ := spot_exists B
    have w : Leaf Δ (j,p) a := ⟨_,g.root,t⟩
    have u : P (plant j c true (j,p)).1 := by rw [plant_at]; exact z
    obtain ⟨⟨n|n,x⟩,mn,d,o⟩ := h (u:=(.inl k,s)) m (y:=plant j c true (j,p)) u
      (f.across g (X.leaf (k,s)) w e rfl)
    · exact (o (f.across g (X.leaf (n,x)) w ((X.hom d).1.symm.trans e) rfl)).elim
    · exact ⟨(n,x),mn,d.2⟩
  · rintro ⟨⟨k,s⟩,m,e⟩
    obtain ⟨p,a,t⟩ := spot_exists A
    have w : Leaf Γ (i,p) a := ⟨_,f.root,t⟩
    have u : P (plant i c false (i,p)).1 := by rw [plant_at]; exact z
    obtain ⟨⟨n|n,x⟩,mn,d,o⟩ := h (u:=(.inr k,s)) m (y:=plant i c false (i,p)) u
      (f.across g w (Y.leaf (k,s)) rfl e).symm
    · exact ⟨(n,x),mn,d.1⟩
    · exact (o (f.across g w (Y.leaf (n,x)) rfl ((Y.hom d).1.symm.trans e)).symm).elim

lemma plant_side {q : Bool} {l : Loc} {a : Atom ℕ} (f : Plant Γ Ω i c b A B)
    (h : Leaf Γ l a) : Under c q (plant i c b l) ↔ l.1 = i ∧ b = q := by
  refine ⟨fun z => ?_,fun z => ?_⟩
  · have n := (f.plant_root h).mp z.1
    obtain ⟨p,rfl,t⟩ := h.at_root f.root n
    rw [plant_at] at z
    obtain ⟨_,w,e⟩ := z
    exact ⟨rfl,(List.cons.inj e).1⟩
  · obtain ⟨p,rfl,t⟩ := h.at_root f.root z.1
    rw [plant_at]
    exact ⟨rfl,p,congrArg (fun v => v::p) z.2⟩

lemma avoiding_lift {X : Linking Γ} {i c : Addr} {b : Bool} (f : Plant Γ Ω i c b A B)
    (q : Bool) {K : Set X.ι} (h : X.LiftsIn (plant i c b ⁻¹' {l | ¬ Under c (!q) l}) K)
    (a : ∀ u : Token X.ι, u.1 ∈ K → ¬ Under c (!q) (plant i c b (X.loc u))) :
    X.Lifts K := by
  refine lifts_on h ?_
  intro u m y r
  obtain ⟨w,p⟩ := (raw_leaf r).2
  intro z
  obtain ⟨e,k⟩ := (plant_side f p).mp z
  exact a u m ((plant_side f (X.leaf u)).mpr ⟨r.1.trans e,k⟩)

/-- A nonempty lifting set contains every couple meeting this root. -/
def Rigid (X : Linking Γ) (c : Addr) : Prop :=
  ∀ ⦃K⦄, X.Lifts K → K.Nonempty → ∀ u : Token X.ι, (X.loc u).1 = c → u.1 ∈ K

lemma rigid_conjoin
    (l : ∀ ⦃K⦄, X.Lifts K → K.Nonempty → K = Set.univ)
    (r : ∀ ⦃K⦄, Y.Lifts K → K.Nonempty → K = Set.univ)
    (p : X.Reaches Set.univ i) (w : Y.Reaches Set.univ j)
    (q : Bool) : Rigid ((X.conjoin Y f g).project f.out q) c := by
  intro K k n
  let J : Set (X.ι ⊕ Y.ι) := Subtype.val '' K
  have a : (X.conjoin Y f g).LiftsIn {u | ¬ Under c (!q) u} J := carry_lifts.mp k
  have off (u : Token (X.ι ⊕ Y.ι)) (m : u.1 ∈ J) :
      ¬ Under c (!q) ((X.conjoin Y f g).loc u) := by
    obtain ⟨i,b⟩ := u
    obtain ⟨v,_,rfl⟩ := m
    exact v.property b
  have lh : X.Lifts (Sum.inl ⁻¹' J) :=
    avoiding_lift f q (lift_left f g a) (fun u m => off (.inl u.1,u.2) m)
  have rh : Y.Lifts (Sum.inr ⁻¹' J) :=
    avoiding_lift g q (lift_right f g a) (fun u m => off (.inr u.1,u.2) m)
  have allL (v : X.ι) (m : Sum.inl v ∈ J) : Sum.inl ⁻¹' J = (Set.univ : Set X.ι) :=
    l lh ⟨v,m⟩
  have allR (v : Y.ι) (m : Sum.inr v ∈ J) : Sum.inr ⁻¹' J = (Set.univ : Set Y.ι) :=
    r rh ⟨v,m⟩
  have mark (u : Token (X.ι ⊕ Y.ι)) (m : u.1 ∈ J) (e : ((X.conjoin Y f g).loc u).1 = c) :
      Under c q ((X.conjoin Y f g).loc u) :=
    (side_or f.out ((X.conjoin Y f g).leaf _) e q).resolve_right (off u m)
  have take (u : Token (X.ι ⊕ Y.ι)) (h : Under c q ((X.conjoin Y f g).loc u)) : u.1 ∈ J := by
    obtain ⟨v|v,m⟩ : J.Nonempty := n.image _
    · have eq := allL v m
      obtain ⟨t,_,e⟩ := p
      have a := mark (.inl t.1,t.2) (show t.1 ∈ Sum.inl ⁻¹' J from eq ▸ Set.mem_univ _)
        ((f.plant_root (X.leaf t)).mpr e)
      have d := ((plant_side f (X.leaf t)).mp a).2
      rcases u with ⟨u|u,b⟩
      · exact (show u ∈ Sum.inl ⁻¹' J from eq ▸ Set.mem_univ _)
      · exact (Bool.false_ne_true (d.trans ((plant_side g (Y.leaf (u,b))).mp h).2.symm)).elim
    · have eq := allR v m
      obtain ⟨t,_,e⟩ := w
      have a := mark (.inr t.1,t.2) (show t.1 ∈ Sum.inr ⁻¹' J from eq ▸ Set.mem_univ _)
        ((g.plant_root (Y.leaf t)).mpr e)
      have d := ((plant_side g (Y.leaf t)).mp a).2
      rcases u with ⟨u|u,b⟩
      · exact (Bool.false_ne_true (((plant_side f (X.leaf (u,b))).mp h).2.trans d.symm)).elim
      · exact (show u ∈ Sum.inr ⁻¹' J from eq ▸ Set.mem_univ _)
  rintro ⟨v,b⟩ e
  have eq := (strip_root c ((X.conjoin Y f g).loc (v.val,b))).symm.trans e
  obtain ⟨v',m,d⟩ := take (v.val,b) ((side_or f.out ((X.conjoin Y f g).leaf _) eq q).resolve_right
    (v.property b))
  exact (show v' = v from Subtype.ext d) ▸ m

theorem rigid_start {U : Image.Annals Γ} {V : Image.Annals Δ}
    (frame : Compound.Frame Γ Δ Ω i j A) (e : Clear Ω c)
    (x : Atomic.StrongAt U 0) (y : Atomic.StrongAt V 0) (q : Bool) :
    Rigid (((ofAnnals U).encode (ofAnnals V) frame e).project cut_at q) c :=
  rigid_conjoin (plant_first frame e) (plant_second frame e)
    (fun _ => mixfree_whole x) (fun _ => mixfree_whole y)
    ((ofAnnals_reaches U i).mpr (strongAt_meets x (by rw [frame.first]; simp)))
    ((ofAnnals_reaches V j).mpr (strongAt_meets y (by rw [frame.second]; simp))) q

/-- A lifting part in either conjunct must still use its port. -/
lemma rigid_meets (r : Rigid X c) (p : X.Reaches Set.univ c)
    (a : Γ c = some (conj A B)) (q : Bool) {M : Set (X.project a q).ι}
    (l : (X.project a q).Lifts M) (n : M.Nonempty) : (X.project a q).Reaches M c := by
  by_contra k
  have off (u : Token X.ι) (m : u.1 ∈ Subtype.val '' M) : (X.loc u).1 ≠ c := by
    intro e
    obtain ⟨i,b⟩ := u
    obtain ⟨v,t,rfl⟩ := m
    exact k ⟨(v,b),t,(strip_root _ _).trans e⟩
  have h : X.Lifts (Subtype.val '' M) :=
    lifts_on (carry_lifts.mp l) (fun u m _ e d => off u m (e.1.trans d.1))
  obtain ⟨u,_,e⟩ := p
  exact off u (r h (n.image _) u e) e

/-- A lifting part of the opened disjunction uses every port used at either child. -/
lemma rigid_open {D E : Formula} (f : Fresh Γ c) (a : Γ c = some (conj A B))
    (q : Bool) (k : cond q B A = disj D E) (r : Rigid (X.project a q) c)
    {M : Set (X.opened f a q k).ι} (l : (X.opened f a q k).Lifts M) (n : M.Nonempty)
    (u : Token (X.opened f a q k).ι)
    (p : ((X.opened f a q k).loc u).1 = 0::c ∨ ((X.opened f a q k).loc u).1 = 1::c) :
    u.1 ∈ M := by
  have h : (X.project a q).Lifts (Subtype.val '' M) := liftsIn_univ.mp (carry_lifts.mp l)
  have live : ((X.project a q).loc (u.1.val,u.2)).1 = c := by
    by_contra e
    have w := ((X.project a q).leaf (u.1.val,u.2)).live
    rw [Function.update_of_ne e] at w
    change (unpar c ((X.project a q).loc (u.1.val,u.2))).1 = _ ∨
      (unpar c ((X.project a q).loc (u.1.val,u.2))).1 = _ at p
    rw [unpar_off e] at p
    exact p.elim (f.off w).1 (f.off w).2
  obtain ⟨t,m,w⟩ := r h (n.image _) (u.1.val,u.2) live
  exact (show t = u.1 from Subtype.ext w) ▸ m

end PWS.LKStar.G12.Outer
