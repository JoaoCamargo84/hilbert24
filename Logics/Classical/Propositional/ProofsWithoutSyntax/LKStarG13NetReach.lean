import ProofsWithoutSyntax.LKStarG13NetMove
import ProofsWithoutSyntax.LKStarG13NetCorrect
import ProofsWithoutSyntax.LKStarUnitECompoundHollow
import ProofsWithoutSyntax.LKStarUnitECopyExample

/-!
# G13 I4: McKinley's cut elimination between Annals proofs with ⊤ and ⊥

Two Annals proofs with a cut give a net. If both use the cut formula the net has one cut. If only one
uses it, the cut is void. This is always so for ⊤ against ⊥, because ⊥ has no witness.

`i4`: the net is correct, every reduction keeps this, every run of the strategy is finite and stops
exactly at a net without cuts, and such a net is an Annals proof over the residual sequent.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Net

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Perm (Addr ASeq NetAt Val andVal)
open PWS.LKStar.Units.Structural.Compound (Cell Row Rows live ctx ends Sound View FitsAt Frame Target
  enumerate_first present_head realize tag even odd inj_even inj_odd)
open PWS.LKStar.Units.Structural.Compound.Cell (gap hit)
open PWS.LKStar.Units.Structural.Wide (bag Raw both left right bag_append bag_cons bag_mem Enumerates)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.McKinley (Within Clean)

variable {ι : Type} {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {X : Annals Γ} {Y : Annals Δ}
  {Z : Annals Ω} {zs ws : List Addr} {l m r : Rows} {x y : Cell ℕ} {N M : State ℕ}

/-! ## The net of a cut -/

/-- The net of a cut between the first cells of two rows. -/
def start : Cell ℕ → Cell ℕ → Rows → Rows → State ℕ
  | .hit a, .hit b, l, m => ⟨[⟨a,b⟩],[],l ++ m⟩
  | .hit a, .gap _, l, m => ⟨[],[.hit a],l ++ m⟩
  | .gap _, .hit b, l, m => ⟨[],[.hit b],l ++ m⟩
  | .gap _, .gap _, l, m => ⟨[],[],l ++ m⟩

/-- Two rows without a common wire. -/
def Apart (l m : Row ι) : Prop := ∀ u ∈ ends l, ∀ v ∈ ends m, u.1 ≠ v.1

lemma Apart.disjoint {l m : Row ι} (h : Apart l m) : Disjoint (ends l) (ends m) :=
  Multiset.disjoint_left.mpr fun {u} a b => h u a u b rfl

lemma apart_tag (l m : Rows) : Apart (tag even l) (tag odd m) := by
  intro u a v b e
  rw [Compound.ends_tag] at a b
  obtain ⟨x,-,rfl⟩ := Multiset.mem_map.mp a
  obtain ⟨y,-,rfl⟩ := Multiset.mem_map.mp b
  have t : even x.1 = odd y.1 := e
  unfold even odd at t
  omega

/-- N is the net of the cut of X against Y. The trees, the names of the wires and the order of the
roots are arbitrary. -/
def Starts (i j : Addr) (X : Annals Γ) (Y : Annals Δ) (zs ws : List Addr) (N : State ℕ) : Prop :=
  ∃ x y l m, Enumerates Γ (i :: zs) ∧ Enumerates Δ (j :: ws) ∧ View X (i :: zs) (x :: l) ∧
    View Y (j :: ws) (y :: m) ∧ Sound (x :: l) ∧ Sound (y :: m) ∧ Apart (x :: l) (y :: m) ∧
    N = start x y l m

theorem exists_start (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (hX : JoinOK X)
    (hY : JoinOK Y) : ∃ zs ws N, Starts i j X Y zs ws N := by
  obtain ⟨zs,e⟩ := enumerate_first a f.first
  obtain ⟨ws,d⟩ := enumerate_first b f.second
  obtain ⟨x,l,u,s⟩ := present_head a.inc e hX
  obtain ⟨y,m,v,t⟩ := present_head b.inc d hY
  exact ⟨zs,ws,_,x.rename even,y.rename odd,tag even l,tag odd m,e,d,u.rename inj_even,v.rename inj_odd,
    s.tagged inj_even,t.tagged inj_odd,apart_tag (x :: l) (y :: m),rfl⟩

/-- The trees of the start net. -/
lemma start_vals (x y : Cell ℕ) (l m : Rows) :
    (∃ a b, x = .hit a ∧ y = .hit b ∧ (start x y l m).vals = andVal a b :: (live l ++ live m)) ∨
      (x.val = none ∨ y.val = none) ∧ (start x y l m).cuts = [] ∧
        (start x y l m).vals.Perm (live ((x :: l) ++ (y :: m))) := by
  cases x with
  | gap A =>
    cases y with
    | gap B => exact .inr ⟨.inl rfl,rfl,by simp [start,State.vals]⟩
    | hit b => exact .inr ⟨.inl rfl,rfl,by simp [start,State.vals,List.perm_middle.symm]⟩
  | hit a =>
    cases y with
    | gap B => exact .inr ⟨.inr rfl,rfl,by simp [start,State.vals]⟩
    | hit b => exact .inl ⟨a,b,rfl,rfl,by simp [start,State.vals,Cut.val]⟩

lemma start_roots (x y : Cell ℕ) (l m : Rows) : (start x y l m).roots = l ++ m := by
  cases x <;> cases y <;> rfl

lemma start_good (fit : y.ty = x.ty.dual) (h : Sound (x :: l)) (k : Sound (y :: m))
    (d : Apart (x :: l) (y :: m)) : (start x y l m).Good := by
  rcases start_vals x y l m with ⟨a,b,rfl,rfl,e⟩|⟨-,c,e⟩
  · have S := h.tensor k d.disjoint
    refine ⟨?_,?_,by rw [e]; simp⟩
    · intro c m
      obtain rfl := List.mem_singleton.mp m
      exact fit
    · obtain ⟨n,q⟩ := S.raw
      refine ⟨n,?_⟩
      rw [e]
      simpa using q
  · have S := h.mix k d.disjoint
    have S' : Sound ((start x y l m).vals.map Cell.hit) := by
      have p : live ((start x y l m).vals.map Cell.hit) = (start x y l m).vals := by
        induction (start x y l m).vals with
        | nil => rfl
        | cons v t ih => rw [List.map_cons,Compound.live_hit,ih]
      refine Compound.sound_of (by rw [p]; exact S.build.perm e.symm) ?_
      unfold ends
      rw [p,Wide.bag_perm e]
      exact S.nd
    have p : live ((start x y l m).vals.map Cell.hit) = (start x y l m).vals := by
      induction (start x y l m).vals with
      | nil => rfl
      | cons v t ih => rw [List.map_cons,Compound.live_hit,ih]
    refine ⟨by rw [c]; simp,?_,?_⟩
    · obtain ⟨n,q⟩ := S'.raw
      exact ⟨n,p ▸ q⟩
    · exact p ▸ S'.ne

lemma sound_live_ne {l : Row ι} (h : Sound l) : ∃ u, u ∈ ends l := by
  obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ h.ne
  obtain ⟨u,hu⟩ := supp_nonempty v.2
  exact ⟨u,bag_mem.mpr ⟨v,m,hu⟩⟩

/-- The tensors of a row use its wires. -/
lemma tens_bag {l : List (Val ι)} {P : McKinley.Arm ι} (h : Tens l P) :
    P.1 + P.2 ≤ bag l ∧ (∃ u, u ∈ P.1) ∧ ∃ u, u ∈ P.2 := by
  obtain ⟨v,m,a⟩ := h
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
  refine ⟨le_trans ?_ (?_ : v.toks ≤ bag l),a.ne⟩
  · have := a.le
    rwa [show McKinley.supp (wearV v).1 (wearV v).2 = v.toks from supp_wear _ _] at this
  · obtain ⟨p,q,rfl⟩ := List.append_of_mem k
    rw [bag_append,bag_cons]
    exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)

lemma tens_app {l m : List (Val ι)} {P : McKinley.Arm ι} : Tens (l ++ m) P ↔ Tens l P ∨ Tens m P := by
  unfold Tens McKinley.Tens
  simp only [List.map_append,List.mem_append,or_and_right,exists_or]

lemma tens_perm {l m : List (Val ι)} (h : l.Perm m) {P : McKinley.Arm ι} : Tens l P ↔ Tens m P := by
  unfold Tens McKinley.Tens
  simp only [(h.map wearV).mem_iff]

/-- Deleting the wires of one of two rows deletes nothing of the other. -/
lemma clean_side {l m : Row ι} (d : Apart l m) {P : McKinley.Arm ι} (h : Tens (live l ++ live m) P) :
    Clean {i | ∃ u ∈ ends l, u.1 = i} P := by
  rcases tens_app.mp h with h|h
  · obtain ⟨le,-,-⟩ := tens_bag h
    exact iff_of_true (fun u m => ⟨u,Multiset.mem_of_le le (Multiset.mem_add.mpr (.inl m)),rfl⟩)
      fun u m => ⟨u,Multiset.mem_of_le le (Multiset.mem_add.mpr (.inr m)),rfl⟩
  · obtain ⟨le,⟨u,hu⟩,v,hv⟩ := tens_bag h
    refine iff_of_false (fun w => ?_) fun w => ?_
    · obtain ⟨z,a,e⟩ := w u hu
      exact d z a u (Multiset.mem_of_le le (Multiset.mem_add.mpr (.inl hu))) e
    · obtain ⟨z,a,e⟩ := w v hv
      exact d z a v (Multiset.mem_of_le le (Multiset.mem_add.mpr (.inr hv))) e

/-- A void cut at the start disappears with the proof that uses its formula. -/
lemma start_anchored (h : Sound (x :: l)) (k : Sound (y :: m)) (d : Apart (x :: l) (y :: m)) :
    Anchored (start x y l m) := by
  have p := (start_vals x y l m).resolve_left
  cases x with
  | gap A =>
    cases y with
    | gap B => exact .inl rfl
    | hit b =>
      obtain ⟨-,-,p⟩ := p (by rintro ⟨_,_,e,-⟩; cases e)
      refine .inr ⟨{i | ∃ u ∈ ends (.hit b :: m), u.1 = i},?_,fun P t => ?_,?_⟩
      · intro t q u hu
        obtain rfl := List.mem_singleton.mp q
        exact ⟨u,by rw [Compound.ends_cons]; exact Multiset.mem_add.mpr (.inl hu),rfl⟩
      · refine clean_side (l:=.hit b :: m) (m:=.gap A :: l) (fun u a v b e => d v b u a e.symm) ?_
        refine (tens_perm (p.trans ?_)).mp t
        rw [Compound.live_app]
        exact List.perm_append_comm
      · obtain ⟨u,hu⟩ := sound_live_ne h
        refine ⟨u,?_,?_⟩
        · rw [Wide.bag_perm p,Compound.live_app,bag_append]
          exact Multiset.mem_add.mpr (.inl hu)
        · rintro ⟨v,hv,e⟩
          exact d u hu v hv e.symm
  | hit a =>
    cases y with
    | hit b => exact .inl rfl
    | gap B =>
      obtain ⟨-,-,p⟩ := p (by rintro ⟨_,_,-,e,-⟩; cases e)
      refine .inr ⟨{i | ∃ u ∈ ends (.hit a :: l), u.1 = i},?_,fun P t => ?_,?_⟩
      · intro t q u hu
        obtain rfl := List.mem_singleton.mp q
        exact ⟨u,by rw [Compound.ends_cons]; exact Multiset.mem_add.mpr (.inl hu),rfl⟩
      · refine clean_side d ?_
        have := (tens_perm p).mp t
        rwa [Compound.live_app] at this
      · obtain ⟨u,hu⟩ := sound_live_ne k
        refine ⟨u,?_,?_⟩
        · rw [Wide.bag_perm p,Compound.live_app,bag_append]
          exact Multiset.mem_add.mpr (.inr hu)
        · rintro ⟨v,hv,e⟩
          exact d v hv u hu e

/-! ## The nets of a cut -/

theorem Starts.facts (f : Frame Γ Δ Ω i j A) (s : Starts i j X Y zs ws N) :
    N.Good ∧ Anchored N ∧ Enumerates Ω (zs ++ ws) ∧ FitsAt Ω (zs ++ ws) N.roots := by
  obtain ⟨x,y,l,m,e,d,u,v,h,k,o,rfl⟩ := s
  obtain ⟨hx,hl⟩ := f.tail e u.1
  obtain ⟨hy,hm⟩ := f.swap.tail d v.1
  refine ⟨start_good (by rw [hx,hy]) h k o,start_anchored h k o,f.enumerates e d,?_⟩
  rw [start_roots]
  exact hl.app hm

/-- In a cut on ⊤ or ⊥, and on every formula without a witness, the cut is void. -/
theorem Starts.void (f : Frame Γ Δ Ω i j A) (h : Compound.Hollow A ∨ Compound.Hollow A.dual)
    (s : Starts i j X Y zs ws N) : N.cuts = [] := by
  obtain ⟨x,y,l,m,e,d,u,v,-,-,-,rfl⟩ := s
  have hx := (f.tail e u.1).1
  have hy := (f.swap.tail d v.1).1
  cases x with
  | gap => cases y <;> rfl
  | hit a =>
    cases y with
    | gap => rfl
    | hit b =>
      rcases h with h|h
      · exact ((Compound.hollow_tree a.1).mp (by rw [show a.1 = A from hx]; exact h)).elim a.2
      · exact ((Compound.hollow_tree b.1).mp (by rw [show b.1 = A.dual from hy]; exact h)).elim b.2

/-- Any sequence of steps of the strategy. -/
abbrev Run := Relation.ReflTransGen Act

lemma Run.steps (h : Run N M) : Steps N M := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.trans s.steps.to_reflTransGen

/-- The property of the void cuts lasts. -/
lemma Run.anchored (h : Run N M) (a : Anchored N) : Anchored M := by
  induction h with
  | refl => exact a
  | tail _ s _ => exact .inl s.voids

/-- A net without cuts is an Annals proof. -/
theorem net_proof (g : M.Good) (e : M.cuts = []) (v : live M.voids = []) (hi : Perm.Incomp Ω)
    (en : Enumerates Ω zs) (t : FitsAt Ω zs M.roots) : ∃ Z : Annals Ω, View Z zs M.roots ∧ JoinOK Z := by
  have p : M.vals = live M.roots := by
    rw [State.vals,e,Compound.live_app,v]; rfl
  exact realize hi en t ⟨p ▸ g.raw,p ▸ g.ne⟩

/-- Z is a result of McKinley's reductions for the cut of X against Y. -/
def Reaches (i j : Addr) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) : Prop :=
  ∃ zs ws N M, Starts i j X Y zs ws N ∧ Steps N M ∧ M.cuts = [] ∧ live M.voids = [] ∧
    View Z (zs ++ ws) M.roots

/-- **McKinley's cut elimination with ⊤ and ⊥.** The net of a cut is correct. Every reduction keeps
this and the conclusion. The strategy has only finite runs, and a run stops exactly at a net without
cuts. A net without cuts is an Annals proof over the residual sequent. -/
theorem i4 (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (hi : Perm.Incomp Ω)
    (hX : JoinOK X) (hY : JoinOK Y) :
    (∃ zs ws N, Starts i j X Y zs ws N) ∧ ∀ zs ws N, Starts i j X Y zs ws N →
      (∀ M, Steps N M → M.Good ∧ ctx M.roots = ctx N.roots) ∧
      Acc (fun b a => Act a b) N ∧
      (∀ M, Run N M → ((¬ ∃ L, Act M L) ↔ M.cuts = [] ∧ live M.voids = [])) ∧
      ∀ M, Steps N M → M.cuts = [] → live M.voids = [] →
        ∃ Z : Annals Ω, View Z (zs ++ ws) M.roots ∧ JoinOK Z := by
  refine ⟨exists_start f a b hX hY,fun zs ws N s => ?_⟩
  obtain ⟨g,an,en,t⟩ := s.facts f
  refine ⟨fun M h => ⟨h.good g,h.conclusion⟩,Act.ends g,fun M h => ?_,fun M h e v => ?_⟩
  · exact Act.stops_iff (h.steps.good g) (h.anchored an)
  · exact net_proof (h.good g) e v hi en (t.replace h.conclusion)

/-- Every result passes the test, and there is one. -/
theorem i4_results (f : Frame Γ Δ Ω i j A) (a : Target Γ) (b : Target Δ) (hi : Perm.Incomp Ω)
    (hX : JoinOK X) (hY : JoinOK Y) :
    (∃ Z : Annals Ω, Reaches i j X Y Z) ∧ ∀ Z : Annals Ω, Reaches i j X Y Z → JoinOK Z := by
  constructor
  · obtain ⟨⟨zs,ws,N,s⟩,all⟩ := i4 f a b hi hX hY
    obtain ⟨-,ac,st,fin⟩ := all zs ws N s
    have : ∀ L, Acc (fun b a => Act a b) L → Run N L → ∃ M, Run N M ∧ ¬ ∃ L, Act M L := by
      intro L ac
      induction ac with
      | intro L _ ih =>
        intro r
        by_cases h : ∃ M, Act L M
        · obtain ⟨M,h⟩ := h
          exact ih M h (r.tail h)
        · exact ⟨L,r,h⟩
    obtain ⟨M,r,h⟩ := this N ac .refl
    obtain ⟨e,v⟩ := (st M r).mp h
    obtain ⟨Z,w,-⟩ := fin M r.steps e v
    exact ⟨Z,zs,ws,N,M,s,r.steps,e,v,w⟩
  · rintro Z ⟨zs,ws,N,M,s,h,e,v,w⟩
    obtain ⟨g,-,en,t⟩ := s.facts f
    have g := h.good g
    have p : M.vals = live M.roots := by
      rw [State.vals,e,Compound.live_app,v]; rfl
    exact w.join hi en ⟨p ▸ g.raw,p ▸ g.ne⟩

end PWS.LKStar.Units.Structural.G13.Net
