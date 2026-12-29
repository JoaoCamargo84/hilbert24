import ProofsWithoutSyntax.LKStarUnitEElementaryAtomic
import ProofsWithoutSyntax.LKStarUnitEElementaryCoordinates
import ProofsWithoutSyntax.LKStarUnitEElementaryConverse

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.CutTree (Node State Diagram Same)
open PWS.LKStar.CutTree (Touch)
open PWS.LKStar.Units.Image (Site Annals Drop Drops Plain JoinOK UnitOK Collapse)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Relation (ReflTransGen)

/-! # The local outcome of one phase

A box is opened at the two ports, worked down to a graph and read out.
Both calculi share this part. The weak one then removes twins until none
are left. -/

variable {i j : Addr} {A : Formula} {l r o : Node} {Γ Δ Ω : ASeq} {w : Bool}
  {X : Annals Γ} {Y : Annals Δ} {U Z Z' : Annals Ω} {b c : Box}

/-- The two calculations, with the weak one last. -/
def rule : Bool → Calculation
  | false => fun f X Y Z => Reduce f X Y Z
  | true => fun f X Y Z => WeakReduce f X Y Z

theorem rule_lawful (w : Bool) : Lawful (rule w) := by
  cases w
  · exact full_lawful
  · exact weak_lawful

/-- After the readout. The full calculus keeps the graph. -/
def Settle (w : Bool) (U Z : Annals Ω) : Prop :=
  ReflTransGen (fun U Z => w = true ∧ Drop U Z) U Z ∧ (w = true → Plain Z)

theorem settle_full : Settle false U Z ↔ U = Z := by
  constructor
  · rintro ⟨p,_⟩
    induction p with
    | refl => rfl
    | tail _ h _ => cases h.1
  · rintro rfl
    exact ⟨.refl,fun h => by cases h⟩

lemma drop_map (h : Drop U Z) (e : Z.toData.Iso Z'.toData) : Drop U Z' := by
  obtain ⟨f,x,y,t,n,k,r⟩ := h
  obtain ⟨g,a,c,m⟩ := e
  let g' : Z.W ≃ Z'.W := g
  have th := Units.Image.thins_of_iso (X:=Z) (Z:=Z') g' a c m
  refine ⟨f ∘ g'.symm,x,y,⟨t.inj.comp th.inj,fun u => (th.site u).trans (t.site _),
    fun u v => (th.adj u v).trans (t.adj _ _),fun u v => (th.colour u v).trans (t.colour _ _),
    fun x => ?_⟩,n,k,fun w => ?_⟩
  · obtain ⟨u,q⟩ := t.reps x
    exact ⟨g' u,by simpa using q⟩
  · rw [← r w]
    exact ⟨fun ⟨u,q⟩ => ⟨_,q⟩,fun ⟨u,q⟩ => ⟨g' u,by simpa using q⟩⟩

/-- Removing twins one at a time computes the collapse, exactly. -/
theorem settle_weak : (∃ V, U.toData.Iso V.toData ∧ Settle true V Z) ↔ Collapse U Z := by
  constructor
  · rintro ⟨V,e,p,n⟩
    have d : Drops V Z := forward id (fun h => h.2) p
    exact ⟨(Units.Image.Thin.of_iso e).trans d.thin,n rfl⟩
  · intro h
    obtain ⟨Y,d,n,e⟩ := Units.Image.collapse_drops.mp h
    rcases Relation.ReflTransGen.cases_tail d with rfl|⟨W,d,k⟩
    · exact ⟨Z,e,.refl,fun _ => h.2⟩
    · refine ⟨U,iso_refl _,?_,fun _ => h.2⟩
      exact (forward (s:=fun U Z => true = true ∧ Drop U Z) id (fun h => ⟨rfl,h⟩) d).tail
        ⟨rfl,drop_map k e⟩

/-- Exactly how many vertices the weak phase removes. -/
theorem settle_count (h : Settle true U Z) :
    Units.Image.pairs Z = Units.Image.pairs U ∧
      Units.Image.singles Z ≤ Units.Image.singles U := by
  obtain ⟨p,n⟩ := h
  clear n
  induction p with
  | refl => exact ⟨rfl,le_rfl⟩
  | tail _ h ih =>
    obtain ⟨a,b⟩ := h.2.counts
    exact ⟨a.trans ih.1,by omega⟩

theorem rule_iff (f : Frame Γ Δ Ω i j A) :
    rule w f X Y Z ↔ ∃ U, Reduce f X Y U ∧ Settle w U Z := by
  cases w
  · constructor
    · exact fun h => ⟨Z,h,settle_full.mpr rfl⟩
    · rintro ⟨U,h,k⟩
      obtain rfl := settle_full.mp k
      exact h
  · constructor
    · rintro ⟨U,h,k⟩
      obtain ⟨V,e,s⟩ := settle_weak.mpr k
      exact ⟨V,h.map (iso_refl _) (iso_refl _) e,s⟩
    · rintro ⟨U,h,k⟩
      exact ⟨U,h,settle_weak.mp ⟨U,iso_refl _,k⟩⟩

/-! ## Opening, working and reading out -/

lemma Represents.self (l : Node) : Represents l l.X := ⟨_,l.own,iso_refl _⟩

theorem chart_steps {zs ws : List Addr} {x y : Slot} {p q a d : Rows}
    (g : Calculate graphs x p y q a d) :
    ReflTransGen Inside (.chart zs ws (.cut (rank x.ty) x p y q)) (.chart zs ws (.val a d)) :=
  forward (Box.chart zs ws) (fun k => Inside.tick k) (calculate_steps g)

lemma from_chart {zs ws : List Addr} {a : Panel} {c : Box}
    (h : ReflTransGen Inside (.chart zs ws a) c) : ∃ b, c = .chart zs ws b ∧ Steps a b := by
  induction h with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ k ih =>
    obtain ⟨b,rfl,g⟩ := ih
    cases k with
    | tick j => exact ⟨_,rfl,.tail g j⟩

lemma from_copies {b : Batch} {r : Finset b.L.Hit} {c : Box}
    (h : ReflTransGen Inside (.copies b r) c) : ∃ u, c = .copies b u := by
  induction h with
  | refl => exact ⟨_,rfl⟩
  | tail _ k ih =>
    obtain ⟨_,rfl⟩ := ih
    cases k
    exact ⟨_,rfl⟩

/-- The graphs which one opened box can be read out to. -/
def Raw (i j : Addr) (A : Formula) (l r : Node) (Ω : ASeq) (U : Annals Ω) : Prop :=
  ∃ b c, Open i j A l r Ω b ∧ ReflTransGen Inside b c ∧ Readout c U

/-- The whole of a phase, for either calculus. -/
def Local (w : Bool) (i j : Addr) (A : Formula) (l r : Node) (Ω : ASeq) (Z : Annals Ω) : Prop :=
  ∃ U, Raw i j A l r Ω U ∧ Settle w U Z

lemma large_raw (n : Nonliteral A) (f : Frame l.Γ r.Γ Ω i j A)
    (g : Large graphs i j l.X r.X U) : Raw i j A l r Ω U := by
  obtain ⟨zs,ws,x,p,y,q,a,d,u,v,h,w,k,m,t,z⟩ := g
  exact ⟨_,_,.compound n f u v h (indexed_of_sound w) k (indexed_of_sound m),
    chart_steps t,.compound z⟩

lemma literal_raw {a : ℕ} {s : Bool} (f : Frame l.Γ r.Γ Ω i j (lit a s))
    (g : G8a (f.atom l.X r.X) U) : Raw i j (lit a s) l r Ω U := by
  rcases g with ⟨ok,k⟩|⟨ok,k⟩
  · let b : Batch := ⟨_,_,_,f.atom l.X r.X,ok⟩
    have p : PortsAt i j (lit a s) l r Ω b := .left f (.self l) (.self r) ok
    exact ⟨_,_,.literal p,b.fill _,.literal k⟩
  · let b : Batch := ⟨_,_,_,(f.atom l.X r.X).swap,ok⟩
    have p : PortsAt i j (lit a s) l r Ω b := .right f (.self l) (.self r) ok
    exact ⟨_,_,.literal p,b.fill _,.literal k⟩

lemma Represents.reduce {X : Annals Γ} {Y : Annals Δ} (f : Frame Γ Δ Ω i j A)
    (a : Represents l X) (b : Represents r Y) (g : Reduce f X Y U) :
    ∃ f : Frame l.Γ r.Γ Ω i j A, Reduce f l.X r.X U := by
  obtain ⟨_,⟨_,_,rfl⟩,e⟩ := a
  obtain ⟨_,⟨_,_,rfl⟩,k⟩ := b
  exact ⟨f,g.map e k (iso_refl _)⟩

lemma ports_back {b : Batch} (p : PortsAt i j A l r Ω b) {U : Annals Ω} {u : Finset b.L.Hit}
    (q : Readout (.copies b u) U) : ∃ f : Frame l.Γ r.Γ Ω i j A, Reduce f l.X r.X U := by
  cases p with
  | left f a b ok =>
    cases q with
    | literal g => exact a.reduce f b (.inl ⟨ok,g⟩)
  | right f a b ok =>
    cases q with
    | literal g => exact a.reduce f b (.inr ⟨ok,g⟩)

/-- The raw outcomes are those of the single cut, for every formula and
all multiplicities. A constant is opened as a chart, where only the two
erasures return. -/
theorem raw_iff (f : Frame l.Γ r.Γ Ω i j A) : Raw i j A l r Ω U ↔ Reduce f l.X r.X U := by
  constructor
  · rintro ⟨_,_,p,h,q⟩
    cases p with
    | literal k =>
      obtain ⟨_,rfl⟩ := from_copies h
      obtain ⟨_,g⟩ := ports_back k q
      exact g
    | compound n _ u v a b c d =>
      obtain ⟨_,rfl,t⟩ := from_chart h
      cases q with
      | compound z =>
        have g : Large graphs i j l.X r.X U :=
          ⟨_,_,_,_,_,_,_,_,u,v,a,b.sound u.1 a,c,d.sound v.1 c,steps_iff.mp t,z⟩
        cases A with
        | lit => exact (n _ _ rfl).elim
        | disj | conj => exact g
        | top => exact (constant_calculation f (.inl rfl) l.target r.target l.ok r.ok).mp g
        | bot => exact (constant_calculation f (.inr rfl) l.target r.target l.ok r.ok).mp g
  · intro g
    cases A with
    | lit => exact literal_raw f g
    | conj | disj => exact large_raw (by intro a b k; cases k) f g
    | top =>
      exact large_raw (by intro a b k; cases k) f
        ((constant_calculation f (.inl rfl) l.target r.target l.ok r.ok).mpr g)
    | bot =>
      exact large_raw (by intro a b k; cases k) f
        ((constant_calculation f (.inr rfl) l.target r.target l.ok r.ok).mpr g)

theorem local_iff (f : Frame l.Γ r.Γ Ω i j A) : Local w i j A l r Ω Z ↔ rule w f l.X r.X Z :=
  (exists_congr fun _ => and_congr_left fun _ => raw_iff f).trans (rule_iff f).symm

end PWS.LKStar.Units.Structural.Elementary
