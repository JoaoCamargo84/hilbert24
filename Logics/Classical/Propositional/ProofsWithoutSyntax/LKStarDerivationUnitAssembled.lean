import ProofsWithoutSyntax.LKStarDerivationUnitContext
import ProofsWithoutSyntax.LKStarUnitEGentzenReplay

/-! # Assembled trees of cuts as derivations, with units

G7e assembles cut-free proofs by addressed cuts, one for each edge of a
diagram. Such a term is a derivation in list syntax: at every cut the two
premises list their cut formula first, and one exchange puts the
conclusion in the wanted order. The phases of the term and the phases of
the derivation correspond one to one. The order of the edges becomes the
schedule of the cut occurrences.
 -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (pending Supply Assembled Placed)
open PWS.LKStar.Units.Structural.Elementary (rule_lawful)

variable {E : Type} {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {x y : Term E Γ} {e d : E}
  {zs xs ys : List Addr} {L M : Seq} {p q r a b : Code} {π ρ : Place} {σ : List Place}
  {es fs : List E} {w : Bool}

lemma boundary_out (f : Frame Γ Δ Ω i j A) (o : Perm.Incomp Ω)
    (u : Boundary Γ (i::xs) (A::L)) (v : Boundary Δ (j::ys) (A.dual::M)) :
    Boundary Ω (xs ++ ys) (L ++ M) := by
  have e := f.enumerates u.enum v.enum
  have l : xs.map Ω = xs.map Γ := List.map_congr_left fun z m => by
    refine f.left ?_ ((u.enum.2 z).mp (List.mem_cons_of_mem _ m))
    rintro rfl
    exact (List.nodup_cons.mp u.enum.1).1 m
  have r : ys.map Ω = ys.map Δ := List.map_congr_left fun z m => by
    refine f.right ?_ ((v.enum.2 z).mp (List.mem_cons_of_mem _ m))
    rintro rfl
    exact (List.nodup_cons.mp v.enum.1).1 m
  have w : (xs ++ ys).map Ω = (L ++ M).map some := by
    rw [List.map_append,List.map_append,l,r,(List.cons.inj u.map).2,(List.cons.inj v.map).2]
  have n := congrArg List.length w
  rw [List.length_map,List.length_map] at n
  exact ⟨enum_nice o e,n,table_eq e w⟩

/-! ## The list form of a term -/

/-- The derivation lists the term. The addresses of the conclusion are
taken in the given order. A leaf may be any code of its proof. -/
inductive Listed {E : Type} : {Γ : ASeq} → Term E Γ → List Addr → Seq → Code → Prop
  | leaf {Γ : ASeq} {p : Paper Γ} {zs : List Addr} {L : Seq} {a : Code}
      (u : Boundary Γ zs L) (h : Free a L) : Related p (u.print h) → Listed (.leaf p) zs L a
  | cut {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {e : E} {f : Frame Γ Δ Ω i j A}
      {o : Perm.Incomp Ω} {x : Term E Γ} {y : Term E Δ} {xs ys : List Addr} {L M : Seq}
      {a b : Code} (s : Shuffle) : Listed x (i::xs) (A::L) a → Listed y (j::ys) (A.dual::M) b →
      Listed (.cut e f o x y) (s.act (xs ++ ys)) (s.act (L ++ M)) (.ex s (.cut A a b))

lemma Listed.facts (h : Listed x zs L a) : Boundary Γ zs L ∧ LK a L := by
  induction h with
  | leaf u h => exact ⟨u,h.admitCuts⟩
  | @cut _ _ _ _ _ _ _ f o _ _ _ _ _ _ _ _ s _ _ i j =>
    exact ⟨boundary_act (boundary_out f o i.1 j.1) s,.ex s (.cut _ trivial i.2 j.2)⟩

lemma Listed.boundary (h : Listed x zs L a) : Boundary Γ zs L := h.facts.1
lemma Listed.typed (h : Listed x zs L a) : LK a L := h.facts.2

/-- Only cuts and cut-free leaves. -/
def Bare {E : Type} : {Γ : ASeq} → Term E Γ → Prop
  | _,.leaf _ => True
  | _,.body .. => False
  | _,.cut _ _ _ x y => Bare x ∧ Bare y

/-- Every term of this kind has a list form at every boundary. -/
theorem listed_total (h : Bare x) (u : Boundary Γ zs L) : ∃ a, Listed x zs L a := by
  induction x generalizing zs L with
  | leaf p =>
    obtain ⟨a,c,r⟩ := display p u
    exact ⟨a,.leaf u c.free r⟩
  | body => cases h
  | @cut Γ Δ Ω i j A e f o x y ih jh =>
    have fin := finite_of_enum u.enum
    have tx : Target Γ := ⟨x.boundary,(fin.insert i).subset fun z m => by
      by_cases c : z = i
      · exact .inl c
      · exact .inr (show Ω z ≠ none by rw [f.left c m]; exact m)⟩
    have ty : Target Δ := ⟨y.boundary,(fin.insert j).subset fun z m => by
      by_cases c : z = j
      · exact .inl c
      · exact .inr (show Ω z ≠ none by rw [f.right c m]; exact m)⟩
    obtain ⟨xs,ex⟩ := enumerate_first tx f.first
    obtain ⟨ys,ey⟩ := enumerate_first ty f.second
    obtain ⟨_,v⟩ := boundary_of tx.inc ex
    obtain ⟨K,rfl⟩ := boundary_head v f.first
    obtain ⟨_,w⟩ := boundary_of ty.inc ey
    obtain ⟨N,rfl⟩ := boundary_head w f.second
    have t := boundary_out f o v w
    obtain ⟨a,ha⟩ := ih h.1 v
    obtain ⟨b,hb⟩ := jh h.2 w
    obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm ((List.perm_ext_iff_of_nodup t.enum.1 u.enum.1).mpr
      fun z => (t.enum.2 z).trans (u.enum.2 z).symm)
    obtain rfl := (boundary_act t s).unique u
    exact ⟨_,.cut s ha hb⟩

/-! ## Names of cut occurrences -/

/-- The place of every cut in the derivation, with the edge of this cut. -/
def names {E : Type} : {Γ : ASeq} → Term E Γ → List (Place × E)
  | _,.leaf _ => []
  | _,.body .. => []
  | _,.cut e _ _ x y => ([],e) :: ((names x).map (Prod.map (List.cons false) id) ++
      (names y).map (Prod.map (List.cons true) id))

lemma names_edges (x : Term E Γ) : (names x).map Prod.snd = pending x := by
  induction x with
  | leaf => rfl
  | body => rfl
  | cut e f o x y i j =>
    simp only [names,pending,List.map_cons,List.map_append,List.map_map]
    rw [← i,← j]
    rfl

lemma Listed.places (h : Listed x zs L a) : places a = (names x).map Prod.fst := by
  induction h with
  | leaf _ h => exact Judges.places h
  | cut s _ _ i j =>
    simp only [names,places_ex,places_cut,i,j,List.map_cons,List.map_append,List.map_map]
    rfl

lemma names_nodup (x : Term E Γ) : ((names x).map Prod.fst).Nodup := by
  have key (b : Bool) (l : List (Place × E)) (h : (l.map Prod.fst).Nodup) :
      ((l.map (Prod.map (List.cons b) id)).map Prod.fst).Nodup := by
    rw [List.map_map,show Prod.fst ∘ Prod.map (List.cons b) (id : E → E) =
      List.cons b ∘ Prod.fst from rfl,← List.map_map]
    exact h.map fun _ _ e => (List.cons.inj e).2
  induction x with
  | leaf => exact .nil
  | body => exact .nil
  | cut e f o x y i j =>
    rw [names,List.map_cons,List.map_append]
    refine List.nodup_cons.mpr ⟨by simp,List.nodup_append.mpr ⟨key _ _ i,key _ _ j,?_⟩⟩
    intro π m ρ n e
    simp only [List.mem_map] at m n
    obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := m
    obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := n
    cases (List.cons.inj e).1

lemma name_unique (h : (π,e) ∈ names x) (g : (π,d) ∈ names x) : e = d :=
  (Prod.mk.inj (List.inj_on_of_nodup_map (names_nodup x) h g rfl)).2

lemma place_unique (n : (pending x).Nodup) (h : (π,e) ∈ names x) (g : (ρ,e) ∈ names x) :
    π = ρ := by
  rw [← names_edges] at n
  exact (Prod.mk.inj (List.inj_on_of_nodup_map n h g rfl)).1

/-- The schedule names the edges in this order. -/
def Matches (x : Term E Γ) (σ : List Place) (es : List E) : Prop :=
  List.Forall₂ (fun π e => (π,e) ∈ names x) σ es

lemma Matches.exists (h : ∀ e ∈ es, e ∈ pending x) : ∃ σ, Matches x σ es := by
  induction es with
  | nil => exact ⟨[],.nil⟩
  | cons e es i =>
    obtain ⟨σ,g⟩ := i fun d m => h d (List.mem_cons_of_mem _ m)
    have m := h e (List.mem_cons_self ..)
    rw [← names_edges] at m
    obtain ⟨⟨π,_⟩,k,rfl⟩ := List.mem_map.mp m
    exact ⟨π::σ,.cons k g⟩

/-! ## One phase -/

/-- The phases at a cut of two leaves are the phases of the derivation. -/
lemma outcome_listed {f : Frame Γ Δ Ω i j A} (o : Perm.Incomp Ω) {p : Paper Γ} {q : Paper Δ}
    {r : Paper Ω} (u : Boundary Γ (i::xs) (A::L)) (v : Boundary Δ (j::ys) (A.dual::M))
    (ha : Free a (A::L)) (hb : Free b (A.dual::M)) (h : Related p (u.print ha))
    (g : Related q (v.print hb)) :
    Outcome w f p q r ↔ (∃ (c : Code) (hc : Free c (L ++ M)), Cutoff w A L M a b c ∧
      Related r ((boundary_out f o u v).print hc)) ∧ (w = true → Strict r) := by
  rw [outcome_iff f]
  refine and_congr_left fun _ => ?_
  rw [(rule_lawful w).congr (related_iff.mp h) (related_iff.mp g) (iso_refl _),
    ← cutoff_reduce f u v (boundary_out f o u v) ha hb]
  constructor
  · rintro ⟨c,hc,k,e⟩; exact ⟨c,hc,k,related_iff.mpr (iso_symm e)⟩
  · rintro ⟨c,hc,k,e⟩; exact ⟨c,hc,k,iso_symm (related_iff.mp e)⟩

lemma print_act {r : Paper Γ} (u : Boundary Γ zs L) (h : Free a L)
    (s : Shuffle) (g : Related r (u.print h)) :
    Listed (E:=E) (.leaf r) (s.act zs) (s.act L) (.ex s a) := by
  refine .leaf (boundary_act u s) (.ex s h) (g.trans (Related.of_iso ?_))
  change Weak.Full.Iso (a.write zs) (a.write (s.rev.act (s.act zs)))
  rw [Shuffle.rev_act]
  exact .refl _

theorem Listed.project (h : Listed x zs L a) (k : Schedule.Act w e x y) :
    ∃ π b, (π,e) ∈ names x ∧ Act w π a b ∧ Listed y zs L b := by
  induction k generalizing zs L a with
  | here t =>
    cases h with
    | @cut _ _ _ _ _ _ _ f o _ _ _ _ _ _ _ _ s h g =>
      cases h with
      | leaf u ha h =>
        cases g with
        | leaf v hb g =>
          obtain ⟨⟨c,hc,k,w⟩,_⟩ := (outcome_listed o u v ha hb h g).mp t
          exact ⟨[],_,List.mem_cons_self ..,.ex s (.here k),print_act _ hc s w⟩
  | left _ i =>
    cases h with
    | cut s h g =>
      obtain ⟨π,b,m,k,w⟩ := i h
      exact ⟨false::π,_,List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem (f:=Prod.map (List.cons false) id) m)),.ex s (.cutL k),.cut s w g⟩
  | right _ i =>
    cases h with
    | cut s h g =>
      obtain ⟨π,b,m,k,w⟩ := i g
      exact ⟨true::π,_,List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map_of_mem (f:=Prod.map (List.cons true) id) m)),.ex s (.cutR k),.cut s h w⟩

lemma Listed.finished (h : Listed x zs L a) (t : Free a L) :
    ∃ (r : Paper Γ) (u : Boundary Γ zs L), x = .leaf r ∧ Related r (u.print t) := by
  cases h with
  | leaf u h g => exact ⟨_,u,rfl,g⟩
  | cut => exact absurd t.zero (by simp [Code.cuts])

theorem Listed.lift (h : Listed x zs L a) (k : Act w π a b) :
    ∃ e y, (π,e) ∈ names x ∧ Schedule.Act w e x y ∧ Listed y zs L b := by
  induction h generalizing π b with
  | leaf _ h => exact (Half.quiet h k).elim
  | @cut _ _ _ _ _ _ e f o x y _ _ _ _ _ _ s h g i j =>
    cases k with | ex _ k =>
    cases k with
    | here k =>
      obtain ⟨-,l⟩ := List.cons.inj (typed_unique k.left h.typed)
      obtain ⟨-,l'⟩ := List.cons.inj (typed_unique k.right g.typed)
      subst l; subst l'
      obtain ⟨p,u,rfl,h'⟩ := h.finished k.left
      obtain ⟨q,v,rfl,g'⟩ := g.finished k.right
      let z := boundary_out f o u v
      have t := (outcome_listed (f:=f) (r:=z.print k.free) o u v k.left k.right h' g').mpr
        ⟨⟨_,k.free,k,.refl _⟩,fun e => by subst e; exact (strict_iff z k.free).mpr k.slim⟩
      exact ⟨e,_,List.mem_cons_self ..,.here t,print_act z k.free s (.refl _)⟩
    | cutL k =>
      obtain ⟨d,z,m,k,w⟩ := i k
      exact ⟨d,_,List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem (f:=Prod.map (List.cons false) id) m)),.left k,.cut s w g⟩
    | cutR k =>
      obtain ⟨d,z,m,k,w⟩ := j k
      exact ⟨d,_,List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map_of_mem (f:=Prod.map (List.cons true) id) m)),.right k,.cut s h w⟩

/-! ## Whole runs -/

/-- The remaining cuts keep their edges. Places are counted from the
root, so a phase does not change them. -/
lemma names_act (k : Schedule.Act w e x y) (m : (ρ,d) ∈ names y) : (ρ,d) ∈ names x := by
  induction k generalizing ρ with
  | here => cases m
  | left _ i =>
    rcases List.mem_cons.mp m with m|m
    · exact m ▸ List.mem_cons_self ..
    rcases List.mem_append.mp m with m|m
    · obtain ⟨⟨π,c⟩,m',w⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem (f:=Prod.map (List.cons false) id) (i m')))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
  | right _ i =>
    rcases List.mem_cons.mp m with m|m
    · exact m ▸ List.mem_cons_self ..
    rcases List.mem_append.mp m with m|m
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
    · obtain ⟨⟨π,c⟩,m',w⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map_of_mem (f:=Prod.map (List.cons true) id) (i m')))

theorem Listed.project_run (h : Listed x zs L a) (n : (pending x).Nodup)
    (k : Schedule.Program w x es y) :
    ∃ σ b, Matches x σ es ∧ Program w a σ b ∧ Listed y zs L b := by
  induction k generalizing a with
  | nil => exact ⟨[],a,.nil,.nil,h⟩
  | cons k _ i =>
    obtain ⟨π,b,m,l,g⟩ := h.project k
    have n' := (List.nodup_cons.mp (k.pending_perm.nodup_iff.mp n)).2
    obtain ⟨σ,c,o,r,w⟩ := i g n'
    exact ⟨π::σ,c,.cons m (o.imp fun _ _ m => names_act k m),.cons l r,w⟩

theorem Listed.lift_run (h : Listed x zs L a) (n : (pending x).Nodup) (k : Program w a σ b) :
    ∃ es y, Matches x σ es ∧ Schedule.Program w x es y ∧ Listed y zs L b := by
  induction k generalizing x with
  | nil => exact ⟨[],x,.nil,.nil,h⟩
  | cons k _ i =>
    obtain ⟨e,y,m,l,g⟩ := h.lift k
    have n' := (List.nodup_cons.mp (l.pending_perm.nodup_iff.mp n)).2
    obtain ⟨es,z,o,r,w⟩ := i g n'
    exact ⟨e::es,z,.cons m (o.imp fun _ _ m => names_act l m),.cons l r,w⟩

lemma Matches.left (h : Matches x σ es) (g : Matches x σ fs) : es = fs := by
  induction h generalizing fs with
  | nil => cases g; rfl
  | cons m _ i => cases g with | cons n g => rw [name_unique m n,i g]

lemma Matches.right {τ : List Place} (n : (pending x).Nodup) (h : Matches x σ es)
    (g : Matches x τ es) : σ = τ := by
  induction h generalizing τ with
  | nil => cases g; rfl
  | cons m _ i => cases g with | cons k g => rw [place_unique n m k,i g]

/-- **Complete runs of an assembly are complete runs of its derivation.**
The order of the edges and the schedule determine each other. -/
theorem listed_runs (h : Listed x zs L a) (n : (pending x).Nodup) (m : Matches x σ es)
    (r : Paper Γ) : (∃ r', Schedule.Program w x es (.leaf r') ∧ Related r' r) ↔
      ∃ (b : Code) (t : Free b L), Program w a σ b ∧ Related r (h.boundary.print t) := by
  constructor
  · rintro ⟨r',k,e⟩
    obtain ⟨τ,b,m',k,g⟩ := h.project_run n k
    obtain rfl := m.right n m'
    cases g with
    | leaf u t g => exact ⟨b,t,k,e.symm.trans g⟩
  · rintro ⟨b,t,k,g⟩
    obtain ⟨fs,y,m',l,w⟩ := h.lift_run n k
    obtain rfl := m.left m'
    obtain ⟨r',u,rfl,g'⟩ := w.finished t
    exact ⟨r',l,g'.trans g.symm⟩

end PWS.LKStar.Units.Structural.Derivation
