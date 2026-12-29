import ProofsWithoutSyntax.LKStarG12Divide

/-!
# a8 · Closed sets that are reached from their roots

`Rules X G I C E`: E contains I and is closed in G under the rules of Definition 43. The entering paths may
start in I or C. `hits`: if every node of G is reached from I ∪ C and some node of C is reached
from I, then E contains a node of C. `fills`: if every node is reached from I, then E contains G.
Both go by induction on G. A root that is no tensor is removed, a tensor root
that separates its arms divides G.
-/

namespace PWS.LKStar.McKinley.Shape

open Relation

variable {V T : Type} {X : Shape V T} {G G' G₁ G₂ I I' C C' E s t : Set V} {a b c c₁ c₂ r v x : V}
  {k k' : Bool}

/-- A run inside G. -/
def Reach (X : Shape V T) (G : Set V) (a b : V) : Prop := ∃ s k, Run X a b s k ∧ s ⊆ G

lemma Reach.mono (h : X.Reach G a b) (i : G ⊆ G') : X.Reach G' a b := by
  obtain ⟨s,k,r,o⟩ := h; exact ⟨s,k,r,o.trans i⟩

lemma Reach.symm (h : X.Reach G a b) : X.Reach G b a := by
  obtain ⟨s,k,r,o⟩ := h
  obtain ⟨k',r⟩ := r.reverse
  exact ⟨s,k',r,o⟩

lemma Reach.left (h : X.Reach G a b) : a ∈ G := by
  obtain ⟨s,k,r,o⟩ := h; exact o r.mem_start

lemma Reach.right (h : X.Reach G a b) : b ∈ G := by
  obtain ⟨s,k,r,o⟩ := h; exact o r.mem_end

lemma Reach.self (h : a ∈ G) : X.Reach G a a := ⟨_,_,.start,by simpa⟩

structure Rules (X : Shape V T) (G I C E : Set V) : Prop where
  src : I ⊆ E
  down : ∀ {a b}, a ∈ G → a ∈ E → X.arc a b → b ∈ E
  wire : ∀ {u}, X.leaf u ∈ G → X.leaf u ∈ E → X.leaf (X.w u) ∈ E
  tensor : ∀ {n y}, n ∈ G → X.tens n → X.arc n y → y ∈ E → n ∈ E
  all : ∀ {n y}, n ∈ G → X.arc n y → (∀ z, X.arc n z → z ∈ E) → n ∈ E
  enter : ∀ {n y a s k}, n ∈ G → ¬ X.tens n → X.arc n y → y ∈ E → a ∈ I ∪ C → Run X a n s k → s ⊆ G →
    (∀ z, X.arc n z → z ∉ s) → n ∈ E

/-- Every node is reached from I ∪ C, and these are roots. -/
structure Setup (X : Shape V T) (G I C : Set V) : Prop where
  fin : G.Finite
  part : X.Part G
  roots : ∀ a ∈ I ∪ C, X.Root G a
  reach : ∀ v ∈ G, ∃ a ∈ I ∪ C, X.Reach G a v

lemma Rules.sub (R : X.Rules G I C E) (i : G' ⊆ G) (P : X.Part G') (hI : I' ⊆ E)
    (h : ∀ a ∈ I' ∪ C', X.Root G' a ∧ (a ∈ I ∪ C ∨ ∃ b ∈ I ∪ C, ∃ t, Run X b a t false ∧ t ⊆ G ∧
      ∀ z ∈ t, z ∈ G' → z = a)) : X.Rules G' I' C' E where
  src := hI
  down m := R.down (i m)
  wire m := R.wire (i m)
  tensor m := R.tensor (i m)
  all m := R.all (i m)
  enter := by
    intro n y a s k hn w e hy ha r hs o
    obtain ⟨ra,q|⟨b,hb,t,r',ht,d⟩⟩ := h a ha
    · exact R.enter (i hn) w e hy q r (hs.trans i) o
    · refine R.enter (i hn) w e hy hb (r'.join r fun z m m' => d z m' (hs m))
        (Set.union_subset ht (hs.trans i)) ?_
      rintro z e (m|m)
      · obtain rfl := d z m (P.down e hn)
        exact ra.2 n e hn
      · exact o z e m

/-! ## Runs at a root -/

lemma Root.not_leaf {u : T} (e : X.arc r b) : r ≠ X.leaf u := by
  rintro rfl; exact X.stop e

/-- A run that starts at a root goes on through a successor. -/
lemma from_root (h : X.Root G r) (e : X.arc r c) (q : X.Reach G r b) (n : b ≠ r) :
    ∃ d, X.arc r d ∧ X.Reach (G \ {r}) d b := by
  obtain ⟨s,k,q,o⟩ := q
  obtain ⟨d,s',k₁,k',g,i,m,q,-⟩ := q.head n.symm
  have hd : d ∈ G := o (i q.mem_start)
  refine ⟨d,?_,s',k',q,fun z hz => ⟨o (i hz),fun f => m (f ▸ hz)⟩⟩
  cases g with
  | down e => exact e
  | up e => exact (h.2 d e hd).elim
  | link u f => exact (Root.not_leaf e f).elim

lemma to_root (h : X.Root G r) (e : X.arc r c) (q : X.Reach G a r) (n : a ≠ r) :
    ∃ d, X.arc r d ∧ X.Reach (G \ {r}) a d := by
  obtain ⟨d,k,q⟩ := from_root h e q.symm n
  exact ⟨d,k,q.symm⟩

/-- A root that is no tensor is on no run between other nodes. -/
lemma avoid (h : X.Root G r) (e : X.arc r c) (w : ¬ X.tens r) (q : X.Reach G a b) (na : a ≠ r)
    (nb : b ≠ r) : X.Reach (G \ {r}) a b := by
  obtain ⟨s,k,q,o⟩ := q
  refine ⟨s,k,q,fun z hz => ⟨o hz,?_⟩⟩
  rintro rfl
  have : z ∈ s → s ⊆ G → b = z ∧ k = true := by
    clear nb hz o
    induction q with
    | start => intro m; exact (na m.symm).elim
    | @step b d s k k' q g f ih =>
      intro m o
      have hb : b ∈ G := o (.inr q.mem_end)
      rcases m with m|m
      · subst m
        cases g with
        | down e => exact (h.2 b e hb).elim
        | up e => exact ⟨rfl,rfl⟩
        | link u _ f => exact (Root.not_leaf e f).elim
      · obtain ⟨rfl,rfl⟩ := ih m fun y hy => o (.inr hy)
        cases g with
        | down _ o => simp [w] at o
        | up e => exact (h.2 d e (o (.inl rfl))).elim
        | link u f => exact (Root.not_leaf e f).elim
  exact nb (this hz o).1

lemma part_remove (P : X.Part G) (h : X.Root G r) (e : X.arc r c) : X.Part (G \ {r}) :=
  ⟨fun k m => ⟨P.down k m.1,fun f => h.2 _ (f ▸ k) m.1⟩,
    fun m => ⟨P.wire m.1,fun f => Root.not_leaf e f.symm⟩⟩

lemma run_down (e : X.arc r c) : Run X r c {c,r} false :=
  .step .start (.down e (.inr rfl)) fun f => by
    have : c = r := f
    exact (X.deep (this ▸ e)).false

/-- The successors of a removed root. -/
def kids (X : Shape V T) (r : V) : Set V := {c | X.arc r c}

/-- Removal of a root that is no tensor. If it is a source then its successors are sources. -/
lemma remove (S : X.Setup G I C) (R : X.Rules G I C E) (h : X.Root G r) (e : X.arc r c)
    (w : ¬ X.tens r) (hI : ∀ a ∈ G, a ≠ r → (a ∈ I ∪ C → a ∈ I' ∪ C'))
    (hK : r ∈ I ∪ C → X.kids r ⊆ I' ∪ C')
    (hs : ∀ a ∈ I' ∪ C', a ≠ r ∧ a ∈ I ∪ C ∨ X.arc r a ∧ r ∈ I ∪ C) (hE : I' ⊆ E) :
    X.Setup (G \ {r}) I' C' ∧ X.Rules (G \ {r}) I' C' E := by
  have P := part_remove S.part h e
  have root : ∀ a ∈ I' ∪ C', X.Root (G \ {r}) a := by
    intro a ha
    rcases hs a ha with ⟨n,q⟩|⟨k,q⟩
    · have := S.roots a q
      exact ⟨⟨this.1,n⟩,fun m e i => this.2 m e i.1⟩
    · refine ⟨⟨S.part.down k h.1,fun f => ?_⟩,fun m e' i => i.2 (X.one e' k)⟩
      have : a = r := f
      exact (X.deep (this ▸ k)).false
  refine ⟨⟨S.fin.subset Set.sdiff_subset,P,root,?_⟩,R.sub Set.sdiff_subset P hE fun a ha =>
    ⟨root a ha,?_⟩⟩
  · rintro v ⟨hv,nv⟩
    obtain ⟨a,ha,q⟩ := S.reach v hv
    by_cases f : a = r
    · subst f
      obtain ⟨d,k,q⟩ := from_root h e q nv
      exact ⟨d,hK ha k,q⟩
    · exact ⟨a,hI a q.left f ha,avoid h e w q f nv⟩
  · rcases hs a ha with ⟨n,q⟩|⟨k,q⟩
    · exact .inl q
    · refine .inr ⟨r,q,_,run_down k,?_,?_⟩
      · rintro z (rfl|rfl)
        · exact S.part.down k h.1
        · exact h.1
      · rintro z (rfl|rfl) i
        · rfl
        · exact (i.2 rfl).elim

/-! ## Runs at a dividing tensor -/

namespace Cut

variable (D : X.Cut G r G₁ G₂ c₁ c₂)
include D

lemma kid (e : X.arc r c) : c = c₁ ∨ c = c₂ := by
  have n : c₁ ≠ c₂ := by rintro rfl; exact D.disj _ D.mem₁ D.mem₂
  rcases X.two D.tens D.arc₁ D.arc₂ e with q|q|q
  · exact (n q).elim
  · exact .inl q.symm
  · exact .inr q.symm

lemma sub₁ : G₁ ⊆ G := fun z h => (D.all z).mpr (.inr (.inl h))

lemma side (h : a ∈ G₁) (g : Go X a k b k') (hb : b ∈ G) (n : b ≠ r) : b ∈ G₁ := by
  cases g with
  | down e => exact D.part₁.down e h
  | up e =>
    rcases (D.all b).mp hb with q|q|q
    · exact (n q).elim
    · exact q
    · exact (D.disj a h (D.part₂.down e q)).elim
  | link u e f => subst e f; exact D.part₁.wire h

lemma stay (h : a ∈ G₁) (q : Run X a b s k) (o : s ⊆ G \ {r}) : s ⊆ G₁ := by
  induction q with
  | start => rintro z rfl; exact h
  | @step b c s k k' q g f ih =>
    have i := ih fun z m => o (.inr m)
    have := o (.inl rfl)
    rintro z (rfl|m)
    · exact D.side (i q.mem_end) g this.1 this.2
    · exact i m

lemma stay' (h : a ∈ G₁) (q : X.Reach (G \ {r}) a b) : X.Reach G₁ a b := by
  obtain ⟨s,k,q,o⟩ := q
  exact ⟨s,k,q,D.stay h q o⟩

/-- From the first side to r. -/
lemma arrive (h : a ∈ G₁) (q : X.Reach G a r) : X.Reach G₁ a c₁ := by
  obtain ⟨d,e,q⟩ := to_root D.root D.arc₁ q fun f => D.out₁ (f ▸ h)
  have q := D.stay' h q
  rcases D.kid e with rfl|rfl
  · exact q
  · exact (D.disj _ q.right D.mem₂).elim

/-- A run from the first side through r goes on in the second side. -/
lemma through (h : a ∈ G₁) (q : Run X a b s k) (o : s ⊆ G) (m : r ∈ s) : c₁ ∈ s ∧
    (b = r ∨ ∃ s' k', s' ⊆ s ∧ s' ⊆ G₂ ∧ Run X c₂ b s' k' ∧ (k = false → k' = false)) := by
  induction q with
  | start => obtain rfl := m; exact (D.out₁ h).elim
  | @step b c s k k' q g f ih =>
    have o' : s ⊆ G := fun z m => o (.inr m)
    have hc : c ∈ G := o (.inl rfl)
    rcases m with rfl|m
    · refine ⟨.inr ?_,.inl rfl⟩
      have := D.stay h q fun z m => ⟨o' m,fun e => f (e ▸ m)⟩
      have hb := this q.mem_end
      cases g with
      | down e => exact (D.root.2 b e (o' q.mem_end)).elim
      | up e =>
        rcases D.kid e with rfl|rfl
        · exact q.mem_end
        · exact (D.disj _ hb D.mem₂).elim
      | link u _ e => exact (Root.not_leaf D.arc₁ e).elim
    · have nc : c ≠ r := by rintro rfl; exact f m
      obtain ⟨m₁,rfl|⟨s',k₂,i,j,q',l⟩⟩ := ih o' m
      · refine ⟨.inr m₁,.inr ?_⟩
        cases g with
        | down e =>
          rcases D.kid e with rfl|rfl
          · exact (f m₁).elim
          · exact ⟨_,_,by simp,by simpa using D.mem₂,.start,fun _ => rfl⟩
        | up e => exact (D.root.2 c e hc).elim
        | link u e => exact (Root.not_leaf D.arc₁ e).elim
      · refine ⟨.inr m₁,.inr ⟨_,k',Set.insert_subset_insert i,?_,.step q' (g.mono l) fun z => f (i z),
          id⟩⟩
        exact Set.insert_subset (D.symm.side (j q'.mem_end) g hc nc) j

lemma cross (h : a ∈ G₁) (q : X.Reach G a b) (n : b ≠ r) :
    X.Reach G₁ a b ∨ X.Reach G₁ a c₁ ∧ X.Reach G₂ c₂ b := by
  obtain ⟨s,k,q,o⟩ := q
  by_cases m : r ∈ s
  · obtain ⟨s',k',i,q'⟩ := q.upto m
    obtain ⟨s₂,k₂,-,j,q₂,-⟩ := (D.through h q o m).2.resolve_left n
    exact .inr ⟨D.arrive h ⟨s',k',q',i.trans o⟩,s₂,k₂,q₂,j⟩
  · exact .inl (D.stay' h ⟨s,k,q,fun z hz => ⟨o hz,fun f => m (f ▸ hz)⟩⟩)

/-- Where a run to the first side comes from. -/
lemma origin (h : b ∈ G₁) (q : X.Reach G a b) : a ∈ G₁ ∧ X.Reach G₁ a b ∨
    X.Reach G₁ c₁ b ∧ (a = r ∨ a ∈ G₂ ∧ X.Reach G₂ a c₂) := by
  have n : b ≠ r := by rintro rfl; exact D.out₁ h
  rcases (D.all a).mp q.left with rfl|m|m
  · obtain ⟨d,e,q⟩ := from_root D.root D.arc₁ q n
    refine .inr ⟨?_,.inl rfl⟩
    rcases D.kid e with rfl|rfl
    · exact D.stay' D.mem₁ q
    · exact (D.disj _ h (D.symm.stay' D.mem₂ q).right).elim
  · rcases D.cross m q n with q|⟨_,q⟩
    · exact .inl ⟨m,q⟩
    · exact (D.disj _ h q.right).elim
  · rcases D.symm.cross m q n with q|⟨q,q'⟩
    · exact (D.disj _ h q.right).elim
    · exact .inr ⟨q',.inr ⟨m,q⟩⟩

/-- The first arm can be entered from r. -/
def Open (_ : X.Cut G r G₁ G₂ c₁ c₂) (J : Set V) : Prop := r ∈ J ∨ ∃ a ∈ J, a ∈ G₂ ∧ X.Reach G₂ a c₂

lemma opened {J : Set V} (h : D.Open J) :
    ∃ b ∈ J, ∃ t, Run X b c₁ t false ∧ t ⊆ G ∧ ∀ z ∈ t, z ∈ G₁ → z = c₁ := by
  rcases h with h|⟨a,h,m,s,k,q,o⟩
  · refine ⟨r,h,_,run_down D.arc₁,?_,?_⟩
    · rintro z (rfl|rfl)
      · exact D.sub₁ D.mem₁
      · exact D.root.1
    · rintro z (rfl|rfl) i
      · rfl
      · exact (D.out₁ i).elim
  · have f : r ∉ s := fun z => D.out₂ (o z)
    have g : c₁ ∉ insert r s := by
      rintro (z|z)
      · exact D.out₁ (z ▸ D.mem₁)
      · exact D.disj _ D.mem₁ (o z)
    refine ⟨a,h,_,.step (.step q (.up D.arc₂) f) (.down D.arc₁ (.inl D.tens)) g,?_,?_⟩
    · rintro z (rfl|rfl|z)
      · exact D.sub₁ D.mem₁
      · exact D.root.1
      · exact D.symm.sub₁ (o z)
    · rintro z (rfl|rfl|z) i
      · rfl
      · exact (D.out₁ i).elim
      · exact (D.disj _ i (o z)).elim

/-- The first side with its sources. -/
lemma child (S : X.Setup G I C) (R : X.Rules G I C E)
    (h₁ : ∀ a ∈ G₁, a ∈ I ∪ C → a ∈ I' ∪ C')
    (h₂ : ∀ a ∈ I' ∪ C', a ∈ G₁ ∧ a ∈ I ∪ C ∨ a = c₁ ∧ D.Open (I ∪ C))
    (h₃ : D.Open (I ∪ C) → c₁ ∈ I' ∪ C') (hE : I' ⊆ E) :
    X.Setup G₁ I' C' ∧ X.Rules G₁ I' C' E := by
  have root : ∀ a ∈ I' ∪ C', X.Root G₁ a := by
    intro a ha
    rcases h₂ a ha with ⟨m,q⟩|⟨rfl,_⟩
    · exact ⟨m,fun n e i => (S.roots a q).2 n e (D.sub₁ i)⟩
    · exact ⟨D.mem₁,fun n e i => D.out₁ (X.one e D.arc₁ ▸ i)⟩
  refine ⟨⟨S.fin.subset D.sub₁,D.part₁,root,fun v hv => ?_⟩,R.sub D.sub₁ D.part₁ hE fun a ha =>
    ⟨root a ha,?_⟩⟩
  · obtain ⟨a,ha,q⟩ := S.reach v (D.sub₁ hv)
    rcases D.origin hv q with ⟨m,q⟩|⟨q,o⟩
    · exact ⟨a,h₁ a m ha,q⟩
    · refine ⟨c₁,h₃ ?_,q⟩
      rcases o with rfl|⟨m,q⟩
      · exact .inl ha
      · exact .inr ⟨a,ha,m,q⟩
  · rcases h₂ a ha with ⟨-,q⟩|⟨rfl,q⟩
    · exact .inl q
    · exact .inr (D.opened q)

end Cut

/-! ## Without rules -/

/-- If no root has a successor then all nodes are leaves, and runs go along wires. -/
lemma flat (P : X.Part G) (R : X.Rules G I C E) (h : ∀ r c, X.Root G r → ¬ X.arc r c)
    (q : X.Reach G a b) (e : a ∈ E) : b ∈ E := by
  have no {m n} (hm : m ∈ G) (e : X.arc m n) : False := by
    obtain ⟨r,hr,b⟩ := exists_root X hm
    rcases b.cases_head with rfl|⟨c,k,_⟩
    · exact h _ _ hr e
    · exact h _ _ hr k
  obtain ⟨s,k,q,o⟩ := q
  induction q with
  | start => exact e
  | @step b c s k k' q g f ih =>
    have i := ih fun z m => o (.inr m)
    have hb := o (.inr q.mem_end)
    cases g with
    | down e => exact (no hb e).elim
    | up e => exact (no (o (.inl rfl)) e).elim
    | link u e f => subst e f; exact R.wire hb i

/-- A root with a successor that is no tensor, a dividing tensor root, or no rule at all. -/
lemma cases_root (ok : X.Correct) (full : X.Full) (P : X.Part G) :
    (∃ r c, X.Root G r ∧ X.arc r c ∧ ¬ X.tens r) ∨ (∃ r G₁ G₂ c₁ c₂, X.Cut G r G₁ G₂ c₁ c₂) ∨
      ∀ r c, X.Root G r → ¬ X.arc r c := by
  by_cases h : ∃ r c, X.Root G r ∧ X.arc r c ∧ ¬ X.tens r
  · exact .inl h
  by_cases k : ∃ r c, X.Root G r ∧ X.arc r c
  · obtain ⟨r,c,hr,e⟩ := k
    exact .inr (.inl (divide ok full P (fun r c hr e => by_contra fun w => h ⟨r,c,hr,e,w⟩) hr e))
  · exact .inr (.inr fun r c hr e => k ⟨r,c,hr,e⟩)

lemma smaller (S : X.Setup G I C) (i : G' ⊆ G) (h : r ∈ G) (n : r ∉ G') : G'.ncard < G.ncard :=
  Set.ncard_lt_ncard ⟨i,fun k => n (k h)⟩ S.fin

/-- If a source of the second kind is reached from I, then one of them belongs to E. -/
theorem hits (ok : X.Correct) (full : X.Full) (S : X.Setup G I C) (R : X.Rules G I C E)
    (hx : x ∈ I) (hc : c ∈ C) (q : X.Reach G x c) : ∃ d ∈ C, d ∈ E := by
  induction n : G.ncard using Nat.strong_induction_on generalizing G I C x c with
  | _ n ih =>
  subst n
  by_cases cI : c ∈ I
  · exact ⟨c,hc,R.src cI⟩
  rcases cases_root ok full S.part with ⟨r,c',hr,e,w⟩|⟨r,G₁,G₂,c₁,c₂,D⟩|h
  · -- a root that is no tensor
    have lt := smaller S (G':=G \ {r}) Set.sdiff_subset hr.1 fun h => h.2 rfl
    by_cases rI : r ∈ I
    · obtain ⟨S',R'⟩ := remove (I':=(I \ {r}) ∪ X.kids r) (C':=C \ {r}) S R hr e w
        (fun a _ na h => h.elim (fun h => .inl (.inl ⟨h,na⟩)) fun h => .inr ⟨h,na⟩)
        (fun _ _ h => .inl (.inr h))
        (by
          rintro a ((h|h)|h)
          · exact .inl ⟨h.2,.inl h.1⟩
          · exact .inr ⟨h,.inl rI⟩
          · exact .inl ⟨h.2,.inr h.1⟩)
        (Set.union_subset (Set.sdiff_subset.trans R.src) fun d k => R.down hr.1 (R.src rI) k)
      have nc : c ≠ r := fun f => cI (f ▸ rI)
      by_cases f : x = r
      · subst f
        obtain ⟨d,k,q⟩ := from_root hr e q nc
        obtain ⟨d,h,i⟩ := ih _ lt S' R' (.inr k) ⟨hc,nc⟩ q rfl
        exact ⟨d,h.1,i⟩
      · obtain ⟨d,h,i⟩ := ih _ lt S' R' (.inl ⟨hx,f⟩) ⟨hc,nc⟩ (avoid hr e w q f nc) rfl
        exact ⟨d,h.1,i⟩
    have nx : x ≠ r := fun f => rI (f ▸ hx)
    by_cases rC : r ∈ C
    · obtain ⟨S',R'⟩ := remove (I':=I) (C':=(C \ {r}) ∪ X.kids r) S R hr e w
        (fun a _ na h => h.imp_right fun h => .inl ⟨h,na⟩) (fun _ _ h => .inr (.inr h))
        (by
          rintro a (h|h|h)
          · exact .inl ⟨fun f => rI (f ▸ h),.inl h⟩
          · exact .inl ⟨h.2,.inr h.1⟩
          · exact .inr ⟨h,.inr rC⟩) R.src
      obtain ⟨d,h,i⟩ : ∃ d ∈ (C \ {r}) ∪ X.kids r, d ∈ E := by
        by_cases f : c = r
        · subst f
          obtain ⟨d,k,q⟩ := to_root hr e q nx
          exact ih _ lt S' R' hx (.inr k) q rfl
        · exact ih _ lt S' R' hx (.inl ⟨hc,f⟩) (avoid hr e w q nx f) rfl
      rcases h with h|h
      · exact ⟨d,h.1,i⟩
      · refine ⟨r,rC,R.enter hr.1 w h i (.inr rC) .start (by simpa using hr.1) ?_⟩
        rintro z k rfl
        exact (X.deep k).false
    · obtain ⟨S',R'⟩ := remove (I':=I) (C':=C) S R hr e w (fun a _ _ h => h)
        (fun h => (h.elim rI rC).elim)
        (fun a h => .inl ⟨fun f => h.elim (f ▸ rI) (f ▸ rC),h⟩) R.src
      exact ih _ lt S' R' hx hc (avoid hr e w q nx fun f => rC (f ▸ hc)) rfl
  · -- a dividing tensor
    have lt₁ := smaller S D.sub₁ D.root.1 D.out₁
    have lt₂ := smaller S D.symm.sub₁ D.root.1 D.out₂
    have nr : ∀ {G₁ G₂ c₁ c₂}, X.Cut G r G₁ G₂ c₁ c₂ → ∀ a ∈ G₁, a ≠ r :=
      fun D a h f => D.out₁ (f ▸ h)
    by_cases rI : r ∈ I
    · have go : ∀ {G₁ G₂ c₁ c₂}, X.Cut G r G₁ G₂ c₁ c₂ → G₁.ncard < G.ncard → c ∈ G₁ →
          ∃ d ∈ C, d ∈ E := by
        intro G₁ G₂ c₁ c₂ D lt m
        obtain ⟨S',R'⟩ := D.child (I':=(I ∩ G₁) ∪ {c₁}) (C':=C ∩ G₁) S R
          (fun a m h => h.imp (fun h => .inl ⟨h,m⟩) fun h => ⟨h,m⟩)
          (by
            rintro a ((h|h)|h)
            · exact .inl ⟨h.2,.inl h.1⟩
            · exact .inr ⟨h,.inl (.inl rI)⟩
            · exact .inl ⟨h.2,.inr h.1⟩) (fun _ => .inl (.inr rfl))
          (Set.union_subset (Set.inter_subset_left.trans R.src)
            (by simpa using R.down D.root.1 (R.src rI) D.arc₁))
        rcases D.origin m q with ⟨mx,q⟩|⟨q,-⟩
        · obtain ⟨d,h,i⟩ := ih _ lt S' R' (.inl ⟨hx,mx⟩) ⟨hc,m⟩ q rfl
          exact ⟨d,h.1,i⟩
        · obtain ⟨d,h,i⟩ := ih _ lt S' R' (.inr rfl) ⟨hc,m⟩ q rfl
          exact ⟨d,h.1,i⟩
      rcases (D.all c).mp q.right with f|m|m
      · exact (cI (f ▸ rI)).elim
      · exact go D lt₁ m
      · exact go D.symm lt₂ m
    have nx : x ≠ r := fun f => rI (f ▸ hx)
    by_cases rC : r ∈ C
    · have go : ∀ {G₁ G₂ c₁ c₂}, X.Cut G r G₁ G₂ c₁ c₂ → G₁.ncard < G.ncard → x ∈ G₁ →
          ∃ d ∈ C, d ∈ E := by
        intro G₁ G₂ c₁ c₂ D lt m
        obtain ⟨S',R'⟩ := D.child (I':=I ∩ G₁) (C':=(C ∩ G₁) ∪ {c₁}) S R
          (fun a m h => h.imp (fun h => ⟨h,m⟩) fun h => .inl ⟨h,m⟩)
          (by
            rintro a (h|h|h)
            · exact .inl ⟨h.2,.inl h.1⟩
            · exact .inl ⟨h.2,.inr h.1⟩
            · exact .inr ⟨h,.inl (.inr rC)⟩) (fun _ => .inr (.inr rfl))
          (Set.inter_subset_left.trans R.src)
        obtain ⟨d,h,i⟩ : ∃ d ∈ (C ∩ G₁) ∪ {c₁}, d ∈ E := by
          by_cases f : c = r
          · subst f
            exact ih _ lt S' R' ⟨hx,m⟩ (.inr rfl) (D.arrive m q) rfl
          · rcases D.cross m q f with q|⟨q,-⟩
            · exact ih _ lt S' R' ⟨hx,m⟩ (.inl ⟨hc,q.right⟩) q rfl
            · exact ih _ lt S' R' ⟨hx,m⟩ (.inr rfl) q rfl
        rcases h with h|h
        · exact ⟨d,h.1,i⟩
        · obtain rfl : d = c₁ := h
          exact ⟨r,rC,R.tensor D.root.1 D.tens D.arc₁ i⟩
      rcases (D.all x).mp q.left with f|m|m
      · exact (nx f).elim
      · exact go D lt₁ m
      · exact go D.symm lt₂ m
    · have nc : c ≠ r := fun f => rC (f ▸ hc)
      have go : ∀ {G₁ G₂ c₁ c₂}, X.Cut G r G₁ G₂ c₁ c₂ → G₁.ncard < G.ncard → G₂.ncard < G.ncard →
          x ∈ G₁ → ∃ d ∈ C, d ∈ E := by
        intro G₁ G₂ c₁ c₂ D lt lt' m
        by_cases J : D.Open (I ∪ C)
        · obtain ⟨S',R'⟩ := D.child (I':=I ∩ G₁) (C':=(C ∩ G₁) ∪ {c₁}) S R
            (fun a m h => h.imp (fun h => ⟨h,m⟩) fun h => .inl ⟨h,m⟩)
            (by
              rintro a (h|h|h)
              · exact .inl ⟨h.2,.inl h.1⟩
              · exact .inl ⟨h.2,.inr h.1⟩
              · exact .inr ⟨h,J⟩) (fun _ => .inr (.inr rfl))
            (Set.inter_subset_left.trans R.src)
          have way := D.cross m q nc
          obtain ⟨d,h,i⟩ : ∃ d ∈ (C ∩ G₁) ∪ {c₁}, d ∈ E := by
            rcases way with q|⟨q,-⟩
            · exact ih _ lt S' R' ⟨hx,m⟩ (.inl ⟨hc,q.right⟩) q rfl
            · exact ih _ lt S' R' ⟨hx,m⟩ (.inr rfl) q rfl
          rcases h with h|h
          · exact ⟨d,h.1,i⟩
          obtain rfl : d = c₁ := h
          have rE := R.tensor D.root.1 D.tens D.arc₁ i
          rcases way with q|⟨q,q'⟩
          · obtain ⟨S',R'⟩ := D.child (I':=(I ∩ G₁) ∪ {d}) (C':=C ∩ G₁) S R
              (fun a m h => h.imp (fun h => .inl ⟨h,m⟩) fun h => ⟨h,m⟩)
              (by
                rintro a ((h|h)|h)
                · exact .inl ⟨h.2,.inl h.1⟩
                · exact .inr ⟨h,J⟩
                · exact .inl ⟨h.2,.inr h.1⟩) (fun _ => .inl (.inr rfl))
              (Set.union_subset (Set.inter_subset_left.trans R.src) (by simpa using i))
            obtain ⟨d,h,i⟩ := ih _ lt S' R' (.inl ⟨hx,m⟩) ⟨hc,q.right⟩ q rfl
            exact ⟨d,h.1,i⟩
          · have J' : D.symm.Open (I ∪ C) := .inr ⟨x,.inl hx,m,q⟩
            obtain ⟨S',R'⟩ := D.symm.child (I':=(I ∩ G₂) ∪ {c₂}) (C':=C ∩ G₂) S R
              (fun a m h => h.imp (fun h => .inl ⟨h,m⟩) fun h => ⟨h,m⟩)
              (by
                rintro a ((h|h)|h)
                · exact .inl ⟨h.2,.inl h.1⟩
                · exact .inr ⟨h,J'⟩
                · exact .inl ⟨h.2,.inr h.1⟩) (fun _ => .inl (.inr rfl))
              (Set.union_subset (Set.inter_subset_left.trans R.src)
                (by simpa using R.down D.root.1 rE D.arc₂))
            obtain ⟨d,h,i⟩ := ih _ lt' S' R' (.inr rfl) ⟨hc,q'.right⟩ q' rfl
            exact ⟨d,h.1,i⟩
        · obtain ⟨S',R'⟩ := D.child (I':=I ∩ G₁) (C':=C ∩ G₁) S R
            (fun a m h => h.imp (fun h => ⟨h,m⟩) fun h => ⟨h,m⟩)
            (by
              rintro a (h|h)
              · exact .inl ⟨h.2,.inl h.1⟩
              · exact .inl ⟨h.2,.inr h.1⟩) (fun h => (J h).elim)
            (Set.inter_subset_left.trans R.src)
          rcases D.cross m q nc with q|⟨-,q⟩
          · obtain ⟨d,h,i⟩ := ih _ lt S' R' ⟨hx,m⟩ ⟨hc,q.right⟩ q rfl
            exact ⟨d,h.1,i⟩
          · exact (J (.inr ⟨c,.inr hc,q.right,q.symm⟩)).elim
      rcases (D.all x).mp q.left with f|m|m
      · exact (nx f).elim
      · exact go D lt₁ lt₂ m
      · exact go D.symm lt₂ lt₁ m
  · exact ⟨c,hc,flat S.part R h q (R.src hx)⟩

/-- If every node is reached from I, then E contains G. -/
theorem fills (ok : X.Correct) (full : X.Full) (S : X.Setup G I ∅) (R : X.Rules G I ∅ E) : G ⊆ E := by
  induction n : G.ncard using Nat.strong_induction_on generalizing G I with
  | _ n ih =>
  subst n
  rcases cases_root ok full S.part with ⟨r,c,hr,e,w⟩|⟨r,G₁,G₂,c₁,c₂,D⟩|h
  · have lt := smaller S (G':=G \ {r}) Set.sdiff_subset hr.1 fun h => h.2 rfl
    have done (h : G \ {r} ⊆ E) : G ⊆ E := by
      intro z hz
      by_cases f : z = r
      · subst f
        exact R.all hz e fun d k => h ⟨S.part.down k hz,fun f => by
          have : d = z := f
          exact (X.deep (this ▸ k)).false⟩
      · exact h ⟨hz,f⟩
    by_cases rI : r ∈ I
    · obtain ⟨S',R'⟩ := remove (I':=(I \ {r}) ∪ X.kids r) (C':=∅) S R hr e w
        (fun a _ na h => h.elim (fun h => .inl (.inl ⟨h,na⟩)) fun h => h.elim)
        (fun _ _ h => .inl (.inr h))
        (by
          rintro a ((h|h)|h)
          · exact .inl ⟨h.2,.inl h.1⟩
          · exact .inr ⟨h,.inl rI⟩
          · exact h.elim)
        (Set.union_subset (Set.sdiff_subset.trans R.src) fun d k => R.down hr.1 (R.src rI) k)
      exact done (ih _ lt S' R' rfl)
    · have no : r ∉ I ∪ (∅ : Set V) := by simpa using rI
      obtain ⟨S',R'⟩ := remove (I':=I) (C':=∅) S R hr e w (fun a _ _ h => h) (fun h => (no h).elim)
        (fun a h => .inl ⟨fun f => no (f ▸ h),h⟩) R.src
      exact done (ih _ lt S' R' rfl)
  · have lt₁ := smaller S D.sub₁ D.root.1 D.out₁
    have lt₂ := smaller S D.symm.sub₁ D.root.1 D.out₂
    -- once an arm is in E and can be entered, its side is in E
    have side : ∀ {G₁ G₂ c₁ c₂} (D : X.Cut G r G₁ G₂ c₁ c₂), G₁.ncard < G.ncard → D.Open (I ∪ ∅) →
        c₁ ∈ E → G₁ ⊆ E := by
      intro G₁ G₂ c₁ c₂ D lt J i
      obtain ⟨S',R'⟩ := D.child (I':=(I ∩ G₁) ∪ {c₁}) (C':=∅) S R
        (fun a m h => h.elim (fun h => .inl (.inl ⟨h,m⟩)) fun h => h.elim)
        (by
          rintro a ((h|h)|h)
          · exact .inl ⟨h.2,.inl h.1⟩
          · exact .inr ⟨h,J⟩
          · exact h.elim) (fun _ => .inl (.inr rfl))
        (Set.union_subset (Set.inter_subset_left.trans R.src) (by simpa using i))
      exact ih _ lt S' R' rfl
    have glue (rE : r ∈ E) (h₁ : G₁ ⊆ E) (h₂ : G₂ ⊆ E) : G ⊆ E := by
      intro z hz
      rcases (D.all z).mp hz with rfl|m|m
      · exact rE
      · exact h₁ m
      · exact h₂ m
    by_cases rI : r ∈ I
    · have rE := R.src rI
      exact glue rE (side D lt₁ (.inl (.inl rI)) (R.down D.root.1 rE D.arc₁))
        (side D.symm lt₂ (.inl (.inl rI)) (R.down D.root.1 rE D.arc₂))
    have go : ∀ {G₁ G₂ c₁ c₂} (D : X.Cut G r G₁ G₂ c₁ c₂), G₁.ncard < G.ncard → G₂.ncard < G.ncard →
        ∀ x ∈ I, x ∈ G₁ → X.Reach G x r → r ∈ E ∧ G₁ ⊆ E ∧ G₂ ⊆ E := by
      intro G₁ G₂ c₁ c₂ D lt lt' x hx m q
      have q := D.arrive m q
      have J' : D.symm.Open (I ∪ ∅) := .inr ⟨x,.inl hx,m,q⟩
      have key : c₁ ∈ E ∧ G₁ ⊆ E := by
        by_cases J : D.Open (I ∪ ∅)
        · obtain ⟨S',R'⟩ := D.child (I':=I ∩ G₁) (C':={c₁}) S R
            (fun a m h => h.elim (fun h => .inl ⟨h,m⟩) fun h => h.elim)
            (by
              rintro a (h|h)
              · exact .inl ⟨h.2,.inl h.1⟩
              · exact .inr ⟨h,J⟩) (fun _ => .inr rfl)
            (Set.inter_subset_left.trans R.src)
          obtain ⟨d,rfl,i⟩ := hits ok full S' R' ⟨hx,m⟩ rfl q
          exact ⟨i,side D lt J i⟩
        · obtain ⟨S',R'⟩ := D.child (I':=I ∩ G₁) (C':=∅) S R
            (fun a m h => h.elim (fun h => .inl ⟨h,m⟩) fun h => h.elim)
            (by
              rintro a (h|h)
              · exact .inl ⟨h.2,.inl h.1⟩
              · exact h.elim) (fun h => (J h).elim)
            (Set.inter_subset_left.trans R.src)
          have := ih _ lt S' R' rfl
          exact ⟨this D.mem₁,this⟩
      have rE := R.tensor D.root.1 D.tens D.arc₁ key.1
      exact ⟨rE,key.2,side D.symm lt' J' (R.down D.root.1 rE D.arc₂)⟩
    obtain ⟨x,hx,q⟩ := S.reach r D.root.1
    have hx : x ∈ I := by simpa using hx
    rcases (D.all x).mp q.left with f|m|m
    · exact (rI (f ▸ hx)).elim
    · obtain ⟨a,b,c⟩ := go D lt₁ lt₂ x hx m q
      exact glue a b c
    · obtain ⟨a,b,c⟩ := go D.symm lt₂ lt₁ x hx m q
      exact glue a c b
  · intro z hz
    obtain ⟨a,ha,q⟩ := S.reach z hz
    exact flat S.part R h q (R.src (by simpa using ha))

end PWS.LKStar.McKinley.Shape
