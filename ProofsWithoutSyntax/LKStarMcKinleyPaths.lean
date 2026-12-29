import ProofsWithoutSyntax.LKStarMcKinleyShape
import ProofsWithoutSyntax.LKStarMcKinleyRuns
import Mathlib.Logic.Equiv.Basic

/-!
# Switching paths between the roots of a substructure

McKinley's Definition 32 for a shape. A substructure G is closed under successors and
under pairs of leaves. In a correct shape every switching path between two roots of G lies
in G iff no alternating path through tensors outside G leaves G and comes back.
-/

namespace PWS.LKStar.McKinley

open Relation

namespace Shape

variable {V T : Type} (X : Shape V T) (G : Set V)

/-- A substructure: closed under successors and paired leaves. -/
structure Part : Prop where
  down : ∀ {m n}, X.arc m n → m ∈ G → n ∈ G
  wire : ∀ {u}, X.leaf u ∈ G → X.leaf (X.w u) ∈ G

/-- A node of G without a predecessor in G. -/
def Root (n : V) : Prop := n ∈ G ∧ ∀ m, X.arc m n → m ∉ G

/-- Every switching path between two roots of G lies in G. -/
def Inside : Prop := ∀ σ, X.Choice σ → ∀ a b, X.Root G a → X.Root G b →
  ∀ p : (X.graph σ).Walk a b, p.IsPath → ∀ n ∈ p.support, n ∈ G

variable {X G} {σ : V → V} {k g : V} {u₂ : T}

lemma Part.below (P : X.Part G) {m n : V} (h : X.Below m n) (i : m ∈ G) : n ∈ G := by
  induction h with
  | refl => exact i
  | tail _ a ih => exact P.down a ih

/-! ## From a switching path to an alternating path -/

/-- The first visit to G. -/
lemma exit {H : SimpleGraph V} {m b : V} (p : H.Walk m b) (hp : p.IsPath) (hm : m ∉ G) (hb : b ∈ G) :
    ∃ (k g : V) (q : H.Walk m k), q.IsPath ∧ (∀ n ∈ q.support, n ∉ G ∧ n ∈ p.support) ∧
      g ∈ G ∧ g ∈ p.support ∧ H.Adj k g := by
  induction p with
  | nil => exact (hm hb).elim
  | @cons m x b h p ih =>
    obtain ⟨pp,nm⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
    by_cases hx : x ∈ G
    · exact ⟨m,x,.nil,.nil,by simp [hm],hx,by simp,h⟩
    · obtain ⟨k,g,q,a,b,c,d,e⟩ := ih pp hx hb
      refine ⟨k,g,.cons h q,(SimpleGraph.Walk.cons_isPath_iff _ _).mpr
        ⟨a,fun i => nm (b _ i).2⟩,?_,c,by simp [d],e⟩
      intro n i
      rw [SimpleGraph.Walk.support_cons,List.mem_cons] at i ⊢
      rcases i with rfl|i
      · exact ⟨hm,.inl rfl⟩
      · exact ⟨(b n i).1,.inr (b n i).2⟩

/-- A path that leaves G has a part outside G between two different nodes of G. -/
lemma excursion {H : SimpleGraph V} {a b : V} (p : H.Walk a b) (hp : p.IsPath) (ha : a ∈ G)
    (hb : b ∈ G) (h : ∃ n ∈ p.support, n ∉ G) :
    ∃ (g₁ m k g : V) (q : H.Walk m k), q.IsPath ∧ (∀ n ∈ q.support, n ∉ G) ∧ g₁ ∈ G ∧ g ∈ G ∧
      g₁ ≠ g ∧ H.Adj g₁ m ∧ H.Adj k g := by
  induction p with
  | nil =>
    obtain ⟨n,i,o⟩ := h
    simp only [SimpleGraph.Walk.support_nil,List.mem_singleton] at i
    exact (o (i ▸ ha)).elim
  | @cons a x b e p ih =>
    obtain ⟨pp,nm⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
    by_cases hx : x ∈ G
    · refine ih pp hx hb ?_
      obtain ⟨n,i,o⟩ := h
      rw [SimpleGraph.Walk.support_cons,List.mem_cons] at i
      exact ⟨n,i.resolve_left fun j => o (j ▸ ha),o⟩
    · obtain ⟨k,g,q,c,d,f,l,r⟩ := exit p pp hx hb
      exact ⟨a,x,k,g,q,c,fun n i => (d n i).1,ha,f,fun j => nm (j ▸ l),e,r⟩

/-- The turns of a walk. They end above the leaf u₂. -/
structure Track (X : Shape V T) (σ : V → V) (G : Set V) (u₂ : T) (s : List V)
    (l : List (Item V T)) : Prop where
  turns : ∀ e ∈ l, X.Turn σ e ∧ e.at_ ∈ s
  nodup : (l.map Item.at_).Nodup
  chain : List.IsChain (fun e f => Next X.w e f ∧ ¬ X.leaf e.b ∈ G) l
  last : ∃ z, l.getLast? = some z ∧ z.b = u₂

lemma Track.mono {s s' : List V} {l : List (Item V T)} (h : X.Track σ G u₂ s l)
    (le : ∀ n ∈ s, n ∈ s') : X.Track σ G u₂ s' l :=
  ⟨fun e m => ⟨(h.turns e m).1,le _ (h.turns e m).2⟩,h.nodup,h.chain,h.last⟩

lemma tens_of_two {n c d : V} (h : X.Kept σ n c) (h' : X.Kept σ n d) (ne : c ≠ d) : X.tens n :=
  h.2.elim id fun e => h'.2.resolve_right fun f => ne (e.trans f.symm)

lemma track (kg : X.Kept σ k g) (hg : g ∈ G) (d₂ : X.Down σ g (X.leaf u₂)) :
    ∀ {n : V} (q : (X.graph σ).Walk n k), q.IsPath → (∀ x ∈ q.support, x ∉ G) →
    (∀ c u, X.Kept σ n c → c ∉ q.support → c ≠ g → X.Down σ c (X.leaf u) →
      ∃ e t, X.Track σ G u₂ q.support (e :: t) ∧ e.a = u) ∧
    (∀ p, X.Kept σ p n → p ∉ q.support → ∃ b, X.Down σ n (X.leaf b) ∧ (b = u₂ ∨
      X.leaf b ∉ G ∧ ∃ e t, X.Track σ G u₂ q.support (e :: t) ∧ e.a = X.w b)) ∧
    (∀ v, n = X.leaf v → X.leaf (X.w v) ∉ q.support →
      ∃ e t, X.Track σ G u₂ q.support (e :: t) ∧ e.a = v) := by
  intro n q
  induction q with
  | @nil n =>
    intro _ _
    refine ⟨fun c u a _ ne d => ⟨⟨n,u,u₂⟩,[],⟨?_,by simp,List.isChain_singleton _,_,rfl,rfl⟩,rfl⟩,
      fun p _ _ => ⟨u₂,.head kg d₂,.inl rfl⟩,fun v e => ?_⟩
    · intro e m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨⟨tens_of_two a kg ne,c,g,ne,a.1,kg.1,d,d₂⟩,by simp⟩
    · subst e; exact (X.stop kg.1).elim
  | @cons n m k h q ih =>
    intro hp out
    obtain ⟨pp,nm⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
    simp only [SimpleGraph.Walk.support_cons,List.mem_cons,not_or] at out ⊢
    have on : n ∉ G := out n (.inl rfl)
    obtain ⟨up,down,lf⟩ := ih kg pp fun x i => out x (.inr i)
    have big : ∀ x ∈ q.support, x ∈ n :: q.support := fun x i => List.mem_cons_of_mem _ i
    refine ⟨?_,?_,?_⟩
    · rintro c u a ⟨-,nc⟩ ne d
      rcases h with h|h|⟨v,rfl,rfl⟩
      · have cm : c ≠ m := fun e => nc (e ▸ q.start_mem_support)
        obtain ⟨b,r,z⟩ := down n h nm
        have t : X.Turn σ ⟨n,u,b⟩ := ⟨tens_of_two a h cm,c,m,cm,a.1,h.1,d,r⟩
        rcases z with rfl|⟨o,e,t',T,ea⟩
        · refine ⟨⟨n,u,b⟩,[],⟨?_,by simp,List.isChain_singleton _,_,rfl,rfl⟩,rfl⟩
          intro e m
          obtain rfl := List.mem_singleton.mp m
          exact ⟨t,by simp⟩
        · refine ⟨⟨n,u,b⟩,e :: t',⟨?_,?_,List.isChain_cons_cons.mpr ⟨⟨ea.symm,o⟩,T.chain⟩,?_⟩,rfl⟩
          · intro f m
            rcases List.mem_cons.mp m with rfl|m
            · exact ⟨t,by simp⟩
            · exact ⟨(T.turns f m).1,big _ (T.turns f m).2⟩
          · rw [List.map_cons,List.nodup_cons]
            refine ⟨fun i => ?_,T.nodup⟩
            obtain ⟨f,m,eq⟩ := List.mem_map.mp i
            have eq : f.at_ = n := eq
            exact nm (eq ▸ (T.turns f m).2)
          · obtain ⟨z,a,b⟩ := T.last
            exact ⟨z,by simpa using a,b⟩
      · obtain ⟨e,t,T,ea⟩ := up n u h nm (fun e => on (e ▸ hg)) (.head a d)
        exact ⟨e,t,T.mono big,ea⟩
      · exact (X.stop a.1).elim
    · rintro p a ⟨-,np⟩
      rcases h with h|h|⟨v,rfl,rfl⟩
      · obtain ⟨b,r,z⟩ := down n h nm
        refine ⟨b,.head h r,z.imp_right ?_⟩
        rintro ⟨o,e,t,T,ea⟩
        exact ⟨o,e,t,T.mono big,ea⟩
      · exact (np (X.one a.1 h.1 ▸ q.start_mem_support)).elim
      · obtain ⟨e,t,T,ea⟩ := lf (X.w v) rfl (by rwa [X.invol])
        exact ⟨v,.refl,.inr ⟨on,e,t,T.mono big,ea⟩⟩
    · rintro v rfl ⟨-,np⟩
      rcases h with h|h|⟨u,e,rfl⟩
      · exact (X.stop h.1).elim
      · obtain ⟨e,t,T,ea⟩ := up _ v h nm (fun e => on (e ▸ hg)) .refl
        exact ⟨e,t,T.mono big,ea⟩
      · obtain rfl := X.inj e
        exact (np q.start_mem_support).elim

/-- Every node of the switched forest reaches a leaf. -/
lemma lands (c : X.Choice σ) {n : V} (h : ∃ m, X.arc m n) : ∃ u, X.Down σ n (X.leaf u) := by
  obtain ⟨B,b⟩ := (X.fin.image X.depth).bddAbove
  have b {m n} (a : X.arc m n) : X.depth n ≤ B := b ⟨n,⟨m,.inl a⟩,rfl⟩
  induction q : B - X.depth n using Nat.strong_induction_on generalizing n with
  | _ q ih =>
  subst q
  obtain ⟨m,a⟩ := h
  rcases X.live a with ⟨u,rfl⟩|⟨x,e⟩
  · exact ⟨u,.refl⟩
  have : ∃ y, X.Kept σ n y := by
    by_cases t : X.tens n
    · exact ⟨x,e,.inl t⟩
    · exact ⟨_,c t e,.inr rfl⟩
  obtain ⟨y,k⟩ := this
  obtain ⟨u,r⟩ := ih _ (by have := X.deep k.1; have := b k.1; omega) ⟨n,k.1⟩ rfl
  exact ⟨u,.head k r⟩

theorem inside_of_convex (P : X.Part G)
    (h : Convex X.Sep X.w (fun u => X.leaf u ∈ G) (· ∈ G)) : X.Inside G := by
  intro σ c a b ra rb p hp
  by_contra no
  push Not at no
  obtain ⟨g₁,m,k,g,q,qp,o,h₁,hg,ne,e,f⟩ := excursion p hp ra.1 rb.1 no
  have k₁ : X.Kept σ m g₁ := by
    have := o m q.start_mem_support
    rcases e with e|e|⟨u,rfl,rfl⟩
    · exact (this (P.down e.1 h₁)).elim
    · exact e
    · exact (this (P.wire h₁)).elim
  have k₂ : X.Kept σ k g := by
    have := o k q.end_mem_support
    rcases f with f|f|⟨u,rfl,rfl⟩
    · exact f
    · exact (this (P.down f.1 hg)).elim
    · exact (this (X.invol u ▸ P.wire hg)).elim
  obtain ⟨u₁,d₁⟩ := lands c ⟨m,k₁.1⟩
  obtain ⟨u₂,d₂⟩ := lands c ⟨k,k₂.1⟩
  obtain ⟨i,t,T,ia⟩ := (track k₂ hg d₂ q qp o).1 g₁ u₁ k₁ (fun i => o _ i h₁) ne d₁
  obtain ⟨z,hz,zb⟩ := T.last
  refine h _ ⟨fun e m => (T.turns e m).1.sep,T.nodup⟩ T.chain (fun e m => o _ (T.turns e m).2)
    ⟨i,rfl,?_⟩ ⟨z,hz,?_⟩
  · change X.leaf i.a ∈ G
    rw [ia]; exact P.below d₁.below h₁
  · change X.leaf z.b ∈ G
    rw [zb]; exact P.below d₂.below hg

/-! ## From an alternating path to a switching path -/

lemma entry {m z : V} (h : X.Below m z) (hm : m ∉ G) (hz : z ∈ G) :
    ∃ g, X.Root G g ∧ X.Below g z := by
  induction h with
  | refl => exact (hm hz).elim
  | @tail y z _ a ih =>
    by_cases hy : y ∈ G
    · obtain ⟨g,r,b⟩ := ih hy
      exact ⟨g,r,b.tail a⟩
    · exact ⟨z,⟨hz,fun m b => X.one a b ▸ hy⟩,.refl⟩

lemma root_eq (P : X.Part G) {g g' z : V} (h : X.Root G g) (h' : X.Root G g') (a : X.Below g z)
    (b : X.Below g' z) : g = g' := by
  have key {g g'} (h : X.Root G g) (h' : X.Root G g') (a : X.Below g g') : g = g' := by
    rcases a.cases_tail with e|⟨c,p,q⟩
    · exact e.symm
    · exact (h'.2 c q (P.below p h.1)).elim
  exact (total a b).elim (key h h') fun a => (key h' h a).symm

/-- A chain that comes back to its first token is a cycle. -/
lemma ring {N T : Type} {S : N → T → T → Prop} {w : T → T} {i z : Item N T} {t : List (Item N T)}
    (g : Good S (i :: t)) (c : List.IsChain (Next w) (i :: t)) (hz : (i :: t).getLast? = some z)
    (h : w z.b = i.a) : Alternating S w (i :: t) := by
  refine ⟨by simp,g,?_⟩
  rw [Cycle.chain_coe_cons,← List.cons_append,List.isChain_append]
  refine ⟨c,List.isChain_singleton _,?_⟩
  intro x hx y hy
  rw [hz] at hx
  obtain rfl := Option.some.inj hx
  obtain rfl := Option.some.inj hy
  exact h

lemma acyclic_tokens (c : X.Correct) : ¬ ∃ l, Alternating X.Sep X.w l := by
  rintro ⟨l,a⟩
  obtain ⟨U,ne,cl,m⟩ := a.induced X.sides
  exact not_correct_of_matching ne cl m c

/-- In a correct shape an alternating path has different ends. -/
lemma ends_ne (c : X.Correct) {i z : Item V T} {t : List (Item V T)} (g : Good X.Sep (i :: t))
    (h : List.IsChain (Next X.w) (i :: t)) (hz : (i :: t).getLast? = some z) : i.a ≠ z.b := by
  intro e
  have o := X.sides
  rcases t.eq_nil_or_concat with rfl|⟨s,j,rfl⟩
  · obtain rfl := Option.some.inj hz
    have := g.1 i (by simp)
    rw [e] at this
    exact o.two this this this
  · rw [List.concat_eq_append] at *
    have : z = j := by
      rw [← List.cons_append,List.getLast?_append] at hz
      exact (Option.some.inj hz).symm
    subst this
    have gi := g.1 i (by simp)
    have gz := g.1 z (by simp)
    have nd := g.2
    simp only [List.map_cons,List.map_append,List.map_nil,List.nodup_cons,List.nodup_append,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at nd
    have gs : Good X.Sep s := g.sub ((List.sublist_append_left s [z]).trans (List.sublist_cons_self _ _))
    refine acyclic_tokens c ?_
    rcases o.nest (n:=i.at_) (m:=z.at_) (by grind) gi (e ▸ o.symm gz) with p|p
    · exact ⟨_,close h gs p (by grind)⟩
    · exact ⟨_,close h gs (o.symm p) (by grind)⟩

theorem convex_of_inside (c : X.Correct) (P : X.Part G) (h : X.Inside G) :
    Convex X.Sep X.w (fun u => X.leaf u ∈ G) (· ∈ G) := by
  classical
  rintro l good ch out ⟨i,hi,ia⟩ ⟨z,hz,zb⟩
  obtain ⟨t,rfl⟩ : ∃ t, l = i :: t := by
    cases l with
    | nil => cases hi
    | cons j t => cases hi; exact ⟨t,rfl⟩
  have ch' : List.IsChain (Next X.w) (i :: t) := ch.imp fun _ _ h => h.1
  have o := X.sides
  set a₀ := i.a with ha₀
  set b₀ := z.b with hb₀
  have ne : a₀ ≠ b₀ := ends_ne c good ch' hz
  have nw : b₀ ≠ X.w a₀ := fun e => acyclic_tokens c ⟨_,ring good ch' hz (by
    rw [← hb₀,e,X.invol])⟩
  -- pair the two ends
  let τ := Equiv.swap (X.w a₀) b₀
  let w' : T → T := fun u => τ (X.w (τ u))
  have ta : τ a₀ = a₀ := Equiv.swap_apply_of_ne_of_ne (X.free a₀).symm ne
  have wa : w' a₀ = b₀ := by
    change τ (X.w (τ a₀)) = _
    rw [ta]; exact Equiv.swap_apply_left _ _
  have wb : w' b₀ = a₀ := by
    change τ (X.w (τ b₀)) = _
    rw [show τ b₀ = X.w a₀ from Equiv.swap_apply_right _ _,X.invol,ta]
  have wo {u} (hu : X.leaf u ∉ G) : w' u = X.w u := by
    have e₁ : τ u = u := Equiv.swap_apply_of_ne_of_ne (fun e => hu (e ▸ P.wire ia))
      fun e => hu (e ▸ zb)
    change τ (X.w (τ u)) = _
    rw [e₁]
    refine Equiv.swap_apply_of_ne_of_ne (fun e => hu ?_) fun e => hu ?_
    · rw [← X.invol u,e,X.invol]; exact ia
    · rw [← X.invol u,e]; exact P.wire zb
  let Al : T → Prop := fun u => X.leaf u ∉ G ∨ u = a₀ ∨ u = b₀
  let S' : V → T → T → Prop := fun n u v => X.Sep n u v ∧ n ∉ G ∧ Al u ∧ Al v
  have o' : Sides S' w' := {
    symm := fun ⟨h,k,a,b⟩ => ⟨o.symm h,k,b,a⟩
    two := fun h k l => o.two h.1 k.1 l.1
    or := fun ⟨h,k,a,b⟩ ⟨h',_,a',b'⟩ => (o.or h h').imp
      (fun ⟨p,q⟩ => ⟨⟨p,k,a,a'⟩,⟨q,k,b,b'⟩⟩) fun ⟨p,q⟩ => ⟨⟨p,k,a,b'⟩,⟨q,k,b,a'⟩⟩
    nest := fun ne ⟨h,k,_,b⟩ ⟨h',k',_,b'⟩ => (o.nest ne h h').imp
      (fun p => ⟨p,k,b',b⟩) fun p => ⟨p,k',b,b'⟩
    invol := fun u => by
      change τ (X.w (τ (τ (X.w (τ u))))) = u
      rw [Equiv.swap_apply_self,X.invol,Equiv.swap_apply_self]
    free := fun u e => X.free (τ u) (by
      have := congrArg τ e
      rwa [Equiv.swap_apply_self] at this) }
  have allow : ∀ e ∈ i :: t, Al e.a ∧ Al e.b := by
    intro e m
    obtain ⟨p,q,eq⟩ := List.mem_iff_append.mp m
    rw [eq] at ch hz
    constructor
    · cases k : p.getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff.mp k] at eq
        rw [← (List.cons.inj eq).1]; exact .inr (.inl rfl)
      | some d =>
        have := (List.isChain_append.mp ch).2.2 d k e rfl
        exact .inl fun f => this.2 (by rw [← X.invol d.b,this.1]; exact P.wire f)
    · cases q with
      | nil =>
        rw [List.getLast?_append] at hz
        have : e = z := Option.some.inj hz
        rw [this]; exact .inr (.inr rfl)
      | cons f q => exact .inl (List.isChain_cons_cons.mp (List.isChain_append.mp ch).2.1).1.2
  have alt : Alternating S' w' (i :: t) := by
    refine ring ⟨fun e m => ⟨good.1 e m,out e m,allow e m⟩,good.2⟩ (ch.imp fun e f h => ?_) hz wb
    exact (wo h.2).trans h.1
  obtain ⟨U,neU,cl,m⟩ := alt.induced o'
  have UA {u} (hu : u ∈ U) (g : X.leaf u ∈ G) : u = a₀ ∨ u = b₀ := by
    obtain ⟨v,⟨_,n,s⟩,_⟩ := m u hu
    exact s.2.2.1.resolve_left fun f => f g
  -- both ends belong to the matching
  have ua : a₀ ∈ U := by
    by_contra na
    have nb : b₀ ∉ U := fun h => na (wb ▸ cl _ h)
    have og {u} (hu : u ∈ U) : X.leaf u ∉ G := fun g => (UA hu g).elim (fun e => na (e ▸ hu))
      fun e => nb (e ▸ hu)
    refine not_correct_of_matching neU (fun u hu => wo (og hu) ▸ cl u hu) (fun u hu => ?_) c
    obtain ⟨v,⟨hv,n,s⟩,all⟩ := m u hu
    refine ⟨v,⟨hv,n,s.1⟩,?_⟩
    rintro v' ⟨hv',n',s'⟩
    refine all v' ⟨hv',n',s',fun g => og hu ?_,.inl (og hu),.inl (og hv')⟩
    obtain ⟨_,x,y,_,a,_,b,_⟩ := s'
    exact P.below (.head a b) g
  have ub : b₀ ∈ U := wa ▸ cl _ ua
  -- below its tensor, a node sees one token of U
  have single {u v z n c d} (hu : u ∈ U) (hv : v ∈ U) (hz : z ∈ U) (t : X.tens n) (on : n ∉ G)
      (cd : c ≠ d) (ac : X.arc n c) (ad : X.arc n d) (a : X.Below c (X.leaf u))
      (b : X.Below d (X.leaf v)) (k : X.Below c (X.leaf z)) : z = u := by
    have al {u} (hu : u ∈ U) : Al u := by
      obtain ⟨v,⟨_,n,s⟩,_⟩ := m u hu
      exact s.2.2.1
    exact (m v hv).unique ⟨hz,n,⟨t,d,c,cd.symm,ad,ac,b,k⟩,on,al hv,al hz⟩
      ⟨hu,n,⟨t,d,c,cd.symm,ad,ac,b,a⟩,on,al hv,al hu⟩
  have partner {u} (hu : u ∈ U) : ∃ n c d v, X.tens n ∧ n ∉ G ∧ c ≠ d ∧ X.arc n c ∧ X.arc n d ∧
      v ∈ U ∧ X.Below c (X.leaf u) ∧ X.Below d (X.leaf v) := by
    obtain ⟨v,⟨hv,n,⟨t,c,d,cd,ac,ad,a,b⟩,on,_⟩,_⟩ := m u hu
    exact ⟨n,c,d,v,t,on,cd,ac,ad,hv,a,b⟩
  let Sees (n : V) : Prop := ∃ u ∈ U, X.Below n (X.leaf u)
  let σ : V → V := fun n =>
    if h : ∃ x, X.arc n x ∧ Sees x then h.choose else if h : ∃ x, X.arc n x then h.choose else n
  have choice : X.Choice σ := by
    intro n x _ a
    by_cases h : ∃ x, X.arc n x ∧ Sees x
    · simpa only [σ,dite_eq_left h] using h.choose_spec.1
    · have h' : ∃ x, X.arc n x := ⟨x,a⟩
      simpa only [σ,dite_eq_right h,dite_eq_left h'] using h'.choose_spec
  let Q : Set V := {k | ∃ n c d u v, X.tens n ∧ n ∉ G ∧ c ≠ d ∧ X.arc n c ∧ X.arc n d ∧ u ∈ U ∧
    v ∈ U ∧ X.Below c (X.leaf u) ∧ X.Below d (X.leaf v) ∧
      (k = n ∨ X.Below c k ∧ X.Below k (X.leaf u) ∧ (k ∈ G → X.Root G k))}
  have fin : Q.Finite := by
    refine X.fin.subset ?_
    rintro k ⟨n,c,d,u,v,t,on,cd,ac,ad,hu,hv,a,b,rfl|⟨p,-⟩⟩
    · exact ⟨c,.inr ac⟩
    · rcases p.cases_tail with e|⟨z,_,q⟩
      · subst e; exact ⟨n,.inl ac⟩
      · exact ⟨z,.inl q⟩
  -- the roots above the two ends
  have top {u} (hu : u ∈ U) (g : X.leaf u ∈ G) : ∃ r, X.Root G r ∧ X.Below r (X.leaf u) ∧ r ∈ Q ∧
      ∀ z ∈ U, X.Below r (X.leaf z) → z = u := by
    obtain ⟨n,c,d,v,t,on,cd,ac,ad,hv,a,b⟩ := partner hu
    obtain ⟨r,hr,hb⟩ := entry (.head ac a) on g
    have cr : X.Below c r := by
      rcases total a hb with p|p
      · exact p
      · rcases p.cases_tail with e|⟨y,p,q⟩
        · rw [e]
        · exact (on (X.one q ac ▸ P.below p hr.1)).elim
    exact ⟨r,hr,hb,⟨n,c,d,u,v,t,on,cd,ac,ad,hu,hv,a,b,.inr ⟨cr,hb,fun _ => hr⟩⟩,
      fun z hz k => single hu hv hz t on cd ac ad a b (cr.trans k)⟩
  obtain ⟨g₁,r₁,b₁,q₁,s₁⟩ := top ua ia
  obtain ⟨g₂,r₂,b₂,q₂,s₂⟩ := top ub zb
  have ng : g₁ ≠ g₂ := fun e => ne (s₁ _ ub (e ▸ b₂)).symm
  have known {k u} (hu : u ∈ U) (r : X.Root G k) (b : X.Below k (X.leaf u)) : k = g₁ ∨ k = g₂ := by
    rcases UA hu (P.below b r.1) with rfl|rfl
    · exact .inl (root_eq P r r₁ b b₁)
    · exact .inr (root_eq P r r₂ b b₂)
  let H : SimpleGraph V := {
    Adj := fun a b => (X.graph σ).Adj a b ∧ a ∈ Q ∧ b ∈ Q
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have HG : H ≤ X.graph σ := fun _ _ h => h.1
  have closed : Closed (H ⊔ SimpleGraph.edge g₁ g₂) Q := by
    rintro k hk
    obtain ⟨n,c,d,u,v,t,on,cd,ac,ad,hu,hv,a,b,e⟩ := id hk
    have rootOf {y} (h : X.arc n y) : y ∈ G → X.Root G y := fun g => ⟨g,fun m' b => X.one h b ▸ on⟩
    rcases e with rfl|⟨p,q,rt⟩
    · have hc : c ∈ Q := ⟨k,c,d,u,v,t,on,cd,ac,ad,hu,hv,a,b,.inr ⟨.refl,a,rootOf ac⟩⟩
      have hd : d ∈ Q := ⟨k,d,c,v,u,t,on,cd.symm,ad,ac,hv,hu,b,a,.inr ⟨.refl,b,rootOf ad⟩⟩
      exact ⟨c,hc,d,hd,cd,.inl ⟨.inl ⟨ac,.inl t⟩,hk,hc⟩,.inl ⟨.inl ⟨ad,.inl t⟩,hk,hd⟩⟩
    have keep {k x} (p : X.Below c k) (e : X.arc k x) (q : X.Below x (X.leaf u)) : X.Kept σ k x := by
      refine ⟨e,.inr ?_⟩
      have h : ∃ x, X.arc k x ∧ Sees x := ⟨x,e,u,hu,q⟩
      simp only [σ,dite_eq_left h]
      obtain ⟨e',z,hz,r⟩ := h.choose_spec
      have : z = u := single hu hv hz t on cd ac ad a b (p.trans (.head e' r))
      exact same e e' q (this ▸ r)
    obtain ⟨x,hx,kx,ox⟩ : ∃ x ∈ Q, X.Kept σ x k ∧ x ∉ G := by
      rcases p.cases_tail with e|⟨z,p',e⟩
      · subst e
        exact ⟨n,⟨n,k,d,u,v,t,on,cd,ac,ad,hu,hv,a,b,.inl rfl⟩,⟨ac,.inl t⟩,on⟩
      · have oz : z ∉ G := fun g => (rt (P.down e g)).2 z e g
        exact ⟨z,⟨n,c,d,u,v,t,on,cd,ac,ad,hu,hv,a,b,.inr ⟨p',.head e q,fun g => (oz g).elim⟩⟩,
          keep p' e q,oz⟩
    have ax : (H ⊔ SimpleGraph.edge g₁ g₂).Adj k x := .inl ⟨.inr (.inl kx),hk,hx⟩
    by_cases gk : k ∈ G
    · rcases known hu (rt gk) q with rfl|rfl
      · exact ⟨x,hx,g₂,q₂,fun e => ox (e ▸ r₂.1),ax,.inr ((SimpleGraph.edge_adj ..).mpr
          ⟨.inl ⟨rfl,rfl⟩,ng⟩)⟩
      · exact ⟨x,hx,g₁,q₁,fun e => ox (e ▸ r₁.1),ax,.inr ((SimpleGraph.edge_adj ..).mpr
          ⟨.inr ⟨rfl,rfl⟩,ng.symm⟩)⟩
    · rcases q.cases_head with e|⟨y,e,r⟩
      · subst e
        have hw : X.w u ∈ U := wo gk ▸ cl u hu
        have gw : X.leaf (X.w u) ∉ G := fun g => gk (X.invol u ▸ P.wire g)
        obtain ⟨n',c',d',v',t',on',cd',ac',ad',hv',a',b'⟩ := partner hw
        have hq : X.leaf (X.w u) ∈ Q := ⟨n',c',d',X.w u,v',t',on',cd',ac',ad',hw,hv',a',b',
          .inr ⟨a',.refl,fun g => (gw g).elim⟩⟩
        refine ⟨x,hx,_,hq,?_,ax,.inl ⟨.inr (.inr ⟨u,rfl,rfl⟩),hk,hq⟩⟩
        rintro rfl
        exact X.stop kx.1
      · have hy : y ∈ Q := ⟨n,c,d,u,v,t,on,cd,ac,ad,hu,hv,a,b,.inr ⟨p.tail e,r,
          fun g => ⟨g,fun m' b => X.one e b ▸ gk⟩⟩⟩
        refine ⟨x,hx,y,hy,?_,ax,.inl ⟨.inl (keep p e r),hk,hy⟩⟩
        rintro rfl
        have := X.deep kx.1
        have := X.deep e
        omega
  have ac : H.IsAcyclic := (c σ choice).anti HG
  have reach : H.Reachable g₁ g₂ := by
    by_contra no
    exact cyclic fin ⟨g₁,q₁⟩ closed ((SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable _ _ no).mpr ac)
  obtain ⟨p,hp⟩ := reach.exists_isPath
  have all := h σ choice g₁ g₂ r₁ r₂ (p.mapLe HG) (hp.mapLe HG)
  cases p with
  | nil => exact ng rfl
  | @cons _ y _ e p =>
    have gy : y ∈ G := all y (by simp [SimpleGraph.Walk.mapLe])
    obtain ⟨n,c,d,u,v,t,on,cd,ac,ad,hu,hv,a,b,e'⟩ := e.2.2
    rcases e' with rfl|⟨p,q,rt⟩
    · exact on gy
    rcases known hu (rt gy) q with rfl|rfl
    · exact e.ne rfl
    rcases e.1 with e|e|⟨u,e,f⟩
    · exact r₂.2 _ e.1 r₁.1
    · exact r₁.2 _ e.1 r₂.1
    · have x₁ := X.inj (below_leaf (e ▸ b₁))
      have x₂ := X.inj (below_leaf (f ▸ b₂))
      exact nw (x₂.trans (congrArg X.w x₁.symm))

/-- Definition 32 and the condition on alternating paths agree on correct shapes. -/
theorem inside_iff (c : X.Correct) (P : X.Part G) :
    X.Inside G ↔ Convex X.Sep X.w (fun u => X.leaf u ∈ G) (· ∈ G) :=
  ⟨convex_of_inside c P,inside_of_convex P⟩

end Shape

end PWS.LKStar.McKinley
