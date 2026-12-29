import ProofsWithoutSyntax.LKStarMcKinleyPaths

/-!
# a8 · Switching paths without a fixed switching

`Run X a b s k`: a path from a to b with the nodes s that uses at most one successor of every node
that is not a tensor. The bit k says that the last step came from a successor of b. Runs can be cut,
joined and reversed, and they are the paths of the switchings (`Run.walk`, `Run.of_walk`).
-/

namespace PWS.LKStar.McKinley.Shape

open Relation

variable {V T : Type}

/-- One step of a path. A step down from a node that is not a tensor is allowed if the node was
not entered from a successor. -/
inductive Go (X : Shape V T) : V → Bool → V → Bool → Prop
  | down {b : V} {k : Bool} {c : V} (e : X.arc b c) (o : X.tens b ∨ k = false) : Go X b k c false
  | up {b : V} {k : Bool} {c : V} (e : X.arc c b) : Go X b k c true
  | link {b : V} {k : Bool} {c : V} (u : T) (e : b = X.leaf u) (f : c = X.leaf (X.w u)) : Go X b k c false

inductive Run (X : Shape V T) (a : V) : V → Set V → Bool → Prop
  | start : Run X a a {a} false
  | step {b c : V} {s : Set V} {k k' : Bool} (h : Run X a b s k) (e : Go X b k c k') (f : c ∉ s) :
      Run X a c (insert c s) k'

variable {X : Shape V T} {a b c d : V} {s t : Set V} {k k' : Bool} {σ : V → V}

lemma Go.mono {j : Bool} (h : Go X b k c j) (i : k = false → k' = false) : Go X b k' c j := by
  cases h with
  | down e o => exact .down e (o.imp_right i)
  | up e => exact .up e
  | link u e f => exact .link u e f

namespace Run

lemma mem_start (h : Run X a b s k) : a ∈ s := by
  induction h with
  | start => rfl
  | step _ _ _ ih => exact .inr ih

lemma mem_end (h : Run X a b s k) : b ∈ s := by
  cases h with
  | start => rfl
  | step => exact .inl rfl

lemma upto (h : Run X a b s k) (m : d ∈ s) : ∃ s' k', s' ⊆ s ∧ Run X a d s' k' := by
  induction h with
  | start => obtain rfl := m; exact ⟨_,_,subset_rfl,.start⟩
  | @step b c s k k' h e f ih =>
    rcases m with rfl|m
    · exact ⟨_,_,subset_rfl,.step h e f⟩
    · obtain ⟨s',k',i,r⟩ := ih m
      exact ⟨s',k',i.trans (Set.subset_insert _ _),r⟩

lemma suffix (h : Run X a b s k) (m : d ∈ s) :
    ∃ s' k', s' ⊆ s ∧ Run X d b s' k' ∧ (k = false → k' = false) := by
  induction h with
  | start => obtain rfl := m; exact ⟨_,_,subset_rfl,.start,id⟩
  | @step b c s k k' h e f ih =>
    by_cases q : d = c
    · subst q; exact ⟨_,_,by simp,.start,fun _ => rfl⟩
    obtain ⟨s',k',i,r,g⟩ := ih (m.resolve_left q)
    exact ⟨_,_,Set.insert_subset_insert i,.step r (e.mono g) fun z => f (i z),id⟩

/-- The first step. -/
lemma head (h : Run X a b s k) (n : a ≠ b) : ∃ c s' k₁ k', Go X a false c k₁ ∧ s' ⊆ s ∧ a ∉ s' ∧
    Run X c b s' k' ∧ (k = false → k' = false) := by
  induction h with
  | start => exact (n rfl).elim
  | @step b c s k k' h e f ih =>
    by_cases q : a = b
    · subst q
      exact ⟨c,{c},k',false,e.mono fun _ => rfl,by simp,n,.start,fun _ => rfl⟩
    obtain ⟨d,s',k₁,k₂,g,i,o,r,j⟩ := ih q
    refine ⟨d,_,k₁,_,g,Set.insert_subset_insert i,?_,.step r (e.mono j) fun z => f (i z),id⟩
    rintro (z|z)
    · exact n z
    · exact o z

lemma join (h : Run X a b t false) (r : Run X b c s k) (o : ∀ z ∈ s, z ∈ t → z = b) :
    Run X a c (t ∪ s) k := by
  induction r with
  | start => rwa [Set.union_eq_self_of_subset_right (by simpa using h.mem_end)]
  | @step d c s k k' r e f ih =>
    rw [Set.union_insert]
    refine .step (ih fun z m => o z (.inr m)) e ?_
    rintro (m|m)
    · exact f (o c (.inl rfl) m ▸ r.mem_start)
    · exact f m

lemma exists_choice (X : Shape V T) : ∃ σ, X.Choice σ := by
  classical
  refine ⟨fun m => if h : ∃ n, X.arc m n then h.choose else m,fun m n _ a => ?_⟩
  have h : ∃ n, X.arc m n := ⟨n,a⟩
  simp only [dite_eq_left h]
  exact h.choose_spec

/-- A run is a path of every switching that agrees with it. -/
theorem walk (h : Run X a b s k) : ∃ σ, X.Choice σ ∧ ∀ τ, X.Choice τ →
    (∀ n ∈ s, (n ≠ b ∨ k = true) → ¬ X.tens n → τ n = σ n) →
      ∃ p : (X.graph τ).Walk a b, p.IsPath ∧ ∀ z, z ∈ p.support ↔ z ∈ s := by
  classical
  induction h with
  | start =>
    obtain ⟨σ,c⟩ := exists_choice X
    exact ⟨σ,c,fun τ _ _ => ⟨.nil,.nil,by simp⟩⟩
  | @step b c s k k' h e f ih =>
    obtain ⟨σ,cσ,g⟩ := ih
    have key {τ : V → V} (p : (X.graph τ).Walk a b) (hp : p.IsPath) (hs : ∀ z, z ∈ p.support ↔ z ∈ s)
        (i : (X.graph τ).Adj b c) : ∃ p : (X.graph τ).Walk a c, p.IsPath ∧
          ∀ z, z ∈ p.support ↔ z ∈ insert c s := by
      refine ⟨p.concat i,hp.concat (fun m => f ((hs c).mp m)) i,fun z => ?_⟩
      simp only [SimpleGraph.Walk.support_concat,List.concat_eq_append,List.mem_append,
        List.mem_singleton,hs,Set.mem_insert_iff]
      exact or_comm
    have nb : b ≠ c := fun q => f (q ▸ h.mem_end)
    cases e with
    | down e o =>
      by_cases w : X.tens b
      · refine ⟨σ,cσ,fun τ cτ ag => ?_⟩
        obtain ⟨p,hp,hs⟩ := g τ cτ fun n m _ t => ag n (.inr m) (.inl fun q => f (q ▸ m)) t
        exact key p hp hs (.inl ⟨e,.inl w⟩)
      · have k0 := o.resolve_left w
        refine ⟨Function.update σ b c,?_,fun τ cτ ag => ?_⟩
        · intro m n hm hn
          by_cases q : m = b
          · subst q; rw [Function.update_self]; exact e
          · rw [Function.update_of_ne q]; exact cσ hm hn
        obtain ⟨p,hp,hs⟩ := g τ cτ fun n m i t => by
          have q : n ≠ b := i.resolve_right (by simp [k0])
          rw [ag n (.inr m) (.inl fun q => f (q ▸ m)) t,Function.update_of_ne q]
        refine key p hp hs (.inl ⟨e,.inr ?_⟩)
        rw [ag b (.inr h.mem_end) (.inl nb) w,Function.update_self]
    | up e =>
      refine ⟨Function.update σ c b,?_,fun τ cτ ag => ?_⟩
      · intro m n hm hn
        by_cases q : m = c
        · subst q; rw [Function.update_self]; exact e
        · rw [Function.update_of_ne q]; exact cσ hm hn
      obtain ⟨p,hp,hs⟩ := g τ cτ fun n m _ t => by
        have q : n ≠ c := fun q => f (q ▸ m)
        rw [ag n (.inr m) (.inl q) t,Function.update_of_ne q]
      refine key p hp hs (.inr (.inl ⟨e,or_iff_not_imp_left.mpr fun w => ?_⟩))
      rw [ag c (.inl rfl) (.inr rfl) w,Function.update_self]
    | link u q r =>
      refine ⟨σ,cσ,fun τ cτ ag => ?_⟩
      obtain ⟨p,hp,hs⟩ := g τ cτ fun n m _ t => ag n (.inr m) (.inl fun q => f (q ▸ m)) t
      exact key p hp hs (.inr (.inr ⟨u,q,r⟩))

/-- A run continues along a path of a switching. If the last step comes from a successor, then this is
the chosen one. -/
theorem extend {q : (X.graph σ).Walk b c} (hq : q.IsPath) (h : Run X a b s k)
    (o : ∀ z ∈ q.support, z ≠ b → z ∉ s) (i : k = true → ¬ X.tens b → σ b ∈ s) :
    ∃ k', Run X a c (s ∪ {z | z ∈ q.support}) k' ∧
      (k' = true → ¬ X.tens c → c = b ∧ k = true ∨ σ c ∈ q.support) := by
  induction q generalizing s k with
  | nil =>
    refine ⟨k,?_,fun h _ => .inl ⟨rfl,h⟩⟩
    rwa [Set.union_eq_self_of_subset_right]
    simpa using h.mem_end
  | @cons b d c e q ih =>
    obtain ⟨hq,nb⟩ := (SimpleGraph.Walk.cons_isPath_iff ..).mp hq
    have fd : d ∉ s := o d (by simp) fun r => nb (r ▸ q.start_mem_support)
    have go : ∃ k₁, Go X b k d k₁ ∧ (k₁ = true → ¬ X.tens d → σ d = b) := by
      rcases e with e|e|⟨u,r,r'⟩
      · refine ⟨false,.down e.1 (or_iff_not_imp_left.mpr fun w => ?_),nofun⟩
        by_contra g
        have g : k = true := by simpa using g
        exact fd (e.2.resolve_left w ▸ i g w)
      · exact ⟨true,.up e.1,fun _ w => (e.2.resolve_left w).symm⟩
      · exact ⟨false,.link u r r',nofun⟩
    obtain ⟨k₁,g,j⟩ := go
    obtain ⟨k',r,l⟩ := ih hq (.step h g fd) (by
      rintro z m n (z'|z')
      · exact n z'
      · exact o z (by simp [m]) (fun e => nb (e ▸ m)) z') fun i w => .inr (j i w ▸ h.mem_end)
    refine ⟨k',?_,fun h w => .inr ?_⟩
    · have : s ∪ {z | z ∈ (SimpleGraph.Walk.cons e q).support} = insert d s ∪ {z | z ∈ q.support} := by
        ext z
        simp only [SimpleGraph.Walk.support_cons,List.mem_cons,Set.mem_union,Set.mem_ofPred_eq,
          Set.mem_insert_iff]
        have := h.mem_end
        have := q.start_mem_support
        constructor
        · rintro (z'|rfl|z') <;> tauto
        · rintro ((rfl|z')|z') <;> tauto
      rwa [this]
    · rcases l h w with ⟨rfl,h'⟩|m
      · simp [j h' w]
      · simp [m]

theorem of_walk {p : (X.graph σ).Walk a b} (h : p.IsPath) :
    ∃ k, Run X a b {z | z ∈ p.support} k ∧ (k = true → ¬ X.tens b → σ b ∈ p.support) := by
  obtain ⟨k,r,g⟩ := extend h .start (fun _ _ n => n) (fun h => by cases h)
  refine ⟨k,?_,fun h w => (g h w).resolve_left fun q => by simp at q⟩
  rwa [Set.union_eq_self_of_subset_left] at r
  simp

lemma reverse (h : Run X a b s k) : ∃ k', Run X b a s k' := by
  obtain ⟨σ,c,g⟩ := h.walk
  obtain ⟨p,hp,hs⟩ := g σ c fun _ _ _ _ => rfl
  obtain ⟨k',r,-⟩ := of_walk hp.reverse
  refine ⟨k',?_⟩
  have : {z | z ∈ p.reverse.support} = s := by ext z; simp [hs]
  rwa [this] at r

/-- A run from a to a predecessor b of a that can go down to a consists of this step alone. -/
theorem no_cycle (ok : X.Correct) (h : Run X a b s k) (e : X.arc b a) (o : X.tens b ∨ k = false)
    (m : d ∈ s) (na : d ≠ a) (nb : d ≠ b) : False := by
  classical
  obtain ⟨σ,c,g⟩ := h.walk
  have key {τ} (cτ : X.Choice τ) (p : (X.graph τ).Walk a b) (hp : p.IsPath)
      (hs : ∀ z, z ∈ p.support ↔ z ∈ s) (i : (X.graph τ).Adj a b) : False := by
    have := ((ok τ cτ).subsingleton_path a b).elim ⟨p,hp⟩ (.singleton i)
    have := congrArg (fun q : (X.graph τ).Path a b => d ∈ q.1.support) this
    simp only [hs,m,SimpleGraph.Path.singleton,eq_iff_iff,true_iff] at this
    simp [na,nb] at this
  by_cases w : X.tens b
  · obtain ⟨p,hp,hs⟩ := g σ c fun _ _ _ _ => rfl
    exact key c p hp hs (.inr (.inl ⟨e,.inl w⟩))
  · have k0 := o.resolve_left w
    have cτ : X.Choice (Function.update σ b a) := by
      intro m n hm hn
      by_cases q : m = b
      · subst q; rw [Function.update_self]; exact e
      · rw [Function.update_of_ne q]; exact c hm hn
    obtain ⟨p,hp,hs⟩ := g _ cτ fun n _ i _ =>
      Function.update_of_ne (i.resolve_right (by simp [k0])) ..
    exact key cτ p hp hs (.inr (.inl ⟨e,.inr (by rw [Function.update_self])⟩))

end Run

end PWS.LKStar.McKinley.Shape
