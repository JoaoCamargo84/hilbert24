import ProofsWithoutSyntax.LKStarHughesTiming
import ProofsWithoutSyntax.LKStarCompoundReduce

/-!
# The order of the two inputs

Exchanging the two inputs of a cut changes no result, neither for Hughes's procedure nor for
G8b. A cut root then carries B̄ ⩓ B in place of B ⩓ B̄. The two states simulate each other step
by step, because the two compound reductions are mirror images of each other.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals iso_refl)
open Perm (Addr ASeq)
open Compound (Frame)

variable {Γ Γ' Δ Δ' Θ Θ' Ω Ω' : ASeq} {A B A' B' A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : Formula}
  {c i j : Addr} {x : ℕ} {s s' b : Bool} {l m : Loc} {a : Atom ℕ} {K L K₁ K₂ : Finset Addr}
  {φ ψ : Loc → Loc}

/-! ## Exchanging the two parts of a formula -/

/-- Exchange the two parts of the formulas at the roots in K. -/
def reflect (K : Finset Addr) (l : Loc) : Loc := if l.1 ∈ K then (l.1,l.2.modifyHead not) else l

lemma reflect_at (h : c ∈ K) (b : Bool) (p : Path) : reflect K (c,b :: p) = (c,(!b) :: p) := by
  simp [reflect,h]

lemma reflect_off (h : l.1 ∉ K) : reflect K l = l := by simp [reflect,h]

lemma reflect_root (l : Loc) : (reflect K l).1 = l.1 := by
  unfold reflect; split_ifs <;> rfl

lemma reflect_reflect (l : Loc) : reflect K (reflect K l) = l := by
  obtain ⟨z,p⟩ := l
  by_cases h : z ∈ K <;> cases p <;> simp [reflect,h]

/-- Γ' is Γ with the parts of the conjunctions in K exchanged. -/
structure Mirrored (K : Finset Addr) (Γ Γ' : ASeq) : Prop where
  on : ∀ c ∈ K, ∃ A B, Γ c = some (conj A B) ∧ Γ' c = some (conj B A)
  off : ∀ z, z ∉ K → Γ' z = Γ z

lemma cross_exchange {b b' : Bool} {p q : Path} :
    Cross (conj B A) ((!b) :: p) ((!b') :: q) ↔ Cross (conj A B) (b :: p) (b' :: q) := by
  cases b <;> cases b' <;> exact Iff.rfl

namespace Mirrored

variable (h : Mirrored K Γ Γ')
include h

lemma symm : Mirrored K Γ' Γ :=
  ⟨fun c m => let ⟨A,B,p,q⟩ := h.on c m; ⟨B,A,q,p⟩,fun z n => (h.off z n).symm⟩

lemma leaf (k : Leaf Γ l a) : Leaf Γ' (reflect K l) a := by
  by_cases m : l.1 ∈ K
  · obtain ⟨A,B,p,q⟩ := h.on _ m
    obtain ⟨r,e,t⟩ := k.at_root p rfl
    obtain ⟨b,r,rfl,t⟩ := spot_conj.mp t
    rw [e,reflect_at m]
    exact ⟨_,q,spot_conj.mpr ⟨!b,r,rfl,by cases b <;> exact t⟩⟩
  · rw [reflect_off m]
    exact (leaf_congr (h.off _ m)).mpr k

lemma adj {a' : Atom ℕ} (k : Leaf Γ l a) (k' : Leaf Γ m a') :
    (raw Γ').Adj (reflect K l) (reflect K m) ↔ (raw Γ).Adj l m := by
  by_cases e : l.1 = m.1
  · by_cases n : l.1 ∈ K
    · obtain ⟨A,B,p,q⟩ := h.on _ n
      obtain ⟨r,f,t⟩ := k.at_root p rfl
      obtain ⟨r',f',t'⟩ := k'.at_root p e.symm
      obtain ⟨b,r,rfl,_⟩ := spot_conj.mp t
      obtain ⟨b',r',rfl,_⟩ := spot_conj.mp t'
      rw [f,f',reflect_at n,reflect_at n,raw_at (l:=(l.1,(!b) :: r)) q,
        raw_at (l:=(l.1,b :: r)) p]
      exact and_congr_right fun _ => cross_exchange
    · rw [reflect_off n,reflect_off (e ▸ n)]
      exact raw_congr (h.off _ n)
  · refine iff_of_false (fun r => e ?_) fun r => e r.1
    have := r.1
    rwa [reflect_root,reflect_root] at this

theorem carry : Carry Γ Γ' Set.univ (reflect K) where
  leaf := fun _ k => h.leaf k
  adj := fun _ _ k k' => h.adj k k'
  back := by
    intro l y a _ k r
    obtain ⟨_,t⟩ := (raw_leaf r).2
    refine ⟨reflect K y,trivial,(h.adj k (h.symm.leaf t)).mp ?_,reflect_reflect y⟩
    rwa [reflect_reflect]

end Mirrored

/-! ## Couplings with exchanged cut formulas -/

namespace Linking

variable {X : Linking Γ} {X' : Linking Γ'} {Y : Linking Δ} {Y' : Linking Δ'}

/-- An isomorphism that moves the leaves by φ. -/
def Moves (φ : Loc → Loc) (X : Linking Γ) (X' : Linking Γ') : Prop :=
  ∃ m : Match X X', ∀ u, X'.loc (m.tok u) = φ (X.loc u)

lemma moves_empty : X.Moves (reflect ∅) X' ↔ X.Iso X' := by
  have e (l : Loc) : reflect ∅ l = l := reflect_off (Finset.notMem_empty _)
  exact ⟨fun ⟨m,d⟩ => ⟨m.e,m.adj,fun u => (d u).trans (e _)⟩,
    fun ⟨f,a,d⟩ => ⟨⟨f,a⟩,fun u => (d u).trans (e _).symm⟩⟩

lemma Moves.iso_left {Z : Linking Θ} (h : Z.Iso X) (k : X.Moves φ X') : Z.Moves φ X' := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨m,d⟩ := k
  refine ⟨⟨e.trans m.e,fun u v => (a u v).trans (m.adj _ _)⟩,fun u => ?_⟩
  exact (d (e u.1,u.2)).trans (congrArg φ (b u))

lemma Moves.symm (h : X.Moves (reflect K) X') : X'.Moves (reflect K) X := by
  obtain ⟨m,d⟩ := h
  have back (u : Token X'.ι) : m.tok (m.e.symm u.1,u.2) = u :=
    Prod.ext (m.e.apply_symm_apply _) rfl
  refine ⟨⟨m.e.symm,fun u v => ?_⟩,fun u => ?_⟩
  · have := m.adj (m.e.symm u.1,u.2) (m.e.symm v.1,v.2)
    change _ ↔ X'.C.Adj (m.tok _) (m.tok _) at this
    rw [back,back] at this
    exact this.symm
  · have := d (m.e.symm u.1,u.2)
    rw [back] at this
    rw [this,reflect_reflect]
    rfl

/-- Skew lifting only depends on the target up to a move of its leaves. -/
lemma fails_moves (m : Match X X') (d : ∀ u, X'.loc (m.tok u) = φ (X.loc u))
    (h : Carry Γ Γ' Set.univ φ) (J : Set X.ι) (i : X.ι) :
    X.Fails J i ↔ X'.Fails (m.e '' J) (m.e i) := by
  constructor
  · rintro ⟨b,y,a,f⟩
    obtain ⟨_,t⟩ := (raw_leaf a).2
    refine ⟨b,φ y,?_,?_⟩
    · rw [show X'.loc (m.e i,b) = _ from d (i,b)]
      exact (h.adj trivial trivial (X.leaf _) t).mpr a
    · rintro ⟨_,s⟩ ⟨k,n,rfl⟩ e
      rw [show X'.loc (m.e k,s) = _ from d (k,s)]
      exact (h.adj trivial trivial (X.leaf _) t).mpr (f (k,s) n ((m.adj (i,b) (k,s)).mpr e))
  · rintro ⟨b,y,a,f⟩
    rw [show X'.loc (m.e i,b) = _ from d (i,b)] at a
    obtain ⟨y,_,r,rfl⟩ := h.back trivial (X.leaf (i,b)) a
    obtain ⟨_,t⟩ := (raw_leaf r).2
    refine ⟨b,y,r,fun ⟨k,s⟩ n e => ?_⟩
    have q := f (m.e k,s) ⟨k,n,rfl⟩ ((m.adj (i,b) (k,s)).mp e)
    rw [show X'.loc (m.e k,s) = _ from d (k,s)] at q
    exact (h.adj trivial trivial (X.leaf _) t).mp q

lemma lifts_moves (r : X.Moves φ X') (h : Carry Γ Γ' Set.univ φ) :
    X.Lifts Set.univ ↔ X'.Lifts Set.univ := by
  obtain ⟨m,d⟩ := r
  have := fun i => fails_moves m d h Set.univ i
  rw [Set.image_univ,m.e.surjective.range_eq] at this
  rw [lifts_iff,lifts_iff]
  exact ⟨fun k i _ => by
    obtain ⟨i,rfl⟩ := m.e.surjective i
    exact mt (this i).mpr (k i trivial),fun k i _ => mt (this i).mp (k _ trivial)⟩

lemma keep_moves {J : Set X.ι} {J' : Set X'.ι} (m : Match X X')
    (d : ∀ u, X'.loc (m.tok u) = φ (X.loc u)) (mem : ∀ i, i ∈ J ↔ m.e i ∈ J') :
    (X.keep J).Moves φ (X'.keep J') :=
  ⟨⟨m.e.subtypeEquiv mem,fun u v => m.adj (u.1.val,u.2) (v.1.val,v.2)⟩,
    fun u => d (u.1.val,u.2)⟩

/-! ### Projection -/

theorem carry_moves {J : Set X.ι} {J' : Set X'.ι} {S S' : Set Loc} {χ χ' : Loc → Loc}
    {h : Carry Γ Θ S χ} {k : ∀ u, u.1 ∈ J → X.loc u ∈ S}
    {h' : Carry Γ' Θ' S' χ'} {k' : ∀ u, u.1 ∈ J' → X'.loc u ∈ S'} (m : Match X X')
    (mem : ∀ i, i ∈ J ↔ m.e i ∈ J')
    (over : ∀ u : Token X.ι, u.1 ∈ J → χ' (X'.loc (m.tok u)) = ψ (χ (X.loc u))) :
    (X.carry J h k).Moves ψ (X'.carry J' h' k') :=
  ⟨⟨m.e.subtypeEquiv mem,fun u v => m.adj (u.1.val,u.2) (v.1.val,v.2)⟩,
    fun u => over (u.1.val,u.2) u.1.property⟩

lemma under_reflect (h : c ∈ K) : Under c (!b) (reflect K l) ↔ Under c b l := by
  obtain ⟨z,p⟩ := l
  by_cases e : z = c
  · subst e
    cases p <;> simp [Under,reflect,h]
  · refine iff_of_false (fun r => e ?_) fun r => e r.1
    have := r.1
    rwa [reflect_root] at this

lemma under_same (h : c ∉ K) : Under c b (reflect K l) ↔ Under c b l := by
  by_cases e : l.1 = c
  · rw [reflect_off (e ▸ h)]
  · refine iff_of_false (fun r => e ?_) fun r => e r.1
    have := r.1
    rwa [reflect_root] at this

lemma strip_reflect (h : c ∈ K) : strip c (reflect K l) = reflect (K.erase c) (strip c l) := by
  obtain ⟨z,p⟩ := l
  by_cases e : z = c
  · subst e
    cases p <;> simp [strip,reflect,h]
  · by_cases k : z ∈ K <;> simp [strip,reflect,e,k]

lemma strip_same (h : c ∉ K) : strip c (reflect K l) = reflect K (strip c l) := by
  obtain ⟨z,p⟩ := l
  by_cases e : z = c
  · subst e
    simp [strip,reflect,h]
  · by_cases k : z ∈ K <;> simp [strip,reflect,e,k]

/-- After the projection the root c is not exchanged any more. -/
theorem project_reflect (r : X.Moves (reflect K) X') (h : Γ c = some (conj A B))
    (h' : Γ' c = some (conj A' B')) (n : c ∈ K) (b : Bool) :
    (X.project h b).Moves (reflect (K.erase c)) (X'.project h' (!b)) := by
  obtain ⟨m,d⟩ := r
  refine carry_moves m (fun i => forall_congr' fun s => not_congr ?_) fun u _ => ?_
  · change _ ↔ Under c (!(!b)) (X'.loc (m.tok (i,s)))
    rw [d]
    exact (under_reflect n).symm
  · rw [d]
    exact strip_reflect n

theorem project_same (r : X.Moves (reflect K) X') (h : Γ c = some (conj A B))
    (h' : Γ' c = some (conj A' B')) (n : c ∉ K) (b : Bool) :
    (X.project h b).Moves (reflect K) (X'.project h' b) := by
  obtain ⟨m,d⟩ := r
  refine carry_moves m (fun i => forall_congr' fun s => not_congr ?_) fun u _ => ?_
  · change _ ↔ Under c (!b) (X'.loc (m.tok (i,s)))
    rw [d]
    exact (under_same n).symm
  · rw [d]
    exact strip_same n

lemma unpar_same (n : c ∉ K) (low : 0 :: c ∉ K) (high : 1 :: c ∉ K) :
    unpar c (reflect K l) = reflect K (unpar c l) := by
  obtain ⟨z,p⟩ := l
  by_cases e : z = c
  · subst e
    rcases p with _|⟨_|_,p⟩ <;> simp [unpar,reflect,n,low,high]
  · by_cases k : z ∈ K <;> simp [unpar,reflect,e,k]

theorem opened_reflect (r : X.Moves (reflect K) X') (f : Fresh Γ c) (f' : Fresh Γ' c)
    (h : Γ c = some (conj A B)) (h' : Γ' c = some (conj A' B')) (n : c ∈ K) (b : Bool)
    (e : cond b B A = disj A₀ A₁) (e' : cond (!b) B' A' = disj B₀ B₁) (low : 0 :: c ∉ K)
    (high : 1 :: c ∉ K) :
    (X.opened f h b e).Moves (reflect (K.erase c)) (X'.opened f' h' (!b) e') := by
  obtain ⟨m,d⟩ := project_reflect r h h' n b
  refine carry_moves m (fun _ => iff_of_true trivial trivial) fun u _ => ?_
  rw [d]
  exact unpar_same (Finset.notMem_erase c K) (fun q => low (Finset.mem_of_mem_erase q))
    fun q => high (Finset.mem_of_mem_erase q)

/-! ### Conjunction -/

lemma plant_reflect (n : i ∉ L) (m : c ∈ K) (h : l.1 ≠ i → (l.1 ∈ L ↔ l.1 ∈ K)) :
    plant i c (!b) (reflect L l) = reflect K (plant i c b l) := by
  obtain ⟨z,p⟩ := l
  by_cases e : z = i
  · subst e
    simp [plant,reflect,n,m]
  · have q := h e
    by_cases k : z ∈ K
    · simp [plant,reflect,e,k,q.mpr k]
    · simp [plant,reflect,e,k,mt q.mp k]

/-- A conjunction with its two sides exchanged. -/
theorem conjoin_exchange (r : X.Moves (reflect K₁) X') (t : Y.Moves (reflect K₂) Y')
    (f : Plant Γ Θ i c false A B) (g : Plant Δ Θ j c true A B)
    (f' : Plant Δ' Θ' j c false A' B') (g' : Plant Γ' Θ' i c true A' B')
    (n : i ∉ K₁) (n' : j ∉ K₂) (k : c ∈ K)
    (h : ∀ z, z ≠ i → Γ z ≠ none → (z ∈ K₁ ↔ z ∈ K))
    (h' : ∀ z, z ≠ j → Δ z ≠ none → (z ∈ K₂ ↔ z ∈ K)) :
    (X.conjoin Y f g).Moves (reflect K) (Y'.conjoin X' f' g') := by
  obtain ⟨m,d⟩ := r
  obtain ⟨m',d'⟩ := t
  have pl (u : Token X.ι) : u ∈ X.port i ↔ m.tok u ∈ X'.port i := by
    change _ ↔ (X'.loc (m.tok u)).1 = i
    rw [d,reflect_root]
    exact Iff.rfl
  have pr (u : Token Y.ι) : u ∈ Y.port j ↔ m'.tok u ∈ Y'.port j := by
    change _ ↔ (Y'.loc (m'.tok u)).1 = j
    rw [d',reflect_root]
    exact Iff.rfl
  refine ⟨⟨(m.e.sumCongr m'.e).trans (Equiv.sumComm _ _),?_⟩,?_⟩
  · rintro ⟨k|k,s⟩ ⟨l|l,t⟩
    · exact m.adj (k,s) (l,t)
    · exact and_comm.trans (and_congr (pr (l,t)) (pl (k,s)))
    · exact and_comm.trans (and_congr (pr (k,s)) (pl (l,t)))
    · exact m'.adj (k,s) (l,t)
  · rintro ⟨u|u,s⟩
    · exact (congrArg (plant i c true) (d (u,s))).trans
        (plant_reflect (b:=false) n k fun e => h _ e (X.leaf (u,s)).live)
    · exact (congrArg (plant j c false) (d' (u,s))).trans
        (plant_reflect (b:=true) n' k fun e => h' _ e (Y.leaf (u,s)).live)

/-! ### Insertion -/

theorem insert_moves (r : X.Moves φ X') (t : Y.Moves φ Y') (f : Facing Γ Δ Ω i j x s)
    (f' : Facing Γ' Δ' Ω' i j x s') (e : s' = s) (h : ∀ l, (φ l).1 = l.1) :
    (X.insert Y f).Moves φ (X'.insert Y' f') := by
  subst e
  obtain ⟨m,d⟩ := r
  obtain ⟨n,d'⟩ := t
  have mem (k : X.ι) : k ∈ X.hits i s' ↔ m.e k ∈ X'.hits i s' := by
    change _ ↔ (X'.loc (m.tok (k,s'))).1 = i
    rw [d,h]
    exact Iff.rfl
  have port (v : Token Y.ι) : (Y.loc v).1 = j ↔ (Y'.loc (n.tok v)).1 = j := by rw [d',h]
  let top : X.hits i s' ≃ X'.hits i s' := m.e.subtypeEquiv mem
  let e : Slots X Y (X.hits i s') ≃ Slots X' Y' (X'.hits i s') :=
    (m.e.subtypeEquiv fun k => not_congr (mem k)).sumCongr (top.prodCongr n.e)
  have key (w : Token (Slots X Y (X.hits i s'))) : origin Y' (X'.hits i s') j (e w.1,w.2) =
      (origin Y (X.hits i s') j w).map m.tok (Prod.map top n.tok) := by
    rcases w with ⟨k|⟨k,v⟩,t⟩
    · rfl
    · by_cases q : (Y.loc (v,t)).1 = j
      · rw [show origin Y (X.hits i s') j (.inr (k,v),t) = _ from origin_moved (v:=(v,t)) k q]
        exact origin_moved (v:=(n.e v,t)) (top k) ((port (v,t)).mp q)
      · rw [show origin Y (X.hits i s') j (.inr (k,v),t) = _ from origin_kept (v:=(v,t)) k q]
        exact origin_kept (v:=(n.e v,t)) (top k) (mt (port (v,t)).mpr q)
  refine ⟨⟨e,fun u v => ?_⟩,fun u => ?_⟩
  · change (sheet X Y (X.hits i s')).Adj _ _ ↔ (sheet X' Y' (X'.hits i s')).Adj
      (origin Y' (X'.hits i s') j (e u.1,u.2)) (origin Y' (X'.hits i s') j (e v.1,v.2))
    rw [key u,key v]
    rcases origin Y (X.hits i s') j u with a|⟨k,a⟩ <;>
      rcases origin Y (X.hits i s') j v with b|⟨l,b⟩
    · exact m.adj a b
    · exact Iff.rfl
    · exact Iff.rfl
    · exact and_congr top.injective.eq_iff.symm (n.adj a b)
  · change Sum.elim X'.loc (fun q => Y'.loc q.2) (origin Y' (X'.hits i s') j (e u.1,u.2)) =
      φ (Sum.elim X.loc (fun q => Y.loc q.2) (origin Y (X.hits i s') j u))
    rw [key u]
    cases origin Y (X.hits i s') j u with
    | inl a => exact d a
    | inr a => exact d' a.2

/-! ### The reductions -/

theorem literal_exchange (r : X.Moves (reflect K) X') (n : c ∈ K)
    (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (h' : Γ' c = some (conj (lit x (!s)) (lit x (!(!s))))) (side : Bool) :
    (X.literal h side).Moves (reflect (K.erase c)) (X'.literal h' (!side)) := by
  cases side
  · exact insert_moves (project_reflect r h h' n false) (project_reflect r h h' n true)
      facing_first facing_second (Bool.not_not s) reflect_root
  · exact insert_moves (project_reflect r h h' n true) (project_reflect r h h' n false)
      facing_second facing_first rfl reflect_root

/-- The two compound reductions are mirror images of each other. -/
theorem compound_exchange (r : X.Moves (reflect K) X') (n : c ∈ K) (f : Fresh Γ c)
    (f' : Fresh Γ' c) (low : 0 :: c ∉ K) (high : 1 :: c ∉ K)
    (h : Γ c = some (conj (disj A₀ A₁) (conj B₀ B₁)))
    (h' : Γ' c = some (conj (conj C₀ C₁) (disj D₀ D₁))) :
    (X.reduceOr f h).Moves (reflect (Insert.insert (0 :: c) (Insert.insert (1 :: c) (K.erase c))))
      (X'.reduceAnd f' h') := by
  have self : c ∉ K.erase c := Finset.notMem_erase c K
  have low' : 0 :: c ∉ K.erase c := fun q => low (Finset.mem_of_mem_erase q)
  have high' : 1 :: c ∉ K.erase c := fun q => high (Finset.mem_of_mem_erase q)
  have half := project_reflect r h h' n true
  have off {F G : Formula} {z : Addr} (e : z ≠ c)
      (k : Function.update (Function.update Γ c (some F)) c (some G) z ≠ none) :
      z ≠ 0 :: c ∧ z ≠ 1 :: c := by
    rw [Function.update_of_ne e,Function.update_of_ne e] at k
    exact f.off k
  refine conjoin_exchange (K₁:=Insert.insert (0 :: c) (K.erase c)) (K₂:=K.erase c)
    (conjoin_exchange (K₁:=K.erase c) (K₂:=K.erase c)
      (opened_reflect r f f' h h' n false rfl rfl low high)
      (project_same half (update_self_eq _) (update_self_eq _) self false) _ _ _ _ low' self
      (Finset.mem_insert_self _ _) (fun z e _ => ?_) fun z e k => ?_)
    (project_same half (update_self_eq _) (update_self_eq _) self true) _ _ _ _ ?_ self ?_
    (fun z e _ => ?_) fun z e k => ?_
  · simp [e]
  · simp [(off e k).1]
  · simp [high']
  · simp
  · simp [e]
  · simp [(off e k).1,(off e k).2]

end Linking

/-! ## States with exchanged cut formulas -/

lemma Mirrored.split (h : Mirrored K Γ Γ') (f : Fresh Γ c) (f' : Fresh Γ' c) :
    Mirrored (insert (0 :: c) (insert (1 :: c) (K.erase c)))
      (split Γ c (conj A A') (conj B B')) (split Γ' c (conj A' A) (conj B' B)) := by
  constructor
  · intro d m
    rw [Finset.mem_insert,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    · exact ⟨_,_,split_low,split_low⟩
    · exact ⟨_,_,split_high,split_high⟩
    · obtain ⟨F,G,p,q⟩ := h.on d (Finset.mem_of_mem_erase m)
      have n := Finset.ne_of_mem_erase m
      exact ⟨F,G,(split_off n (f.off (by rw [p]; simp))).trans p,
        (split_off n (f'.off (by rw [q]; simp))).trans q⟩
  · intro z n
    simp only [Finset.mem_insert,Finset.mem_erase,not_or,not_and] at n
    by_cases e : z = c
    · subst e; rw [split_self,split_self]
    · rw [split_off e ⟨n.1,n.2.1⟩,split_off e ⟨n.1,n.2.1⟩]
      exact h.off z fun k => n.2.2 e k

/-- S' is S with the two parts of every cut formula exchanged. -/
structure Mirror (S S' : State) : Prop where
  cuts : S'.cuts = S.cuts
  seq : Mirrored S.cuts S.Γ S'.Γ
  iso : S.X.Moves (reflect S.cuts) S'.X

namespace Mirror

variable {S S' T : State} {Z : Annals Ω}

lemma symm (e : Mirror S S') : Mirror S' S where
  cuts := e.cuts.symm
  seq := by rw [e.cuts]; exact e.seq.symm
  iso := by rw [e.cuts]; exact e.iso.symm

lemma lifts (e : Mirror S S') : S.X.Lifts Set.univ ↔ S'.X.Lifts Set.univ :=
  Linking.lifts_moves e.iso e.seq.carry

/-- Without cuts nothing is exchanged. -/
lemma final (e : Mirror S S') (n : S.cuts = ∅) : S'.X.Iso S.X := by
  have := e.iso
  rw [n] at this
  exact (Linking.moves_empty.mp this).symm

lemma final_core (e : Mirror S S') (n : S.cuts = ∅) : S'.X.core.Iso S.X.core :=
  (Linking.renames_id.mp (Linking.core_renames (Linking.renames_id.mpr (e.final n).symm)
    fun z _ => e.seq.off z (by rw [n]; exact Finset.notMem_empty z))).symm

theorem cut (e : Mirror S S') (o : S.Ok) (o' : S'.Ok) (m : c ∈ S.cuts) (h : Cut S c T) :
    ∃ T', Cut S' c T' ∧ Mirror T T' := by
  have m' : c ∈ S'.cuts := e.cuts ▸ m
  have f := o.fresh m
  have f' := o'.fresh m'
  have low : 0 :: c ∉ S.cuts := fun k => o.live k f.low
  have high : 1 :: c ∉ S.cuts := fun k => o.live k f.high
  obtain ⟨F,G,p,q⟩ := e.seq.on c m
  cases h with
  | orAnd A B g h out cuts iso =>
    cases Option.some.inj (h.symm.trans p)
    have h' : S'.Γ c = some (conj (conj A.dual B.dual) (disj A.dual.dual B.dual.dual)) := by
      rw [q,dual_dual,dual_dual]
    refine ⟨⟨_,insert (0 :: c) (insert (1 :: c) (S'.cuts.erase c)),S'.X.reduceAnd f' h'⟩,
      .andOr A.dual B.dual f' h' rfl rfl (.refl _),?_,?_,?_⟩
    · rw [cuts,e.cuts]
    · rw [cuts,out]
      change Mirrored _ _ (split S'.Γ c (conj A.dual A.dual.dual) (conj B.dual B.dual.dual))
      rw [dual_dual,dual_dual]
      exact e.seq.split f f'
    · rw [cuts]
      exact (Linking.compound_exchange e.iso m g f' low high h h').iso_left iso.symm
  | andOr A B g h out cuts iso =>
    cases Option.some.inj (h.symm.trans p)
    have h' : S'.Γ c = some (conj (disj A.dual B.dual) (conj A.dual.dual B.dual.dual)) := by
      rw [q,dual_dual,dual_dual]
    refine ⟨⟨_,insert (0 :: c) (insert (1 :: c) (S'.cuts.erase c)),S'.X.reduceOr f' h'⟩,
      .orAnd A.dual B.dual f' h' rfl rfl (.refl _),?_,?_,?_⟩
    · rw [cuts,e.cuts]
    · rw [cuts,out]
      change Mirrored _ _ (split S'.Γ c (conj A.dual A.dual.dual) (conj B.dual B.dual.dual))
      rw [dual_dual,dual_dual]
      exact e.seq.split f f'
    · rw [cuts]
      exact (Linking.compound_exchange e.iso.symm m f' g low high h' h).symm.iso_left iso.symm
  | literal x b side h out cuts iso =>
    cases Option.some.inj (h.symm.trans p)
    have h' : S'.Γ c = some (conj (lit x (!b)) (lit x (!(!b)))) := by rw [q,Bool.not_not]
    refine ⟨⟨_,S'.cuts.erase c,S'.X.literal h' (!side)⟩,
      .literal x (!b) (!side) h' rfl rfl (.refl _),?_,?_,?_⟩
    · rw [cuts,e.cuts]
    · rw [cuts,out]
      constructor
      · intro d k
        have n := Finset.ne_of_mem_erase k
        obtain ⟨F,G,p,q⟩ := e.seq.on d (Finset.mem_of_mem_erase k)
        exact ⟨F,G,(Function.update_of_ne n _ _).trans p,(Function.update_of_ne n _ _).trans q⟩
      · intro z k
        by_cases n : z = c
        · subst n; simp
        · exact (Function.update_of_ne n _ _).trans ((e.seq.off z fun w =>
            k (Finset.mem_erase.mpr ⟨n,w⟩)).trans (Function.update_of_ne n _ _).symm)
    · rw [cuts]
      exact (Linking.literal_exchange e.iso m h h' side).iso_left iso.symm

theorem reduce (e : Mirror S S') (o : S.Ok) (o' : S'.Ok) (h : Reduce S T) :
    ∃ T', Reduce S' T' ∧ Mirror T T' := by
  obtain ⟨c,m,h⟩ := h
  obtain ⟨T',h',b⟩ := e.cut o o' m h
  exact ⟨T',⟨c,e.cuts ▸ m,h'⟩,b⟩

theorem collect (e : Mirror S S') (h : Collects S T) : ∃ T', Collects S' T' ∧ Mirror T T' := by
  obtain ⟨Θ,K,Y⟩ := T
  obtain ⟨out,cuts,i,f,iso⟩ := h
  cases out
  cases cuts
  obtain ⟨m,d⟩ := e.iso
  refine ⟨⟨S'.Γ,S'.cuts,S'.X.keep {m.e i}ᶜ⟩,⟨rfl,rfl,m.e i,?_,.refl _⟩,e.cuts,e.seq,?_⟩
  · have := (Linking.fails_moves m d e.seq.carry _ i).mp f
    rwa [Set.image_univ,m.e.surjective.range_eq] at this
  · exact (Linking.keep_moves m d fun k => not_congr m.e.injective.eq_iff.symm).iso_left iso.symm

theorem step (e : Mirror S S') (o : S.Ok) (o' : S'.Ok) (h : Step S T) :
    ∃ T', Step S' T' ∧ Mirror T T' := by
  rcases h with h|h
  · obtain ⟨T',k,b⟩ := e.reduce o o' h
    exact ⟨T',.inl k,b⟩
  · obtain ⟨T',k,b⟩ := e.collect h
    exact ⟨T',.inr k,b⟩

theorem eager (e : Mirror S S') (o : S.Ok) (o' : S'.Ok) (h : Eager S T) :
    ∃ T', Eager S' T' ∧ Mirror T T' := by
  rcases h with h|⟨l,h⟩
  · obtain ⟨T',k,b⟩ := e.collect h
    exact ⟨T',.inl k,b⟩
  · obtain ⟨T',k,b⟩ := e.reduce o o' h
    exact ⟨T',.inr ⟨e.lifts.mp l,k⟩,b⟩

/-- A relation between states that can be repeated on the mirror image can be iterated there. -/
theorem runs {R : State → State → Prop} (sub : ∀ {u v}, R u v → Step u v)
    (sim : ∀ {u u' v}, Mirror u u' → u.Ok → u'.Ok → R u v → ∃ v', R u' v' ∧ Mirror v v')
    (e : Mirror S S') (o : S.Ok) (o' : S'.Ok) (h : Relation.ReflTransGen R S T) :
    ∃ T', Relation.ReflTransGen R S' T' ∧ Mirror T T' := by
  have go : ∃ T', Relation.ReflTransGen R S' T' ∧ Mirror T T' ∧ T.Ok ∧ T'.Ok := by
    induction h with
    | refl => exact ⟨S',.refl,e,o,o'⟩
    | tail _ h ih =>
      obtain ⟨u,r,b,p,p'⟩ := ih
      obtain ⟨v,k,d⟩ := sim b p p' h
      exact ⟨v,r.tail k,d,((sub h).ok p).1,((sub k).ok p').1⟩
  obtain ⟨T',r,b,_⟩ := go
  exact ⟨T',r,b⟩

theorem outcome (e : Mirror S S') (o : S.Ok) (o' : S'.Ok) (h : Outcome S Z) : Outcome S' Z := by
  obtain ⟨T,r,⟨n,l⟩,i⟩ := h
  obtain ⟨T',r',b⟩ := e.runs (fun h => h) (fun b => b.step) o o' r
  exact ⟨T',r',⟨b.cuts.trans n,b.lifts.mp l⟩,(b.final n).trans i⟩

theorem early (e : Mirror S S') (o : S.Ok) (o' : S'.Ok) (h : Early S Z) : Early S' Z := by
  obtain ⟨T,r,⟨n,l⟩,i⟩ := h
  obtain ⟨T',r',b⟩ := e.runs Eager.step (fun b => b.eager) o o' r
  exact ⟨T',r',⟨b.cuts.trans n,b.lifts.mp l⟩,(b.final n).trans i⟩

theorem late (e : Mirror S S') (o : S.Ok) (o' : S'.Ok) (h : Late S Z) : Late S' Z := by
  obtain ⟨T,r,n,i⟩ := h
  obtain ⟨T',r',b⟩ := e.runs .inl (fun b => b.reduce) o o' r
  exact ⟨T',r',b.cuts.trans n,(b.final_core n).trans i⟩

end Mirror

/-! ## Exchanging the inputs -/

variable {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}

theorem start_mirror (f : Frame Γ Δ Ω i j A) (h : Clear Ω c) (P : Linking Γ) (Q : Linking Δ) :
    Mirror (start f h P Q) (start f.swap h Q P) where
  cuts := rfl
  seq := by
    constructor
    · intro d m
      obtain rfl := Finset.mem_singleton.mp m
      exact ⟨A,A.dual,cut_at,cut_at.trans (by rw [dual_dual])⟩
    · intro z n
      have n : z ≠ c := mt Finset.mem_singleton.mpr n
      exact (cut_off n).trans (cut_off n).symm
  iso := by
    refine Linking.conjoin_exchange (K:={c}) (K₁:=∅) (K₂:=∅) (Linking.moves_empty.mpr (.refl _))
      (Linking.moves_empty.mpr (.refl _)) (plant_first f h) (plant_second f h)
      (plant_first f.swap h) (plant_second f.swap h) (Finset.notMem_empty _)
      (Finset.notMem_empty _) (Finset.mem_singleton_self c) (fun z e n => ?_) fun z e n => ?_
    · simpa using (plant_first f h).off e n
    · simpa using (plant_second f h).off e n

/-- Hughes's procedure does not depend on the order of the inputs. -/
theorem eliminate_exchange (f : Frame Γ Δ Ω i j A) :
    Eliminate f.swap Y X Z ↔ Eliminate f X Y Z :=
  ⟨fun ⟨c,h,r⟩ => ⟨c,h,(start_mirror f h _ _).symm.outcome (start_ok h) (start_ok h) r⟩,
    fun ⟨c,h,r⟩ => ⟨c,h,(start_mirror f h _ _).outcome (start_ok h) (start_ok h) r⟩⟩

theorem early_exchange (f : Frame Γ Δ Ω i j A) :
    EliminateEarly f.swap Y X Z ↔ EliminateEarly f X Y Z :=
  ⟨fun ⟨c,h,r⟩ => ⟨c,h,(start_mirror f h _ _).symm.early (start_ok h) (start_ok h) r⟩,
    fun ⟨c,h,r⟩ => ⟨c,h,(start_mirror f h _ _).early (start_ok h) (start_ok h) r⟩⟩

theorem late_exchange (f : Frame Γ Δ Ω i j A) :
    EliminateLate f.swap Y X Z ↔ EliminateLate f X Y Z :=
  ⟨fun ⟨c,h,r⟩ => ⟨c,h,(start_mirror f h _ _).symm.late (start_ok h) (start_ok h) r⟩,
    fun ⟨c,h,r⟩ => ⟨c,h,(start_mirror f h _ _).late (start_ok h) (start_ok h) r⟩⟩

/-! ## G8b -/

section

open Compound (Rows Slot FitsAt Layout View Round run Calculate Large graphs)

variable {zs ws : List Addr} {l m p q : Rows} {u v : Slot} {o : Compound.Ops}

lemma view_exchange (h : View Z (zs ++ ws) (p ++ q)) (e : zs.length = p.length) :
    View Z (ws ++ zs) (q ++ p) := by
  obtain ⟨f,N,⟨s,n⟩,w⟩ := h
  refine ⟨?_,N,⟨?_,fun z k => n z ?_⟩,w⟩
  · unfold FitsAt Compound.ctx at f ⊢
    simp only [List.map_append] at f ⊢
    obtain ⟨a,b⟩ := List.append_inj f (by simpa using e)
    rw [a,b]
  · simp only [List.map_append] at s ⊢
    obtain ⟨a,b⟩ := List.append_inj s (by simpa using e)
    rw [a,b]
  · rw [List.mem_append] at k ⊢
    exact fun r => k r.symm

lemma run_exchange : ∀ {n : ℕ}, run o n u l v m p q → run o n v m u l q p
  | 0, h => h
  | _+1, .erase (.left ..) => .erase (.right ..)
  | _+1, .erase (.right ..) => .erase (.left ..)
  | _+1, .left a b r => .right b a r
  | _+1, .right a b r => .left b a r

lemma large_exchange (f : Frame Γ Δ Ω i j A) (h : Large graphs i j X Y Z) :
    Large graphs j i Y X Z := by
  obtain ⟨zs,ws,u,l,v,m,p,q,e,d,x,s,y,t,k,w⟩ := h
  obtain ⟨a,g⟩ := f.tail e x.1
  obtain ⟨b,_⟩ := f.swap.tail d y.1
  have r : v.ty = u.ty.dual := by rw [a,b]
  obtain ⟨c,_⟩ := Compound.graph_safe k r s t
  refine ⟨ws,zs,v,m,u,l,q,p,d,e,y,t,x,s,?_,view_exchange w ?_⟩
  · unfold Calculate at k ⊢
    rw [r,Compound.rank_dual]
    exact run_exchange k
  · have := congrArg List.length c
    simp only [Compound.ctx,List.length_map] at this
    rw [this]
    exact g.length

/-- The results of G8b do not depend on the order of the inputs. -/
theorem reduce_exchange (f : Frame Γ Δ Ω i j A) :
    Compound.Reduce f.swap Y X Z ↔ Compound.Reduce f X Y Z := by
  cases A with
  | lit a s =>
    exact ((Compound.G8a.congr (f.atom X Y) (Compound.Frame.atom f.swap Y X).swap
      ⟨rfl,rfl,iso_refl _⟩ ⟨rfl,rfl,iso_refl _⟩).trans or_comm).symm
  | conj | disj => exact ⟨large_exchange f.swap,large_exchange f⟩

end

end PWS.LKStar.Hughes
