import ProofsWithoutSyntax.LKStarHughesRules

/-!
# Renaming roots

Every construction respects isomorphism. The isomorphisms here may also
rename roots. This compares cuts at different fresh addresses, and cut
formulas that stand at different roots of the two inputs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)

variable {Γ Γ' Δ Δ' Θ Θ' Ω Ω' : ASeq} {A B A₀ A₁ B₀ B₁ : Formula} {c c' i i' j j' : Addr}
  {x : ℕ} {s b : Bool} {l : Loc} {ρ σ : Addr → Addr}

/-- Move the root and keep the path. -/
def ren (ρ : Addr → Addr) (l : Loc) : Loc := (ρ l.1,l.2)

/-- On the roots of Γ, only c is sent to c'. -/
def Only (ρ : Addr → Addr) (Γ : ASeq) (c c' : Addr) : Prop := ∀ z, Γ z ≠ none → (ρ z = c' ↔ z = c)

lemma only_id : Only id Γ c c := fun _ _ => Iff.rfl

lemma Only.update {F : Formula} (h : Only ρ Γ c c') (l : Γ c ≠ none) :
    Only ρ (Function.update Γ c (some F)) c c' := by
  intro z n
  by_cases e : z = c
  · subst e; exact h z l
  · rw [Function.update_of_ne e] at n
    exact h z n

namespace Linking

variable {X : Linking Γ} {X' : Linking Γ'} {Y : Linking Δ} {Y' : Linking Δ'}

/-- A matching of the couples that preserves edges. -/
structure Match (X : Linking Γ) (X' : Linking Γ') where
  e : X.ι ≃ X'.ι
  adj : ∀ u v, X.C.Adj u v ↔ X'.C.Adj (e u.1,u.2) (e v.1,v.2)

def Match.tok (m : Match X X') (u : Token X.ι) : Token X'.ι := (m.e u.1,u.2)

/-- An isomorphism that renames the roots by ρ. -/
def Renames (ρ : Addr → Addr) (X : Linking Γ) (X' : Linking Γ') : Prop :=
  ∃ m : Match X X', ∀ u, X'.loc (m.tok u) = ren ρ (X.loc u)

lemma renames_id : X.Renames id X' ↔ X.Iso X' :=
  ⟨fun ⟨m,b⟩ => ⟨m.e,m.adj,b⟩,fun ⟨e,a,b⟩ => ⟨⟨e,a⟩,b⟩⟩

/-- A renaming that fixes every root in use is an isomorphism. -/
lemma Renames.iso (h : X.Renames ρ X') (k : ∀ z, Γ z ≠ none → ρ z = z) : X.Iso X' := by
  obtain ⟨m,b⟩ := h
  exact ⟨m.e,m.adj,fun u => (b u).trans (Prod.ext (k _ (X.leaf u).live) rfl)⟩

lemma Renames.iso_left {Z : Linking Θ} (h : Z.Iso X) (k : X.Renames ρ X') : Z.Renames ρ X' := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨m,d⟩ := k
  refine ⟨⟨e.trans m.e,fun u v => (a u v).trans (m.adj _ _)⟩,fun u => ?_⟩
  exact (d (e u.1,u.2)).trans (congrArg (ren ρ) (b u))

lemma Renames.iso_right {Z : Linking Θ} (h : X.Renames ρ X') (k : X'.Iso Z) : X.Renames ρ Z := by
  obtain ⟨m,d⟩ := h
  obtain ⟨e,a,b⟩ := k
  exact ⟨⟨m.e.trans e,fun u v => (m.adj u v).trans (a _ _)⟩,fun u => (b _).trans (d u)⟩

lemma Renames.card (h : X.Renames ρ X') : Nat.card X.ι = Nat.card X'.ι :=
  let ⟨m,_⟩ := h
  Nat.card_congr m.e

/-! ## Projection and conjunction -/

theorem carry_renames {K : Set X.ι} {K' : Set X'.ι} {S S' : Set Loc} {φ φ' : Loc → Loc}
    {h : Carry Γ Θ S φ} {k : ∀ u, u.1 ∈ K → X.loc u ∈ S}
    {h' : Carry Γ' Θ' S' φ'} {k' : ∀ u, u.1 ∈ K' → X'.loc u ∈ S'} (m : Match X X')
    (mem : ∀ i, i ∈ K ↔ m.e i ∈ K')
    (over : ∀ u : Token X.ι, u.1 ∈ K → φ' (X'.loc (m.tok u)) = ren σ (φ (X.loc u))) :
    (X.carry K h k).Renames σ (X'.carry K' h' k') :=
  ⟨⟨m.e.subtypeEquiv mem,fun u v => m.adj (u.1.val,u.2) (v.1.val,v.2)⟩,
    fun u => over (u.1.val,u.2) u.1.property⟩

lemma strip_ren (h : ρ l.1 = c' ↔ l.1 = c) : strip c' (ren ρ l) = ren ρ (strip c l) := by
  by_cases e : l.1 = c
  · have f := h.mpr e
    rw [e] at f
    simp [strip,ren,e,f]
  · simp [strip,ren,e,mt h.mp e]

theorem project_renames (r : X.Renames ρ X') (h : Γ c = some (conj A B))
    (h' : Γ' c' = some (conj A B)) (o : Only ρ Γ c c') (b : Bool) :
    (X.project h b).Renames ρ (X'.project h' b) := by
  obtain ⟨m,d⟩ := r
  have w (u : Token X.ι) := o _ (X.leaf u).live
  refine carry_renames m (fun i => forall_congr' fun s => not_congr ?_) fun u _ => ?_
  · change _ ↔ Under c' (!b) (X'.loc (m.tok (i,s)))
    rw [d]
    exact (and_congr (w (i,s)) Iff.rfl).symm
  · rw [d]
    exact strip_ren (w u)

lemma unpar_ren (h : ρ l.1 = c' ↔ l.1 = c) (low : ρ (0 :: c) = 0 :: c')
    (high : ρ (1 :: c) = 1 :: c') : unpar c' (ren ρ l) = ren ρ (unpar c l) := by
  obtain ⟨z,p⟩ := l
  by_cases e : z = c
  · subst e
    have f : ρ z = c' := h.mpr rfl
    rcases p with _|⟨_|_,p⟩ <;> simp [unpar,ren,f,low,high]
  · have f : ρ z ≠ c' := mt h.mp e
    simp [unpar,ren,e,f]

theorem opened_renames (r : X.Renames ρ X') (f : Fresh Γ c) (f' : Fresh Γ' c')
    (h : Γ c = some (conj A B)) (h' : Γ' c' = some (conj A B)) (o : Only ρ Γ c c') (b : Bool)
    (e : cond b B A = disj A₀ A₁) (low : ρ (0 :: c) = 0 :: c') (high : ρ (1 :: c) = 1 :: c') :
    (X.opened f h b e).Renames ρ (X'.opened f' h' b e) := by
  obtain ⟨m,d⟩ := project_renames r h h' o b
  refine carry_renames m (fun _ => iff_of_true trivial trivial) fun u _ => ?_
  rw [d]
  exact unpar_ren (o.update (by rw [h]; simp) _ ((X.project h b).leaf u).live) low high

lemma plant_ren (h : σ l.1 = i' ↔ l.1 = i) (e : ρ c = c') (a : l.1 ≠ i → σ l.1 = ρ l.1) :
    plant i' c' b (ren σ l) = ren ρ (plant i c b l) := by
  by_cases k : l.1 = i
  · simp [plant,ren,k,k ▸ h.mpr k,e]
  · have q := mt h.mp k
    rw [a k] at q
    simp [plant,ren,k,a k,q]

/-- The three renamings agree on the context and send conjunct to conjunct. -/
theorem conjoin_match {ρ₁ ρ₂ : Addr → Addr} (r : X.Renames ρ₁ X') (t : Y.Renames ρ₂ Y')
    (f : Plant Γ Θ i c false A B) (g : Plant Δ Θ j c true A B)
    (f' : Plant Γ' Θ' i' c' false A B) (g' : Plant Δ' Θ' j' c' true A B)
    (o : Only ρ₁ Γ i i') (o' : Only ρ₂ Δ j j') (e : ρ c = c')
    (a : ∀ z, z ≠ i → Γ z ≠ none → ρ₁ z = ρ z) (a' : ∀ z, z ≠ j → Δ z ≠ none → ρ₂ z = ρ z) :
    (X.conjoin Y f g).Renames ρ (X'.conjoin Y' f' g') := by
  obtain ⟨m,d⟩ := r
  obtain ⟨n,d'⟩ := t
  have pl (u : Token X.ι) : u ∈ X.port i ↔ m.tok u ∈ X'.port i' := by
    change _ ↔ (X'.loc (m.tok u)).1 = i'
    rw [d]
    exact (o _ (X.leaf u).live).symm
  have pr (u : Token Y.ι) : u ∈ Y.port j ↔ n.tok u ∈ Y'.port j' := by
    change _ ↔ (Y'.loc (n.tok u)).1 = j'
    rw [d']
    exact (o' _ (Y.leaf u).live).symm
  refine ⟨⟨m.e.sumCongr n.e,?_⟩,?_⟩
  · rintro ⟨k|k,s⟩ ⟨l|l,t⟩
    · exact m.adj (k,s) (l,t)
    · exact and_congr (pl (k,s)) (pr (l,t))
    · exact and_congr (pl (l,t)) (pr (k,s))
    · exact n.adj (k,s) (l,t)
  · rintro ⟨k|k,s⟩
    · exact (congrArg (plant i' c' false) (d (k,s))).trans
        (plant_ren (o _ (X.leaf (k,s)).live) e fun h => a _ h (X.leaf (k,s)).live)
    · exact (congrArg (plant j' c' true) (d' (k,s))).trans
        (plant_ren (o' _ (Y.leaf (k,s)).live) e fun h => a' _ h (Y.leaf (k,s)).live)

theorem conjoin_renames (r : X.Renames ρ X') (t : Y.Renames ρ Y')
    (f : Plant Γ Θ i c false A B) (g : Plant Δ Θ j c true A B)
    (f' : Plant Γ' Θ' i' c' false A B) (g' : Plant Δ' Θ' j' c' true A B)
    (o : Only ρ Γ i i') (o' : Only ρ Δ j j') (e : ρ c = c') :
    (X.conjoin Y f g).Renames ρ (X'.conjoin Y' f' g') :=
  conjoin_match r t f g f' g' o o' e (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-! ## Insertion -/

/-- The result of an insertion depends on X away from i and on Y away from j. -/
theorem graft_match {S : Set X.ι} {S' : Set X'.ι} (h : Graft X Δ Ω S i j x s)
    (h' : Graft X' Δ' Ω' S' i' j' x s) (m : Match X X') (n : Match Y Y')
    (mem : ∀ k, k ∈ S ↔ m.e k ∈ S')
    (left : ∀ u : Token X.ι, (u.1 ∈ S → u.2 ≠ s) → X'.loc (m.tok u) = ren ρ (X.loc u))
    (port : ∀ v, (Y.loc v).1 = j ↔ (Y'.loc (n.tok v)).1 = j')
    (right : ∀ v, (Y.loc v).1 ≠ j → Y'.loc (n.tok v) = ren ρ (Y.loc v)) :
    (X.graft Y h).Renames ρ (X'.graft Y' h') := by
  let top : S ≃ S' := m.e.subtypeEquiv mem
  let e : Slots X Y S ≃ Slots X' Y' S' :=
    (m.e.subtypeEquiv fun k => not_congr (mem k)).sumCongr (top.prodCongr n.e)
  have key (w : Token (Slots X Y S)) : origin Y' S' j' (e w.1,w.2) =
      (origin Y S j w).map m.tok (Prod.map top n.tok) := by
    rcases w with ⟨k|⟨k,v⟩,t⟩
    · rfl
    · by_cases q : (Y.loc (v,t)).1 = j
      · rw [show origin Y S j (.inr (k,v),t) = _ from origin_moved (v:=(v,t)) k q]
        exact origin_moved (v:=(n.e v,t)) (top k) ((port (v,t)).mp q)
      · rw [show origin Y S j (.inr (k,v),t) = _ from origin_kept (v:=(v,t)) k q]
        exact origin_kept (v:=(n.e v,t)) (top k) (mt (port (v,t)).mpr q)
  refine ⟨⟨e,fun u v => ?_⟩,fun u => ?_⟩
  · change (sheet X Y S).Adj _ _ ↔ (sheet X' Y' S').Adj (origin Y' S' j' (e u.1,u.2))
      (origin Y' S' j' (e v.1,v.2))
    rw [key u,key v]
    rcases origin Y S j u with a|⟨k,a⟩ <;> rcases origin Y S j v with b|⟨l,b⟩
    · exact m.adj a b
    · exact Iff.rfl
    · exact Iff.rfl
    · exact and_congr top.injective.eq_iff.symm (n.adj a b)
  · change Sum.elim X'.loc (fun q => Y'.loc q.2) (origin Y' S' j' (e u.1,u.2)) =
      ren ρ (Sum.elim X.loc (fun q => Y.loc q.2) (origin Y S j u))
    rw [key u]
    cases q : origin Y S j u with
    | inl a => exact left a (h.origin_left q)
    | inr a => exact right a.2 (origin_right q).1

theorem insert_renames (r : X.Renames ρ X') (t : Y.Renames ρ Y') (f : Facing Γ Δ Ω i j x s)
    (f' : Facing Γ' Δ' Ω' i' j' x s) (o : Only ρ Γ i i') (o' : Only ρ Δ j j') :
    (X.insert Y f).Renames ρ (X'.insert Y' f') := by
  obtain ⟨m,d⟩ := r
  obtain ⟨n,d'⟩ := t
  refine graft_match _ _ m n (fun k => ?_) (fun u _ => d u) (fun v => ?_) (fun v _ => d' v)
  · change _ ↔ (X'.loc (m.tok (k,s))).1 = i'
    rw [d]
    exact (o _ (X.leaf (k,s)).live).symm
  · rw [d']
    exact (o' _ (Y.leaf v).live).symm

theorem insert_congr {X' : Linking Γ} {Y' : Linking Δ} (r : X.Iso X') (t : Y.Iso Y')
    (f : Facing Γ Δ Ω i j x s) : (X.insert Y f).Iso (X'.insert Y' f) :=
  renames_id.mp (insert_renames (renames_id.mpr r) (renames_id.mpr t) f f only_id only_id)

/-! ## The two reductions -/

theorem literal_renames (r : X.Renames ρ X') (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (h' : Γ' c' = some (conj (lit x s) (lit x (!s)))) (o : Only ρ Γ c c') (side : Bool) :
    (X.literal h side).Renames ρ (X'.literal h' side) := by
  have l : Γ c ≠ none := by rw [h]; simp
  cases side
  · exact insert_renames (project_renames r h h' o false) (project_renames r h h' o true)
      facing_first facing_first (o.update l) (o.update l)
  · exact insert_renames (project_renames r h h' o true) (project_renames r h h' o false)
      facing_second facing_second (o.update l) (o.update l)

/-- What a renaming must satisfy at a compound cut. -/
structure Follows (ρ : Addr → Addr) (Γ : ASeq) (c c' : Addr) : Prop where
  only : Only ρ Γ c c'
  low : ρ (0 :: c) = 0 :: c'
  high : ρ (1 :: c) = 1 :: c'
  notLow : ∀ z, Γ z ≠ none → ρ z ≠ 0 :: c'
  notHigh : ∀ z, Γ z ≠ none → ρ z ≠ 1 :: c'

lemma follows_id (f : Fresh Γ c) : Follows id Γ c c :=
  ⟨only_id,rfl,rfl,fun _ n => (f.off n).1,fun _ n => (f.off n).2⟩

lemma split_live {z : Addr} (h : split Γ c A B z ≠ none) :
    z = 0 :: c ∨ z = 1 :: c ∨ z ≠ c ∧ Γ z ≠ none := by
  unfold split at h
  split_ifs at h with a b d
  · exact (h rfl).elim
  · exact .inl b
  · exact .inr (.inl d)
  · exact .inr (.inr ⟨a,h⟩)

lemma Follows.only_low (f : Follows ρ Γ c c') : Only ρ (split Γ c A B) (0 :: c) (0 :: c') := by
  intro z n
  rcases split_live n with rfl|rfl|⟨a,b⟩
  · exact iff_of_true f.low rfl
  · rw [f.high]; simp
  · exact iff_of_false (f.notLow z b) (fun e => f.notLow z b (e ▸ f.low))

lemma Follows.only_high (f : Follows ρ Γ c c') : Only ρ (split Γ c A B) (1 :: c) (1 :: c') := by
  intro z n
  rcases split_live n with rfl|rfl|⟨a,b⟩
  · rw [f.low]; simp
  · exact iff_of_true f.high rfl
  · exact iff_of_false (f.notHigh z b) (fun e => f.notHigh z b (e ▸ f.high))

theorem reduceOr_renames (r : X.Renames ρ X') (f : Fresh Γ c) (f' : Fresh Γ' c')
    (h : Γ c = some (conj (disj A₀ A₁) (conj B₀ B₁)))
    (h' : Γ' c' = some (conj (disj A₀ A₁) (conj B₀ B₁))) (w : Follows ρ Γ c c') :
    (X.reduceOr f h).Renames ρ (X'.reduceOr f' h') := by
  have l : Γ c ≠ none := by rw [h]; simp
  have one {F G : Formula} := (w.only.update (F:=F) l).update (F:=G) (by simp)
  have half := project_renames r h h' w.only true
  exact conjoin_renames
    (conjoin_renames (opened_renames r f f' h h' w.only false rfl w.low w.high)
      (project_renames half (update_self_eq _) (update_self_eq _) (w.only.update l) false)
      _ _ _ _ w.only_low one w.low)
    (project_renames half (update_self_eq _) (update_self_eq _) (w.only.update l) true)
    _ _ _ _ w.only_high one w.high

theorem reduceAnd_renames (r : X.Renames ρ X') (f : Fresh Γ c) (f' : Fresh Γ' c')
    (h : Γ c = some (conj (conj A₀ A₁) (disj B₀ B₁)))
    (h' : Γ' c' = some (conj (conj A₀ A₁) (disj B₀ B₁))) (w : Follows ρ Γ c c') :
    (X.reduceAnd f h).Renames ρ (X'.reduceAnd f' h') := by
  have l : Γ c ≠ none := by rw [h]; simp
  have one {F G : Formula} := (w.only.update (F:=F) l).update (F:=G) (by simp)
  have half := project_renames r h h' w.only false
  exact conjoin_renames
    (project_renames half (update_self_eq _) (update_self_eq _) (w.only.update l) true)
    (conjoin_renames
      (project_renames half (update_self_eq _) (update_self_eq _) (w.only.update l) false)
      (opened_renames r f f' h h' w.only true rfl w.low w.high)
      _ _ _ _ one w.only_low w.low)
    _ _ _ _ one w.only_high w.high

/-! ## Garbage collection -/

lemma keep_renames {K : Set X.ι} {K' : Set X'.ι} (m : Match X X')
    (d : ∀ u, X'.loc (m.tok u) = ren ρ (X.loc u)) (mem : ∀ i, i ∈ K ↔ m.e i ∈ K') :
    (X.keep K).Renames ρ (X'.keep K') :=
  ⟨⟨m.e.subtypeEquiv mem,fun u v => m.adj (u.1.val,u.2) (v.1.val,v.2)⟩,
    fun u => d (u.1.val,u.2)⟩

end Linking

end PWS.LKStar.Hughes
