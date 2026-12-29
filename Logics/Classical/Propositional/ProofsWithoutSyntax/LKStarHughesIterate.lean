import ProofsWithoutSyntax.LKStarHughesCopies

/-!
# Insertion at one token after another

Hughes's g[h/y] inserts h at one token y over the cut literal, and g[h]
repeats this until no such token is left. Every order gives the insertion at
all tokens at once.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {i j : Addr} {x : ℕ} {s : Bool}

/-- Δ can be inserted at the literal i of Γ without changing the target: its
context is part of Γ and does not contain i. -/
structure Socket (Γ Δ : ASeq) (i j : Addr) (x : ℕ) (s : Bool) : Prop where
  first : Γ i = some (lit x s)
  second : Δ j = some (lit x (!s))
  inside : ∀ {z}, z ≠ j → Δ z ≠ none → Γ z = Δ z
  away : ∀ {z}, z ≠ j → Δ z ≠ none → z ≠ i

namespace Linking

variable {X X' G : Linking Γ} {Y : Linking Δ} {S : Set X.ι}

lemma _root_.PWS.LKStar.Hughes.Socket.part (o : Socket Γ Δ i j x s) (X : Linking Γ) {S : Set X.ι}
    (h : ∀ k ∈ S, (X.loc (k,s)).1 = i) : Graft X Δ Γ S i j x s :=
  ⟨o.first,o.second,h,fun _ _ => rfl,o.inside⟩

/-- g[h/y] -/
def insertAt (X : Linking Γ) (Y : Linking Δ) (o : Socket Γ Δ i j x s) (y : X.hits i s) :
    Linking Γ := X.graft Y (S:={y.val}) (o.part X fun _ m => by
      rw [Set.mem_singleton_iff.mp m]; exact y.property)

lemma graft_nothing (h : Graft X Δ Γ ∅ i j x s) : (X.graft Y h).Iso X := by
  let e : Slots X Y ∅ ≃ X.ι :=
    ⟨Sum.elim Subtype.val fun q => q.1.property.elim,fun k => .inl ⟨k,id⟩,
      by rintro (k|k); rfl; exact k.1.property.elim,fun _ => rfl⟩
  refine ⟨e,?_,?_⟩
  · rintro ⟨k|k,a⟩ ⟨l|l,b⟩
    · exact Iff.rfl
    · exact l.1.property.elim
    · exact k.1.property.elim
    · exact k.1.property.elim
  · rintro ⟨k|k,a⟩
    · rfl
    · exact k.1.property.elim

/-- Inserting at S and then at one more couple of X is inserting at both. -/
theorem graft_graft (h : Graft X Δ Γ S i j x s) {k : X.ι} (n : k ∉ S)
    (h' : Graft (X.graft Y h) Δ Γ {(.inl ⟨k,n⟩ : Slots X Y S)} i j x s)
    (h'' : Graft X Δ Γ (S ∪ {k}) i j x s) :
    ((X.graft Y h).graft Y h').Iso (X.graft Y h'') := by
  let one : Set (Slots X Y S) := {.inl ⟨k,n⟩}
  let up (l : S) : (S ∪ {k} : Set X.ι) := ⟨l.val,.inl l.property⟩
  let new : (S ∪ {k} : Set X.ι) := ⟨k,.inr rfl⟩
  have upInj {l l' : S} : up l = up l' ↔ l = l' :=
    ⟨fun e => Subtype.ext (congrArg (fun q : (S ∪ {k} : Set X.ι) => q.val) e),congrArg up⟩
  have upNew (l : S) : up l ≠ new := fun e => n (by
    have q : l.val = k := Subtype.ext_iff.mp e
    exact q ▸ l.property)
  let g : Slots (X.graft Y h) Y one → Slots X Y (S ∪ {k})
    | .inl ⟨.inl l,m⟩ => .inl ⟨l.val,fun q => q.elim l.property fun e =>
        m (congrArg Sum.inl (Subtype.ext e))⟩
    | .inl ⟨.inr (l,v),_⟩ => .inr (up l,v)
    | .inr (_,v) => .inr (new,v)
  let τ : Token (Slots X Y S) ⊕ one × Token Y.ι → Token X.ι ⊕ (S ∪ {k} : Set X.ι) × Token Y.ι :=
    Sum.elim (fun u => (origin Y S j u).map id (Prod.map up id)) fun q => .inr (new,q.2)
  have key (w : Token (Slots (X.graft Y h) Y one)) :
      origin Y (S ∪ {k}) j (g w.1,w.2) = τ (origin (X:=X.graft Y h) Y one j w) := by
    rcases w with ⟨⟨l|⟨l,v⟩,m⟩|⟨q,v⟩,b⟩
    · rfl
    · change _ = (origin Y S j (.inr (l,v),b)).map id (Prod.map up id)
      by_cases e : (Y.loc (v,b)).1 = j
      · rw [show origin Y S j (.inr (l,v),b) = _ from origin_moved (v:=(v,b)) l e]
        exact origin_moved (v:=(v,b)) (up l) e
      · rw [show origin Y S j (.inr (l,v),b) = _ from origin_kept (v:=(v,b)) l e]
        exact origin_kept (v:=(v,b)) (up l) e
    · obtain ⟨q,rfl⟩ := q
      by_cases e : (Y.loc (v,b)).1 = j
      · have o : origin (X:=X.graft Y h) Y one j (.inr (⟨_,rfl⟩,v),b) = _ :=
          origin_moved (v:=(v,b)) ⟨_,rfl⟩ e
        rw [o]
        exact origin_moved (v:=(v,b)) new e
      · have o : origin (X:=X.graft Y h) Y one j (.inr (⟨_,rfl⟩,v),b) = _ :=
          origin_kept (v:=(v,b)) ⟨_,rfl⟩ e
        rw [o]
        exact origin_kept (v:=(v,b)) new e
  have inj : Function.Injective g := by
    rintro (⟨l|⟨l,v⟩,m⟩|⟨q,v⟩) (⟨l'|⟨l',v'⟩,m'⟩|⟨q',v'⟩) e
    · have := congrArg Subtype.val (Sum.inl_injective e)
      obtain rfl : l = l' := Subtype.ext this
      rfl
    · cases e
    · cases e
    · cases e
    · have := Prod.ext_iff.mp (Sum.inr_injective e)
      obtain rfl := upInj.mp this.1
      obtain rfl : v = v' := this.2
      rfl
    · exact (upNew l (Prod.ext_iff.mp (Sum.inr_injective e)).1).elim
    · cases e
    · exact (upNew l' (Prod.ext_iff.mp (Sum.inr_injective e)).1.symm).elim
    · obtain rfl : v = v' := (Prod.ext_iff.mp (Sum.inr_injective e)).2
      obtain ⟨q,rfl⟩ := q
      obtain ⟨q',rfl⟩ := q'
      rfl
  have sur : Function.Surjective g := by
    rintro (⟨l,m⟩|⟨⟨l,m⟩,v⟩)
    · exact ⟨.inl ⟨.inl ⟨l,fun q => m (.inl q)⟩,fun e => m (.inr
        (congrArg Subtype.val (Sum.inl_injective e)))⟩,rfl⟩
    · rcases m with m|m
      · exact ⟨.inl ⟨.inr (⟨l,m⟩,v),fun e => by cases e⟩,rfl⟩
      · obtain rfl : l = k := m
        exact ⟨.inr (⟨_,rfl⟩,v),rfl⟩
  refine ⟨Equiv.ofBijective g ⟨inj,sur⟩,?_,?_⟩
  · intro (u : Token (Slots (X.graft Y h) Y one)) (v : Token (Slots (X.graft Y h) Y one))
    refine Iff.trans ?_ (iff_of_eq (congrArg₂ (sheet X Y (S ∪ {k})).Adj (key u) (key v))).symm
    change (sheet (X.graft Y h) Y one).Adj (origin (X:=X.graft Y h) Y one j u)
      (origin (X:=X.graft Y h) Y one j v) ↔ _
    rcases origin (X:=X.graft Y h) Y one j u with a|⟨q,a⟩ <;>
      rcases origin (X:=X.graft Y h) Y one j v with b|⟨r,b⟩
    · change (sheet X Y S).Adj (origin Y S j a) (origin Y S j b) ↔ (sheet X Y (S ∪ {k})).Adj
        ((origin Y S j a).map id (Prod.map up id)) ((origin Y S j b).map id (Prod.map up id))
      rcases origin Y S j a with a|⟨l,a⟩ <;> rcases origin Y S j b with b|⟨l',b⟩
      · exact Iff.rfl
      · exact Iff.rfl
      · exact Iff.rfl
      · exact and_congr upInj.symm Iff.rfl
    · refine iff_of_false id ?_
      change ¬ (sheet X Y (S ∪ {k})).Adj ((origin Y S j a).map id (Prod.map up id)) _
      rcases origin Y S j a with a|⟨l,a⟩
      · exact id
      · exact fun e => upNew l e.1
    · refine iff_of_false id ?_
      change ¬ (sheet X Y (S ∪ {k})).Adj _ ((origin Y S j b).map id (Prod.map up id))
      rcases origin Y S j b with b|⟨l,b⟩
      · exact id
      · exact fun e => upNew l e.1.symm
    · exact and_congr (iff_of_true (Subtype.ext (q.property.trans r.property.symm)) rfl) Iff.rfl
  · intro (u : Token (Slots (X.graft Y h) Y one))
    refine (congrArg (Sum.elim X.loc fun q => Y.loc q.2) (key u)).trans ?_
    change _ = Sum.elim (X.graft Y h).loc (fun q => Y.loc q.2) (origin (X:=X.graft Y h) Y one j u)
    rcases origin (X:=X.graft Y h) Y one j u with a|⟨q,a⟩
    · change Sum.elim X.loc _ ((origin Y S j a).map id (Prod.map up id)) =
        Sum.elim X.loc (fun q => Y.loc q.2) (origin Y S j a)
      rcases origin Y S j a with a|⟨l,a⟩ <;> rfl
    · rfl

theorem insertAt_congr (o : Socket Γ Δ i j x s) (e : X.Iso G) (y : X.hits i s) :
    ∃ y' : G.hits i s, (X.insertAt Y o y).Iso (G.insertAt Y o y') := by
  obtain ⟨m,d⟩ := renames_id.mpr e
  have hit : m.e y.val ∈ G.hits i s := by
    change (G.loc (m.tok (y.val,s))).1 = i
    rw [d]; exact y.property
  refine ⟨⟨_,hit⟩,renames_id.mp (graft_match _ _ m ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
    (fun k => ?_) (fun u _ => d u) (fun _ => Iff.rfl) fun _ _ => rfl)⟩
  exact m.e.injective.eq_iff.symm

/-- One insertion, up to isomorphism. -/
def Fill (Y : Linking Δ) (o : Socket Γ Δ i j x s) (G G' : Linking Γ) : Prop :=
  ∃ y : G.hits i s, (G.insertAt Y o y).Iso G'

/-- After insertion at S the tokens over the cut literal are the old ones outside S. -/
lemma graft_hits (o : Socket Γ Δ i j x s) (h : Graft X Δ Γ S i j x s) {w : Slots X Y S}
    (m : w ∈ (X.graft Y h).hits i s) :
    ∃ (k : X.ι) (n : k ∉ S), k ∈ X.hits i s ∧ w = .inl ⟨k,n⟩ := by
  rcases w with ⟨k,n⟩|⟨l,v⟩
  · exact ⟨k,n,m,rfl⟩
  · exfalso
    change ((X.graft Y h).loc (.inr (l,v),s)).1 = i at m
    by_cases e : (Y.loc (v,s)).1 = j
    · have := (Y.over_literal o.second e).2
      cases s <;> cases this
    · have q := graft_loc_right (h:=h) (origin_kept (X:=X) (v:=(v,s)) l e)
      exact o.away e (Y.leaf (v,s)).live ((congrArg Prod.fst q).symm.trans m)

theorem fill_run {o : Socket Γ Δ i j x s} (r : Relation.ReflTransGen (Fill Y o) X G) :
    ∃ S ⊆ X.hits i s, ∃ h : Graft X Δ Γ S i j x s, (X.graft Y h).Iso G := by
  induction r with
  | refl => exact ⟨∅,Set.empty_subset _,o.part X fun _ m => m.elim,graft_nothing _⟩
  | tail _ e ih =>
    obtain ⟨S,sub,h,ih⟩ := ih
    obtain ⟨y,e⟩ := e
    obtain ⟨⟨w,m⟩,e'⟩ := insertAt_congr (Y:=Y) o ih.symm y
    obtain ⟨k,n,hk,rfl⟩ := graft_hits o h m
    have sub' : S ∪ {k} ⊆ X.hits i s := Set.union_subset sub (Set.singleton_subset_iff.mpr hk)
    exact ⟨S ∪ {k},sub',o.part X sub',(graft_graft h n _ _).symm.trans (e'.symm.trans e)⟩

theorem fill_reaches (o : Socket Γ Δ i j x s) {S : Set X.ι} (fin : S.Finite) :
    ∀ h : Graft X Δ Γ S i j x s,
      ∃ G, Relation.ReflTransGen (Fill Y o) X G ∧ (X.graft Y h).Iso G := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact fun h => ⟨X,.refl,graft_nothing h⟩
  | @insert k S n _ ih =>
    rw [← Set.union_singleton]
    intro h
    have h' : Graft X Δ Γ S i j x s := o.part X fun l m => h.hits l (.inl m)
    obtain ⟨G,r,q⟩ := ih h'
    have hk : (.inl ⟨k,n⟩ : Slots X Y S) ∈ (X.graft Y h').hits i s := h.hits k (.inr rfl)
    obtain ⟨y,e⟩ := insertAt_congr (Y:=Y) o q ⟨_,hk⟩
    exact ⟨_,r.tail ⟨y,Iso.refl _⟩,(graft_graft h' n _ h).symm.trans e⟩

/-- Hughes's g[h]. However the tokens over the cut literal are chosen, inserting at
one after another ends, and the result without that literal is the insertion at all
tokens at once. -/
theorem insertion_iterates (o : Socket Γ Δ i j x s) (f : Facing Γ Δ Ω i j x s) :
    (∃ G, Relation.ReflTransGen (Fill Y o) X G ∧ G.hits i s = ∅) ∧
      ∀ G, Relation.ReflTransGen (Fill Y o) X G → G.hits i s = ∅ →
        (G.rest i f.left).Iso (X.insert Y f) := by
  constructor
  · have h : Graft X Δ Γ (X.hits i s) i j x s := o.part X fun _ m => m
    obtain ⟨G,r,q⟩ := fill_reaches (Y:=Y) o (Set.toFinite _) h
    refine ⟨G,r,Set.eq_empty_iff_forall_notMem.mpr fun y m => ?_⟩
    obtain ⟨⟨w,m⟩,-⟩ := insertAt_congr (Y:=Y) o q.symm ⟨y,m⟩
    obtain ⟨k,n,hk,-⟩ := graft_hits o h m
    exact n hk
  · intro G r n
    obtain ⟨S,sub,h,q⟩ := fill_run r
    have all : S = X.hits i s := by
      refine sub.antisymm fun k hk => ?_
      by_contra m
      have : (.inl ⟨k,m⟩ : Slots X Y S) ∈ (X.graft Y h).hits i s := hk
      obtain ⟨y,-⟩ := insertAt_congr (Y:=Y) o q ⟨_,this⟩
      exact Set.eq_empty_iff_forall_notMem.mp n _ y.property
    subst all
    refine (rest_congr q.symm f.left).trans ?_
    obtain ⟨m,d⟩ : (X.graft Y h).Renames id (X.graft Y (f.graft X)) :=
      graft_match h (f.graft X) ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩ ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
        (fun _ => Iff.rfl) (fun _ _ => rfl) (fun _ => Iff.rfl) fun _ _ => rfl
    have off (u : Token (X.graft Y h).ι) : ((X.graft Y h).loc u).1 ≠ i := fun e => by
      obtain ⟨k,l,hk,-⟩ := graft_hits o h ((X.graft Y h).hits_complete o.first u e)
      exact l hk
    exact ⟨(Equiv.subtypeUnivEquiv fun k b => off (k,b)).trans m.e,
      fun u v => m.adj (u.1.val,u.2) (v.1.val,v.2),fun u => d (u.1.val,u.2)⟩

end Linking

variable {c : Addr}

lemma socket_first : Socket (Function.update Γ c (some (cond false (lit x (!s)) (lit x s))))
    (Function.update Γ c (some (cond true (lit x (!s)) (lit x s)))) c c x s := by
  constructor
  · simp
  · simp
  · intro z n _; simp [n]
  · exact fun n _ => n

lemma socket_second : Socket (Function.update Γ c (some (cond true (lit x (!s)) (lit x s))))
    (Function.update Γ c (some (cond false (lit x (!s)) (lit x s)))) c c x (!s) := by
  constructor
  · simp
  · simp
  · intro z n _; simp [n]
  · exact fun n _ => n

/-- Both results of the literal rule by iterated insertion. -/
theorem literal_iterates {X : Linking Γ} (h : Γ c = some (conj (lit x s) (lit x (!s)))) :
    (∀ G, Relation.ReflTransGen (Linking.Fill (X.project h true) socket_first)
        (X.project h false) G → G.hits c s = ∅ →
          (G.rest c facing_first.left).Iso (X.literal h false)) ∧
      ∀ G, Relation.ReflTransGen (Linking.Fill (X.project h false) socket_second)
        (X.project h true) G → G.hits c (!s) = ∅ →
          (G.rest c facing_second.left).Iso (X.literal h true) :=
  ⟨(Linking.insertion_iterates _ facing_first).2,(Linking.insertion_iterates _ facing_second).2⟩

end PWS.LKStar.Hughes
