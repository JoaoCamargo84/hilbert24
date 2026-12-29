import ProofsWithoutSyntax.LKStarOpaque
import ProofsWithoutSyntax.LKStarOpaqueRun

/-!
# The two readings of a residual root differ

`Opaque.Shallow` reads a residual root as a list of vertices, and a refinement may bracket a
conjunction of that root in another way. A cut can then copy a part that is not a subformula of
the given root. The result fails the test of G6, so it is not a result of `Compound.Reduce`,
although both inputs pass the test and neither uses Mix.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Opaque.Shift

open PWS.LKStar.Formula Graph Hughes Mend
open Image (Annals JoinOK iso_refl iso_symm iso_trans row Used)
open Image (Enumerates atom)
open Compound (Frame Target Reduce Cell Rows View Layout ctx FitsAt Picture Vertices)
open Perm (Addr ASeq Val NetAt)
open Weak (Site Edge Record)
open Atomic (StrongAt)

variable {Γ Δ Ω : ASeq} {A B C D : Formula} {i j z z₀ : Addr}

/-! ## Another bracketing of one root -/

/-- From A ∧ (B ∧ C) to (A ∧ B) ∧ C. -/
def turn : Path → Path
  | false :: p => false :: false :: p
  | true :: false :: p => false :: true :: p
  | true :: true :: p => true :: p
  | p => p

lemma turn_spot {p : Path} {a : Atom ℕ} (h : Spot (conj A (conj B C)) p a) :
    Spot (conj (conj A B) C) (turn p) a := by
  rcases p with _|⟨_|_,p⟩
  · exact h.elim
  · exact h
  · rcases p with _|⟨_|_,p⟩
    · exact h.elim
    · exact h
    · exact h

lemma turn_back {q : Path} {a : Atom ℕ} (h : Spot (conj (conj A B) C) q a) :
    ∃ p, Spot (conj A (conj B C)) p a ∧ turn p = q := by
  rcases q with _|⟨_|_,q⟩
  · exact h.elim
  · rcases q with _|⟨_|_,q⟩
    · exact h.elim
    · exact ⟨false :: q,h,rfl⟩
    · exact ⟨true :: false :: q,h,rfl⟩
  · exact ⟨true :: true :: q,h,rfl⟩

lemma turn_cross {p q : Path} {a b : Atom ℕ} (h : Spot (conj A (conj B C)) p a)
    (k : Spot (conj A (conj B C)) q b) :
    Cross (conj (conj A B) C) (turn p) (turn q) ↔ Cross (conj A (conj B C)) p q := by
  have sp {A : Formula} {p a} (h : Spot A p a) : (∃ a, Spot A p a) ↔ True :=
    iff_true_intro ⟨a,h⟩
  rcases p with _|⟨_|_,p⟩
  · exact h.elim
  · rcases q with _|⟨_|_,q⟩
    · exact k.elim
    · exact Iff.rfl
    · rcases q with _|⟨_|_,q⟩
      · exact k.elim
      · exact iff_of_true ⟨⟨_,h⟩,_,k⟩ ⟨⟨_,h⟩,_,k⟩
      · exact iff_of_true ⟨⟨_,h⟩,_,k⟩ ⟨⟨_,h⟩,_,k⟩
  · rcases p with _|⟨_|_,p⟩
    · exact h.elim
    all_goals
      rcases q with _|⟨_|_,q⟩
      · exact k.elim
      · exact iff_of_true ⟨⟨_,h⟩,_,k⟩ ⟨⟨_,h⟩,_,k⟩
      · rcases q with _|⟨_|_,q⟩
        · exact k.elim
        all_goals exact Iff.rfl

/-- Replace the formula at one root. -/
def put (z₀ : Addr) (D : Formula) (Γ : ASeq) : ASeq := fun z => if z = z₀ then some D else Γ z

lemma put_at : put z₀ D Γ z₀ = some D := ite_eq_left rfl
lemma put_off (h : z ≠ z₀) : put z₀ D Γ z = Γ z := ite_eq_right h

def move (z₀ : Addr) (l : Loc) : Loc := if l.1 = z₀ then (l.1,turn l.2) else l

lemma move_root (l : Loc) : (move z₀ l).1 = l.1 := by unfold move; split <;> rfl

lemma move_leaf (h : Γ z₀ = some (conj A (conj B C))) {l : Loc} {a : Atom ℕ} (k : Leaf Γ l a) :
    Leaf (put z₀ (conj (conj A B) C) Γ) (move z₀ l) a := by
  obtain ⟨z,p⟩ := l
  by_cases e : z = z₀
  · subst e
    obtain ⟨E,m,s⟩ := k
    cases Option.some.inj (h.symm.trans m)
    exact ⟨_,by rw [move_root]; exact put_at,by simpa [move] using turn_spot s⟩
  · rw [show move z₀ (z,p) = (z,p) from ite_eq_right e]
    exact (leaf_congr (put_off e)).mpr k

lemma move_adj (h : Γ z₀ = some (conj A (conj B C))) {l m : Loc} {a b : Atom ℕ}
    (k : Leaf Γ l a) (n : Leaf Γ m b) :
    (raw (put z₀ (conj (conj A B) C) Γ)).Adj (move z₀ l) (move z₀ m) ↔ (raw Γ).Adj l m := by
  obtain ⟨z,p⟩ := l
  obtain ⟨w,q⟩ := m
  by_cases f : z = w
  · subst f
    by_cases e : z = z₀
    · subst e
      obtain ⟨E,x,s⟩ := k
      cases Option.some.inj (h.symm.trans x)
      obtain ⟨E,y,t⟩ := n
      cases Option.some.inj (h.symm.trans y)
      rw [raw_at (l:=(z,p)) h,show move z (z,p) = (z,turn p) from ite_eq_left rfl,
        show move z (z,q) = (z,turn q) from ite_eq_left rfl,raw_at (l:=(z,turn p)) put_at]
      exact and_congr_right fun _ => turn_cross s t
    · rw [show move z₀ (z,p) = (z,p) from ite_eq_right e,
        show move z₀ (z,q) = (z,q) from ite_eq_right e]
      exact raw_congr (put_off e)
  · refine iff_of_false (fun r => f ?_) (fun r => f r.1)
    have := r.1
    rwa [move_root,move_root] at this

lemma move_onto (h : Γ z₀ = some (conj A (conj B C))) {l : Loc} {a : Atom ℕ}
    (k : Leaf (put z₀ (conj (conj A B) C) Γ) l a) : ∃ m, Leaf Γ m a ∧ move z₀ m = l := by
  obtain ⟨z,p⟩ := l
  by_cases e : z = z₀
  · subst e
    obtain ⟨E,m,s⟩ := k
    cases Option.some.inj (put_at.symm.trans m)
    obtain ⟨q,t,rfl⟩ := turn_back s
    exact ⟨(z,q),⟨_,h,t⟩,ite_eq_left rfl⟩
  · exact ⟨(z,p),(leaf_congr (put_off e)).mp k,ite_eq_right e⟩

/-- Every proof over the first bracketing can be read over the second. -/
theorem rebracket (h : Γ z₀ = some (conj A (conj B C))) :
    ∃ r : Refine Γ (put z₀ (conj (conj A B) C) Γ), ∀ s, loc (r.map s) = move z₀ (loc s) := by
  have ex (s : Site Γ) := leaf_site (move_leaf h (loc_leaf s))
  choose m e l using ex
  have adj (s t : Site Γ) : (Weak.target (put z₀ (conj (conj A B) C) Γ)).Adj (m s) (m t) ↔
      (Weak.target Γ).Adj s t := by
    rw [← loc_adj,← loc_adj,e,e]
    exact move_adj h (loc_leaf s) (loc_leaf t)
  refine ⟨⟨m,⟨fun s t a => (adj s t).mpr a,fun s w a => ?_⟩,l,fun s => ?_⟩,e⟩
  · obtain ⟨n,k,f⟩ := move_onto h (loc_leaf w)
    obtain ⟨t,rfl,_⟩ := leaf_site k
    obtain rfl : m t = w := loc_injective ((e t).trans f)
    exact ⟨t,(adj s t).mp a,(Weak.target _).irrefl⟩
  · exact (congrArg Prod.fst (e s)).trans (move_root _)

/-! ## Explicit pictures -/

/-- The slot of an address. -/
def At (zs : List Addr) (l : Rows) (z : Addr) (x : Compound.Slot) : Prop := (z,x) ∈ zs.zip l

lemma layout_at {zs : List Addr} {l : Rows} {N : NetAt ℕ} (d : Layout zs l N) (n : zs.Nodup)
    (e : zs.length = l.length) (v : Val ℕ) : N z = some v ↔ At zs l z (.hit v) := by
  have key : ∀ (zs : List Addr) (l : Rows), zs.length = l.length → zs.Nodup →
      zs.map N = l.map Cell.val → z ∈ zs → (N z = some v ↔ (z,Cell.hit v) ∈ zs.zip l) := by
    intro zs
    induction zs with
    | nil => intro l _ _ _ m; cases m
    | cons w zs ih =>
      intro l e n s m
      cases l with
      | nil => cases e
      | cons x l =>
        obtain ⟨a,b⟩ := List.cons.inj s
        obtain ⟨n,k⟩ := List.nodup_cons.mp n
        rw [List.zip_cons_cons,List.mem_cons]
        by_cases f : z = w
        · subst f
          rw [a]
          constructor
          · intro h
            cases x with
            | gap => cases h
            | hit y => cases h; exact .inl rfl
          · rintro (h|h)
            · cases h; rfl
            · exact (n (List.of_mem_zip h).1).elim
        · have m' := (List.mem_cons.mp m).resolve_left f
          rw [ih l (Nat.succ.inj e) k b m']
          exact ⟨.inr,fun h => h.resolve_left fun h => f (congrArg Prod.fst h)⟩
  by_cases m : z ∈ zs
  · exact key zs l e n d.slots m
  · rw [d.off z m]
    exact iff_of_false (by simp) fun h => m (List.of_mem_zip h).1

/-- The drawing of explicit slots. -/
def Links (l : Rows) (u v : Token ℕ) : Prop := ∃ x ∈ l, (Cell.draw x).Linked u v
def Marks (zs : List Addr) (l : Rows) (u : Token ℕ) (z : Addr) (s : Path) : Prop :=
  ∃ x ∈ zs.zip l, x.1 = z ∧ (u,s) ∈ (Cell.draw x.2).vertices

lemma edge_iff {zs : List Addr} {l : Rows} {N : NetAt ℕ} (d : Layout zs l N) (n : zs.Nodup)
    (e : zs.length = l.length) {u v : Token ℕ} : Edge (Perm.E N) u v ↔ Links l u v := by
  constructor
  · rintro ⟨z,g,a,b⟩
    obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp a
    exact ⟨_,(List.of_mem_zip ((layout_at d n e x).mp h)).2,b⟩
  · rintro ⟨x,m,h⟩
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem m
    have mem : (zs[k]'(e ▸ hk),l[k]) ∈ zs.zip l := by
      rw [← List.getElem_zip (h:=by simp [e,hk])]
      exact List.getElem_mem _
    cases f : l[k] with
    | gap A => rw [f] at h; rcases h with h|h <;> simp [Cell.draw,Graph.empty] at h
    | hit x =>
      rw [f] at h mem
      exact ⟨_,_,congrArg (Option.map _) ((layout_at d n e x).mpr mem),h⟩

lemma record_iff {zs : List Addr} {l : Rows} {N : NetAt ℕ} (d : Layout zs l N) (n : zs.Nodup)
    (e : zs.length = l.length) {u : Token ℕ} {z : Addr} {s : Path} :
    Record (Perm.E N) u z s ↔ Marks zs l u z s := by
  constructor
  · rintro ⟨g,a,b⟩
    obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp a
    exact ⟨_,(layout_at d n e x).mp h,rfl,b⟩
  · rintro ⟨⟨w,x⟩,m,rfl,h⟩
    cases x with
    | gap A => simp [Cell.draw,Graph.empty] at h
    | hit x => exact ⟨_,congrArg (Option.map _) ((layout_at d n e x).mpr m),h⟩

lemma used_marks {N : NetAt ℕ} {u : Token ℕ} :
    Used N u ↔ ∃ z s, Record (Perm.E N) u z s := by
  rw [Image.used_iff]
  constructor
  · rintro ⟨z,a,h,m⟩
    obtain ⟨⟨v,s⟩,k,rfl⟩ := Multiset.mem_map.mp m
    exact ⟨z,s,_,congrArg (Option.map _) h,k⟩
  · rintro ⟨z,s,g,a,b⟩
    obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp a
    exact ⟨z,x,h,Multiset.mem_map.mpr ⟨_,b,rfl⟩⟩

/-- Read a picture over the second bracketing. -/
theorem view_push {Γ Γ' : ASeq} (r : Refine Γ' Γ) (a : Target Γ') (g : ∀ s, loc (r.map s) = move z₀ (loc s))
    {X : Annals Γ'} {zs : List Addr} {l m : Rows} (v : View X zs l) (n : zs.Nodup)
    (fit : FitsAt Γ zs m) (edges : ∀ u w, Links m u w ↔ Links l u w)
    (there : ∀ u z s, Marks zs l u z s → Marks zs m u (move z₀ (z,s)).1 (move z₀ (z,s)).2)
    (back : ∀ u z s, Marks zs m u z s → ∃ s', Marks zs l u z s' ∧ move z₀ (z,s') = (z,s)) :
    View (r.push a X) zs m := by
  obtain ⟨t,N,d,e,adj,col,rec⟩ := v
  obtain ⟨M,k⟩ := Layout.exists n fit.length
  have used (u : Token ℕ) : Used M u ↔ Used N u := by
    rw [used_marks,used_marks]
    constructor
    · rintro ⟨z,s,h⟩
      obtain ⟨s',h,_⟩ := back _ _ _ ((record_iff k n fit.length).mp h)
      exact ⟨z,s',(record_iff d n t.length).mpr h⟩
    · rintro ⟨z,s,h⟩
      exact ⟨_,_,(record_iff k n fit.length).mpr (there _ _ _ ((record_iff d n t.length).mp h))⟩
  let f : Vertices M ≃ Vertices N := Equiv.subtypeEquivRight used
  refine ⟨fit,M,k,f.trans e,?_,?_,?_⟩
  · intro u w
    rw [edge_iff k n fit.length,edges,← edge_iff d n t.length]
    exact adj (f u) (f w)
  · exact fun u w => col (f u) (f w)
  · intro u z s
    have lo (z s) : Marks zs l u.val z s ↔ loc (X.h (e (f u))) = (z,s) := by
      rw [← record_iff d n t.length]
      exact (rec (f u) z s).trans ⟨fun h => Prod.ext h.1 h.2,
        fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
    have up : row (r.map ∘ X.h) z (e (f u)) s ↔ move z₀ (loc (X.h (e (f u)))) = (z,s) := by
      rw [← g]
      exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
    refine (record_iff k n fit.length).trans (Iff.trans ?_ up.symm)
    constructor
    · intro h
      obtain ⟨s',h,o⟩ := back _ _ _ h
      rw [(lo _ _).mp h,o]
    · intro h
      have o := there _ _ _ ((lo _ _).mpr (Prod.ext rfl rfl : loc (X.h (e (f u))) = (_,_)))
      change Marks zs m u (move z₀ (loc (X.h (e (f u))))).1 (move z₀ (loc (X.h (e (f u))))).2 at o
      rwa [h] at o

/-! ## The two inputs -/

open Compound.Examples Compound.Examples.Shifted

abbrev E : Formula := conj P (conj P.dual P)
abbrev F : Formula := conj (conj P P.dual) P
abbrev inside : ASeq := board [port,[0],[1],[2],[3]] (ctx (PQ 0 1 :: left))
abbrev across : ASeq := board [port,[4]] (ctx (source :: right))
abbrev below : ASeq := board ([[0],[1],[2],[3]] ++ [[4]]) (ctx (left ++ right))

/-- The first input over the given bracketing -/
abbrev given : Rows := [Cell.hit (Perm.andVal (Perm.andVal (atom 0 false 2) (atom 0 true 0))
  (atom 0 false 3)),qn 1,pn 2,pn 3]

lemma given_sound : Compound.Sound (PQ 0 1 :: given) := by
  have a := (Compound.Sound.ax 0 2).tensor (l:=[pn 2]) (m:=[PQ 0 1,qn 1])
    ((pq_sound 0 1 (by decide)).perm (.swap ..)) (by apart_tac)
  have b := a.tensor (l:=[pn 2,PQ 0 1,qn 1]) (m:=[pn 3]) (Compound.Sound.ax 0 3) (by apart_tac)
  refine b.perm ?_
  change [_,pn 2,PQ 0 1,qn 1,pn 3].Perm [PQ 0 1,_,qn 1,pn 2,pn 3]
  refine (List.perm_middle (l₁:=[_,pn 2]) (a:=PQ 0 1) (l₂:=[qn 1,pn 3])).trans ?_
  exact .cons _ (.cons _ (.swap _ _ _))

lemma given_edges (u w : Token ℕ) : Links (PQ 0 1 :: given) u w ↔ Links (PQ 0 1 :: left) u w := by
  have a : ∀ x ∈ PQ 0 1 :: given, ∀ e ∈ (Cell.draw x).edges, ∃ y ∈ PQ 0 1 :: left,
      e ∈ (Cell.draw y).edges ∨ e.swap ∈ (Cell.draw y).edges := by decide +kernel
  have b : ∀ x ∈ PQ 0 1 :: left, ∀ e ∈ (Cell.draw x).edges, ∃ y ∈ PQ 0 1 :: given,
      e ∈ (Cell.draw y).edges ∨ e.swap ∈ (Cell.draw y).edges := by decide +kernel
  constructor
  · rintro ⟨x,m,h|h⟩
    · exact a x m _ h
    · obtain ⟨y,n,k⟩ := a x m _ h
      exact ⟨y,n,k.symm⟩
  · rintro ⟨x,m,h|h⟩
    · exact b x m _ h
    · obtain ⟨y,n,k⟩ := b x m _ h
      exact ⟨y,n,k.symm⟩

lemma given_there (u : Token ℕ) (z : Addr) (s : Path)
    (h : Marks [port,[0],[1],[2],[3]] (PQ 0 1 :: left) u z s) :
    Marks [port,[0],[1],[2],[3]] (PQ 0 1 :: given) u (move [0] (z,s)).1 (move [0] (z,s)).2 := by
  have a : ∀ x ∈ [port,[0],[1],[2],[3]].zip (PQ 0 1 :: left), ∀ e ∈ (Cell.draw x.2).vertices,
      ∃ y ∈ [port,[0],[1],[2],[3]].zip (PQ 0 1 :: given), y.1 = (move [0] (x.1,e.2)).1 ∧
        (e.1,(move [0] (x.1,e.2)).2) ∈ (Cell.draw y.2).vertices := by decide +kernel
  obtain ⟨x,m,rfl,k⟩ := h
  exact a x m _ k

lemma given_back (u : Token ℕ) (z : Addr) (s : Path)
    (h : Marks [port,[0],[1],[2],[3]] (PQ 0 1 :: given) u z s) :
    ∃ s', Marks [port,[0],[1],[2],[3]] (PQ 0 1 :: left) u z s' ∧ move [0] (z,s') = (z,s) := by
  have a : ∀ x ∈ [port,[0],[1],[2],[3]].zip (PQ 0 1 :: given), ∀ e ∈ (Cell.draw x.2).vertices,
      ∃ y ∈ [port,[0],[1],[2],[3]].zip (PQ 0 1 :: left), y.1 = x.1 ∧
        (e.1,x.1,e.2) ∈ (Cell.draw y.2).vertices.map fun d => (d.1,move [0] (x.1,d.2)) := by
    decide +kernel
  obtain ⟨x,m,rfl,k⟩ := h
  obtain ⟨y,n,e,h⟩ := a x m _ k
  obtain ⟨⟨d,s'⟩,o,q⟩ := Multiset.mem_map.mp h
  obtain ⟨rfl,q⟩ := Prod.mk.inj q
  exact ⟨s',⟨y,n,e,o⟩,q⟩

/-! ## The result -/

lemma result_fails {W : Annals (put [0] F below)} {r : Refine below (put [0] F below)}
    {c : Target below} {Z : Annals below} (v : View Z ([[0],[1],[2],[3]] ++ [[4]]) (out ++ kept))
    (g : ∀ s, loc (r.map s) = move [0] (loc s)) (i : (r.push c Z).toData.Iso W.toData) :
    ¬ JoinOK W := by
  intro ok
  have ok := Image.joinOK_of_iso (iso_symm i) ok
  obtain ⟨t,N,d,e,adj,_,rec⟩ := v
  have n : ([[0],[1],[2],[3]] ++ [[4]] : List Addr).Nodup := by decide
  have mk (u : Token ℕ) (s : Path) (h : Marks ([[0],[1],[2],[3]] ++ [[4]]) (out ++ kept) u [0] s) :
      ∃ x : Vertices N, x.val = u ∧ row (r.map ∘ Z.h) [0] (e x) (turn s) := by
    have h := (record_iff d n t.length).mpr h
    refine ⟨⟨u,used_marks.mpr ⟨_,_,h⟩⟩,rfl,?_⟩
    have k := (rec ⟨u,used_marks.mpr ⟨_,_,h⟩⟩ _ _).mp h
    have o := g (Z.h (e ⟨u,used_marks.mpr ⟨_,_,h⟩⟩))
    rw [show loc (Z.h (e ⟨u,used_marks.mpr ⟨_,_,h⟩⟩)) = ([0],s) from Prod.ext k.1 k.2] at o
    exact ⟨congrArg Prod.fst o,congrArg Prod.snd o⟩
  obtain ⟨x,hx,x'⟩ := mk (1,true) [true,false]
    (by change ∃ x ∈ List.zip _ _, _; decide +kernel)
  obtain ⟨y,hy,y'⟩ := mk (59,false) [true,true]
    (by change ∃ x ∈ List.zip _ _, _; decide +kernel)
  obtain ⟨w,hw,w'⟩ := mk (4,false) [false]
    (by change ∃ x ∈ List.zip _ _, _; decide +kernel)
  have link (a b : Vertices N) : Z.C.Adj (e a) (e b) ↔ Links (out ++ kept) a.val b.val :=
    (adj a b).symm.trans (edge_iff d n t.length)
  have xw : Z.C.Adj (e x) (e w) := (link x w).mpr (by
    rw [hx,hw]; change ∃ x ∈ _, _ ∨ _; decide +kernel)
  have wy : Z.C.Adj (e w) (e y) := (link w y).mpr (by
    rw [hw,hy]; change ∃ x ∈ _, _ ∨ _; decide +kernel)
  have no : ¬ Z.C.Adj (e x) (e y) := fun h => by
    have h := (link x y).mp h
    rw [hx,hy] at h
    revert h
    change ¬ ∃ x ∈ _, _ ∨ _
    decide +kernel
  have test := (ok [0] F put_at).1
  refine no (test.full (e x) ⟨_,x'⟩ (e y) ⟨_,y'⟩ fun S cl m => ?_)
  exact cl (Image.hit_down (b:=false) ⟨_,w'⟩) (Image.hit_down (b:=true) ⟨_,y'⟩) wy
    (cl (Image.hit_down (b:=false) ⟨_,x'⟩) (Image.hit_down (b:=false) ⟨_,w'⟩) xw m)

/-- Both inputs are proofs of LK* without Mix, and the cut that does not inspect the context has
a result that G8b does not have. That result fails the test of G6. -/
theorem shallow_apart : ∃ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (f : Frame Γ Δ Ω i j A)
    (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω), Target Γ ∧ Target Δ ∧ Target Ω ∧
      StrongAt X 0 ∧ StrongAt Y 0 ∧ JoinOK X ∧ JoinOK Y ∧
        Shallow f X Y Z ∧ ¬ JoinOK Z ∧ ¬ Reduce f X Y Z := by
  obtain ⟨X,Y,Z,t⟩ := trial (zs:=[[0],[1],[2],[3]]) (ws:=[[4]]) (A:=P) (B:=Q)
    (by constructor <;> simp [port]) (by constructor <;> simp [port])
    (by constructor <;> simp) rfl rfl left_sound right_sound step
  obtain ⟨f',red⟩ := t.step
  obtain ⟨r,hr⟩ := rebracket (Γ:=inside) (z₀:=[0]) (A:=P) (B:=P.dual) (C:=P) rfl
  obtain ⟨o,ho⟩ := rebracket (Γ:=below) (z₀:=[0]) (A:=P) (B:=P.dual) (C:=P) rfl
  have live {Λ : ASeq} (h : Λ [0] ≠ none) (z) : put [0] F Λ z ≠ none ↔ Λ z ≠ none := by
    by_cases e : z = [0]
    · subst e; exact iff_of_true (by rw [put_at]; simp) h
    · rw [put_off e]
  have aim {Λ : ASeq} (h : Λ [0] ≠ none) (a : Target Λ) : Target (put [0] F Λ) :=
    ⟨fun y z p q => a.inc y z ((live h y).mp p) ((live h z).mp q),
      a.fin.subset fun z m => (live h z).mp m⟩
  have hi : inside [0] ≠ none := by change some E ≠ none; simp
  have hb : below [0] ≠ none := by change some E ≠ none; simp
  have ha : across [0] = none := rfl
  have f : Frame (put [0] F inside) across (put [0] F below) port port (conj P Q) := by
    refine ⟨(put_off (by decide)).trans f'.first,f'.second,?_,?_,?_,?_⟩
    · intro z p q
      by_cases e : z = [0]
      · subst e; rw [put_at,put_at]
      · rw [put_off e,put_off e]; exact f'.left p ((live hi z).mp q)
    · intro z p q
      by_cases e : z = [0]
      · subst e; exact (q ha).elim
      · rw [put_off e]; exact f'.right p q
    · exact fun p q => f'.apart p ((live hi _).mp q)
    · intro z p
      exact (f'.cover ((live hb z).mp p)).imp (fun q => ⟨q.1,(live hi z).mpr q.2⟩) id
  have a₁ := aim hi t.first.target
  have c₁ := aim hb t.result.target
  have e₁ : Enumerates (put [0] F inside) [port,[0],[1],[2],[3]] :=
    ⟨t.first.enum.1,fun z => (t.first.enum.2 z).trans (live hi z).symm⟩
  have v₁ : View (r.push t.first.target X) [port,[0],[1],[2],[3]] (PQ 0 1 :: given) :=
    view_push r t.first.target hr t.first.view t.first.enum.1 rfl given_edges given_there given_back
  have s₁ : Compound.Sound (PQ 0 1 :: given) := given_sound
  have j₁ := v₁.join a₁.inc e₁ s₁
  have k₁ : Check (r.push t.first.target X) _ _ := ⟨a₁,e₁,v₁,s₁,Compound.images a₁ j₁⟩
  have j₂ := t.second.view.join t.second.target.inc t.second.enum t.second.sound
  have bad := result_fails (r:=o) (c:=t.result.target) t.result.view ho (iso_refl _)
  refine ⟨_,_,_,port,port,_,f,r.push t.first.target X,Y,o.push t.result.target Z,a₁,
    t.second.target,c₁,?_,?_,j₁,j₂,?_,bad,fun k => bad (k.sound c₁.inc j₁ j₂)⟩
  · refine (k₁.mixes (by simp [Compound.AllLive,given,PQ,pn,qn,neg,Cell.val]) 0).mpr ?_
    decide +kernel
  · refine (t.second.mixes (by simp [Compound.AllLive,source,Compound.par,Cell.val]) 0).mpr ?_
    decide +kernel
  · refine ⟨_,_,_,r,.refl _,o,t.first.target,t.second.target,t.result.target,f',X,Y,Z,?_,
      ⟨rfl,fun _ _ => rfl⟩,⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩,iso_refl _,Refine.refl_push _ _,red,iso_refl _⟩
    · refine ⟨(put_off (by decide)).symm,fun s e => ?_⟩
      have h := hr s
      rw [show move [0] (loc s) = loc s from ite_eq_right (by
        change s.z ≠ _; rw [e]; decide)] at h
      exact congrArg Prod.snd h
    · exact fun p => f'.left p.1 ((live hi _).mp p.2)
    · exact fun p => f.left p.1 p.2
    · intro u p
      obtain ⟨u',e,_⟩ := leaf_site ((leaf_congr (l:=loc u)
        (f'.left p.1 ((live hi _).mp p.2))).mp (loc_leaf u))
      exact ⟨u',e,by rw [ho,hr,e]⟩
    · exact fun p => f'.right p.1 p.2
    · exact fun p => f.right p.1 p.2
    · intro u p
      obtain ⟨u',e,_⟩ := leaf_site ((leaf_congr (l:=loc u) (f'.right p.1 p.2)).mp (loc_leaf u))
      refine ⟨u',e,?_⟩
      rw [ho,show move [0] (loc u) = loc u from ite_eq_right (by
        change u.z ≠ _; intro h; exact p.2 (h ▸ ha))]
      exact e.symm

/-- The conjecture of G8j fails. -/
theorem conjecture_false : ¬ ∀ (Γ Δ Ω : ASeq) (i j : Addr) (A : Formula) (f : Frame Γ Δ Ω i j A)
    (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω), Target Γ → Target Δ → Target Ω →
      JoinOK X → JoinOK Y → (Shallow f X Y Z ↔ Reduce f X Y Z) := by
  intro h
  obtain ⟨Γ,Δ,Ω,i,j,A,f,X,Y,Z,a,b,c,_,_,x,y,s,_,n⟩ := shallow_apart
  exact n ((h Γ Δ Ω i j A f X Y Z a b c x y).mp s)

end PWS.LKStar.Opaque.Shift
