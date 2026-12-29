import ProofsWithoutSyntax.LKStarWSlots

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : WPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

@[instance_reducible] def WPT.fintype : (t : WPT) → Fintype t.Wire
  | .ax .. => inferInstanceAs (Fintype Unit)
  | .wk _ _ t | .un _ _ t => t.fintype
  | .and _ p q | .mix p q =>
    letI := p.fintype
    letI := q.fintype
    inferInstanceAs (Fintype (p.Wire ⊕ q.Wire))

attribute [instance] WPT.fintype

lemma rename_graph (j : ι → κ) (r : URule) (x : Addr) (N : Drawing ι) :
    (r.graph x N).map (Graph.rename j) = r.graph x (fun z => (N z).map (Graph.rename j)) := by
  have m (a b : Graph ι) : (merge a b).rename j = merge (a.rename j) (b.rename j) := by
    simp [merge,Graph.rename]
  have e : (empty : Graph ι).rename j = empty := by simp [Graph.rename,empty]
  cases r with
  | or₀ B => cases h : N (0 :: x) <;> simp [URule.graph,h,rename_fork,e]
  | or₁ A => cases h : N (1 :: x) <;> simp [URule.graph,h,rename_fork,e]
  | or₂ => cases h : N (0 :: x) <;> cases l : N (1 :: x) <;> simp [URule.graph,h,l,rename_fork]
  | ctr => cases h : N (2 :: x) <;> cases l : N (3 :: x) <;> simp [URule.graph,h,l,m]

lemma rename_andV (j : ι → κ) (x : Addr) (L R : Drawing ι) :
    (andV (fork true) x L R).map (Graph.rename j) =
      andV (fork true) x (fun z => (L z).map (Graph.rename j)) (fun z => (R z).map (Graph.rename j)) := by
  cases h : L (0 :: x) <;> cases l : R (1 :: x) <;> simp [andV,h,l,rename_fork]

theorem lax_comp (t : WPT) (f : t.Wire → ι) (g : ι → κ) (z : Addr) :
    lax t (g ∘ f) z = (lax t f z).map (Graph.rename g) := by
  induction t generalizing z with
  | ax p q a =>
    simp only [lax, map_axOp]
    rfl
  | un r x t ih =>
    have h : (fun z => lax t (g ∘ f) z) = fun z => (lax t f z).map (Graph.rename g) :=
      funext (ih f)
    simp only [lax, map_unOp, rename_graph]
    simp only [← h]
    rfl
  | and x t₁ t₂ ih₁ ih₂ =>
    have e₁ : lax t₁ ((g ∘ f) ∘ Sum.inl) =
        fun z => (lax t₁ (f ∘ Sum.inl) z).map (Graph.rename g) := funext (ih₁ (f ∘ Sum.inl))
    have e₂ : lax t₂ ((g ∘ f) ∘ Sum.inr) =
        fun z => (lax t₂ (f ∘ Sum.inr) z).map (Graph.rename g) := funext (ih₂ (f ∘ Sum.inr))
    simp only [lax, e₁, e₂, map_andOp, rename_andV]
  | mix t₁ t₂ ih₁ ih₂ =>
    have e₁ : lax t₁ ((g ∘ f) ∘ Sum.inl) =
        fun z => (lax t₁ (f ∘ Sum.inl) z).map (Graph.rename g) := funext (ih₁ (f ∘ Sum.inl))
    have e₂ : lax t₂ ((g ∘ f) ∘ Sum.inr) =
        fun z => (lax t₂ (f ∘ Sum.inr) z).map (Graph.rename g) := funext (ih₂ (f ∘ Sum.inr))
    simp only [lax, e₁, e₂, map_mixOp]

  | wk x A t ih =>
    by_cases n : z = x
    · simp [lax,addRoot,n,Graph.rename,empty]
    simp only [lax,addRoot,ite_eq_right n]
    exact ih f z

def Edge (N : Drawing ι) (u v : Token ι) : Prop := ∃ z g, N z = some g ∧ g.Linked u v

variable {u v : Token ι}

lemma edge_slot (h : t.WF) :
    Edge (lax t f) u v ↔ ∃ z A g, At t f z A g ∧ g.Linked u v := by
  constructor
  · rintro ⟨z,g,e,a⟩
    have n : t.concl z ≠ none := fun b => absurd ((lax_none (f:=f) h).mpr b) (by simp [e])
    obtain ⟨A,k,b⟩ := slot_of h f n
    exact ⟨z,A,g,⟨b.1,e⟩,a⟩
  · rintro ⟨z,A,g,e,a⟩; exact ⟨z,g,e.2,a⟩

lemma edge_wk (h : WGood (.wk x A t)) :
    Edge (lax (.wk x A t) f) u v ↔ Edge (lax t f) u v := by
  refine (edge_slot (t:=.wk x A t) (f:=f) h.1).trans ?_
  rw [edge_slot h.1.1]
  simp only [wk_slot h]
  constructor
  · rintro ⟨z,B,g,(⟨_,_,rfl⟩|a),b⟩
    · simp [Linked,empty] at b
    exact ⟨z,B,g,a,b⟩
  · rintro ⟨z,B,g,a,b⟩; exact ⟨z,B,g,.inr a,b⟩

lemma edge_mix {i : (WPT.mix p q).Wire → ι} (h : WGood (.mix p q)) :
    Edge (lax (.mix p q) i) u v ↔
      Edge (lax p (i ∘ Sum.inl)) u v ∨ Edge (lax q (i ∘ Sum.inr)) u v := by
  rw [edge_slot h.1, edge_slot h.1.1, edge_slot h.1.2.1]
  simp only [mix_slot h,or_and_right,exists_or]

lemma edge_un (h : WGood (.un r x t)) :
    Edge (lax (.un r x t) f) u v ↔ Edge (lax t f) u v := by
  have m : (∃ g, r.graph x (lax t f) = some g ∧ g.Linked u v) ↔
      ∃ y ∈ Inputs r x, ∃ g, lax t f y = some g ∧ g.Linked u v := by
    cases r with
    | or₀ B =>
      obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
      simp [URule.graph,Inputs,URule.digits,a.2,linked_fork,show ¬(empty : Graph ι).Linked u v by simp [Linked,empty]]
    | or₁ A =>
      obtain ⟨_,_,a⟩ := input_slot h f 1 (by simp [URule.digits])
      simp [URule.graph,Inputs,URule.digits,a.2,linked_fork,show ¬(empty : Graph ι).Linked u v by simp [Linked,empty]]
    | or₂ =>
      obtain ⟨_,_,a⟩ := input_slot h f 0 (by simp [URule.digits])
      obtain ⟨_,_,b⟩ := input_slot h f 1 (by simp [URule.digits])
      simp [URule.graph,Inputs,URule.digits,a.2,b.2,linked_fork,or_and_right,exists_or]
    | ctr =>
      obtain ⟨_,_,_,a,b,_⟩ := split_ctr h f
      simp [URule.graph,Inputs,URule.digits,a.2,b.2,linked_merge,or_and_right,exists_or]
  constructor
  · rintro ⟨z,g,e,a⟩
    by_cases n : z = x
    · subst z
      obtain ⟨y,_,k,b,c⟩ := m.mp ⟨g,by simpa [lax] using e,a⟩
      exact ⟨y,k,b,c⟩
    by_cases l : z ∈ Inputs r x
    · simp [lax,unOp_input _ _ l] at e
    exact ⟨z,g,by simpa [lax,unOp_of_ne _ _ n l] using e,a⟩
  · rintro ⟨z,g,e,a⟩
    by_cases l : z ∈ Inputs r x
    · obtain ⟨k,b,c⟩ := m.mpr ⟨z,l,g,e,a⟩
      exact ⟨x,k,by simp [lax,b],c⟩
    have n : z ≠ x := by rintro rfl; rw [(lax_none h.1.1).mpr h.1.2.2] at e; contradiction
    exact ⟨z,g,by simp [lax,unOp_of_ne _ _ n l,e],a⟩

def Cross (s t : Multiset (Token ι)) (u v : Token ι) :=
  (u ∈ s ∧ v ∈ t) ∨ (v ∈ s ∧ u ∈ t)

lemma edge_and {i : (WPT.and x p q).Wire → ι} (h : WGood (.and x p q)) :
    Edge (lax (.and x p q) i) u v ↔ Edge (lax p (i ∘ Sum.inl)) u v ∨
      Edge (lax q (i ∘ Sum.inr)) u v ∨
      Cross (endsAt (lax p (i ∘ Sum.inl)) (0::x)) (endsAt (lax q (i ∘ Sum.inr)) (1::x)) u v := by
  obtain ⟨_,g,a⟩ := slot_of h.and.1.1 (i ∘ Sum.inl) h.1.2.2.1
  obtain ⟨_,k,b⟩ := slot_of h.and.2.1 (i ∘ Sum.inr) h.1.2.2.2.1
  have c := and_main (i:=i) a b
  rw [edge_slot h.1,edge_slot h.1.1,edge_slot h.1.2.1,
    endsAt_of_some a.2,endsAt_of_some b.2]
  have main : (fork true g k).Linked u v ↔ g.Linked u v ∨ k.Linked u v ∨
      Cross g.support k.support u v := by simp [linked_fork,Cross]
  constructor
  · rintro ⟨z,A,m,d,e⟩
    by_cases n : z = x
    · subst z
      obtain ⟨_,rfl⟩ := d.unique c
      rcases main.mp e with l|l|l
      · exact .inl ⟨_,_,_,a,l⟩
      · exact .inr (.inl ⟨_,_,_,b,l⟩)
      exact .inr (.inr l)
    rcases (and_side h n).mp d with l|l
    · exact .inl ⟨_,_,_,l.1,e⟩
    exact .inr (.inl ⟨_,_,_,l.1,e⟩)
  · rintro (⟨z,A,m,d,e⟩|⟨z,A,m,d,e⟩|l)
    · have n : z ≠ x := by rintro rfl; exact d.live h.1.2.2.2.2.1
      by_cases nz : z = 0 :: x
      · subst z
        obtain ⟨_,rfl⟩ := d.unique a
        exact ⟨_,_,_,c,main.mpr (.inl e)⟩
      exact ⟨_,_,_,(and_side h n).mpr (.inl ⟨d,nz⟩),e⟩
    · have n : z ≠ x := by rintro rfl; exact d.live h.1.2.2.2.2.2.1
      by_cases nz : z = 1 :: x
      · subst z
        obtain ⟨_,rfl⟩ := d.unique b
        exact ⟨_,_,_,c,main.mpr (.inr (.inl e))⟩
      exact ⟨_,_,_,(and_side h n).mpr (.inr ⟨d,nz⟩),e⟩
    exact ⟨_,_,_,c,main.mpr (.inr (.inr l))⟩

lemma edge_map {j : ι → κ} {a b : Token κ} :
    Edge (lax t (j ∘ f)) a b ↔ ∃ u v, Edge (lax t f) u v ∧
      Prod.map j id u = a ∧ Prod.map j id v = b := by
  simp only [Edge,lax_comp,Option.map_eq_some_iff]
  constructor
  · rintro ⟨z,_,⟨g,h,rfl⟩,(l|l)⟩
    · obtain ⟨⟨u,v⟩,e,c⟩ := Multiset.mem_map.mp l
      exact ⟨u,v,⟨z,g,h,.inl e⟩,Prod.mk.inj c⟩
    · obtain ⟨⟨v,u⟩,e,c⟩ := Multiset.mem_map.mp l
      exact ⟨u,v,⟨z,g,h,.inr e⟩,(Prod.mk.inj c).symm⟩
  · rintro ⟨u,v,⟨z,g,h,(e|e)⟩,rfl,rfl⟩
    · exact ⟨z,_,⟨_,h,rfl⟩,.inl (Multiset.mem_map.mpr ⟨_,e,rfl⟩)⟩
    exact ⟨z,_,⟨_,h,rfl⟩,.inr (Multiset.mem_map.mpr ⟨_,e,rfl⟩)⟩

lemma ends_map (j : ι → κ) (f : t.Wire → ι) (z : Addr) :
    endsAt (lax t (j ∘ f)) z = (endsAt (lax t f) z).map (Prod.map j id) := by
  unfold endsAt
  rw [lax_comp]
  cases lax t f z <;> simp [Graph.rename,support,Prod.map]

lemma root_portion {G : SimpleGraph (Token t.Wire)} (h : WGood t)
    (ad : ∀ a b, G.Adj a b ↔ Edge (Ilax t) a b) (z : Addr) :
    IsPortion G {a | a ∈ endsAt (Ilax t) z} := by
  intro a b m e
  obtain ⟨y,A,g,d,l⟩ := (edge_slot h.1).mp ((ad _ _).mp e)
  have h₁ := (typed_I h d).linked l
  rw [← endsAt_of_some d.2] at h₁
  by_cases n : z = y
  · subst z; exact h₁.2
  exact ((Multiset.disjoint_left.mp ((distinct_lax h.1 Function.injective_id).disj _ _ n)) m h₁.1).elim

abbrev NiceGraph {V : Type} (C : SimpleGraph V) (c : Setoid V) :=
  IsCograph C ∧ IsColouring C c ∧ IsNice C c

/-- Transport the hypotheses of Hughes's fusion lemma along a relabelling. -/
lemma nice_reindex {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {c : Setoid V} {d : Setoid W} (e : V ≃ W)
    (adj : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
    (col : ∀ x y, c.r x y ↔ d.r (e x) (e y))
    (h : NiceGraph G c) : NiceGraph H d := by
  have cls (x : V) : colourClass d (e x) = e '' colourClass c x := by
    ext w
    obtain ⟨y, rfl⟩ := e.surjective w
    simp only [Set.mem_image, e.injective.eq_iff, exists_eq_right]
    exact (col x y).symm
  have card (x : V) : (colourClass d (e x)).ncard = (colourClass c x).ncard := by
    rw [cls, Set.ncard_image_of_injective _ e.injective]
  obtain ⟨hG, hc, hsize, hn⟩ := h
  obtain ⟨⟨v⟩, free⟩ := isCograph_iff.mp hG
  refine ⟨isCograph_iff.mpr ⟨⟨e v⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro a b x y
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simpa only [IsP4, ← adj] using free a b x y
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact fun hxy a => hc ((col x y).mpr hxy) ((adj x y).mpr a)
  · intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    exact (card x).le.trans (hsize x)
  · rintro U hU ⟨⟨u, hu⟩, hm⟩
    obtain ⟨u, rfl⟩ := e.surjective u
    apply hn (e ⁻¹' U)
    · intro x hx
      obtain ⟨sz, sub⟩ := hU (e x) hx
      exact ⟨(card x).symm.trans sz, fun y hy => sub ((col x y).mp hy)⟩
    · refine ⟨⟨u, hu⟩, fun x hx => ?_⟩
      obtain ⟨y, ⟨hy, he⟩, uniq⟩ := hm (e x) hx
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨y, ⟨hy, (adj x y).mpr he⟩, fun z hz =>
        e.injective (uniq (e z) ⟨hz.1, (adj x z).mp hz.2⟩)⟩

def Coloured (N : Drawing ι) : Prop :=
  ∃ G : SimpleGraph (Token ι), (∀ u v, G.Adj u v ↔ Edge N u v) ∧ NiceGraph G (wireColour ι)

lemma coloured_of {M N : Drawing ι} (a : Coloured M) (e : ∀ u v, Edge N u v ↔ Edge M u v) :
    Coloured N := by
  obtain ⟨G,d,c⟩ := a
  exact ⟨G,fun u v => (d u v).trans (e u v).symm,c⟩

lemma coloured_binary {N : Drawing (p.Wire ⊕ q.Wire)}
    {s : Multiset (Token p.Wire)} {t : Multiset (Token q.Wire)}
    {G : SimpleGraph (Token p.Wire)} {H : SimpleGraph (Token q.Wire)}
    (ap : ∀ a b, G.Adj a b ↔ Edge (Ilax p) a b)
    (aq : ∀ a b, H.Adj a b ↔ Edge (Ilax q) a b)
    (hs : IsPortion G {x | x ∈ s}) (ht : IsPortion H {x | x ∈ t})
    (hp : NiceGraph G (wireColour p.Wire)) (hq : NiceGraph H (wireColour q.Wire))
    (hc : ∀ a b, Edge N a b ↔ Edge (lax p (Sum.inl ∘ id)) a b ∨
       Edge (lax q (Sum.inr ∘ id)) a b ∨
       Cross (s.map (Prod.map Sum.inl id)) (t.map (Prod.map Sum.inr id)) a b) :
    Coloured N := by
  let e := (Equiv.sumProdDistrib p.Wire q.Wire Bool).symm
  let F := fusion G H {x | x ∈ s} {x | x ∈ t}
  let D : SimpleGraph (Token (p.Wire ⊕ q.Wire)) :=
    ⟨fun a b => F.Adj (e.symm a) (e.symm b),⟨fun _ _ h => h.symm⟩,⟨fun _ => F.irrefl⟩⟩
  have ad (a b) : F.Adj a b ↔ D.Adj (e a) (e b) := by
    change _ ↔ F.Adj (e.symm (e a)) (e.symm (e b))
    simp
  have h := fusion_nice_cograph hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2 hs ht
  refine ⟨D,?_,nice_reindex e ad ?_ h⟩
  · intro a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    rw [← ad,hc,edge_map,edge_map]
    have el (u) : e (.inl u) = Prod.map Sum.inl id u := rfl
    have er (v) : e (.inr v) = Prod.map Sum.inr id v := rfl
    rcases a with ⟨x,i⟩|⟨x,i⟩ <;> rcases b with ⟨y,j⟩|⟨y,j⟩ <;>
      simp [F,ap,aq,Ilax,el,er,Cross,Multiset.mem_map,Prod.map,Prod.exists] <;>
      cases i <;> cases j <;> simp
  · rintro (⟨x,i⟩|⟨x,i⟩) (⟨y,j⟩|⟨y,j⟩)
    · exact ⟨congrArg Sum.inl,Sum.inl.inj⟩
    · exact iff_of_false id (by intro h; cases h)
    · exact iff_of_false id (by intro h; cases h)
    · exact ⟨congrArg Sum.inr,Sum.inr.inj⟩

/-- Every lax source is a nicely coloured cograph. -/
theorem coloured_lax (h : WGood t) : Coloured (Ilax t) := by
  induction t with
  | ax p q a =>
    refine ⟨⊥,?_,isCograph_iff.mpr ⟨⟨((), false)⟩, p4Free_bot⟩,
      fun _ _ _ e => (SimpleGraph.bot_adj _ _).mp e, isNice_bot ?_⟩
    · intro u v
      simp only [SimpleGraph.bot_adj,false_iff,Edge]
      rintro ⟨z,g,b,c⟩
      simp only [Ilax,lax,axOp] at b
      split_ifs at b <;> cases b <;> simp [Linked,point] at c
    intro w
    rw [wire_class, Set.ncard_pair (by simp)]
  | un r x t ih => exact coloured_of (ih h.un) (fun _ _ => edge_un h)
  | wk x A t ih => exact coloured_of (ih h.wk) (fun _ _ => edge_wk h)
  | mix p q ip iq =>
    obtain ⟨G,ap,hp⟩ := ip h.mix.1
    obtain ⟨H,aq,hq⟩ := iq h.mix.2
    refine coloured_binary (s:=0) (t:=0) ap aq ?_ ?_ hp hq ?_
    · exact fun _ _ m => (Multiset.notMem_zero _ m).elim
    · exact fun _ _ m => (Multiset.notMem_zero _ m).elim
    intro u v
    simp only [Cross,Multiset.map_zero,Multiset.notMem_zero,false_and,or_false]
    exact edge_mix h
  | and x p q ip iq =>
    obtain ⟨G,ap,hp⟩ := ip h.and.1
    obtain ⟨H,aq,hq⟩ := iq h.and.2
    refine coloured_binary ap aq (root_portion h.and.1 ap (0::x))
      (root_portion h.and.2 aq (1::x)) hp hq ?_
    intro u v
    simp only [Ilax,← ends_map]
    exact edge_and h

/-- The addressed disjoint union of formula graphs, including every weakened formula. -/
structure Site (Γ : ASeq) where
  z : Addr
  A : Formula
  live : Γ z = some A
  v : (FG A).V

def Site.label (a : Site Γ) : Atom ℕ := (FG a.A).label a.v
def Site.path (a : Site Γ) : Path := fmPath a.A a.v

inductive Neighbour (Γ : ASeq) : Site Γ → Site Γ → Prop where
  | here {z : Addr} {A : Formula} (h : Γ z = some A) {a b : (FG A).V} (e : (FG A).G.Adj a b) :
    Neighbour Γ ⟨z,A,h,a⟩ ⟨z,A,h,b⟩

def target (Γ : ASeq) : SimpleGraph (Site Γ) where
  Adj := Neighbour Γ
  symm := ⟨by rintro _ _ ⟨h,e⟩; exact .here h e.symm⟩
  loopless := ⟨by rintro _ h; cases h with | here _ e => exact (FG _).G.irrefl e⟩

lemma target_here {h : Γ z = some A} {a b : (FG A).V} :
    (target Γ).Adj ⟨z,A,h,a⟩ ⟨z,A,h,b⟩ ↔ (FG A).G.Adj a b := by
  constructor
  · intro n; cases n with | here _ e => exact e
  exact Neighbour.here h

lemma Site.unique {a b : Site Γ} (hz : a.z = b.z) (hs : a.path = b.path) : a = b := by
  obtain ⟨x,A,h,u⟩ := a
  obtain ⟨y,B,k,v⟩ := b
  change x = y at hz
  subst y
  obtain rfl := Option.some.inj (h.symm.trans k)
  obtain rfl := fmPath_injective A hs
  rfl
