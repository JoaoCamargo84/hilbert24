import ProofsWithoutSyntax.LKStarUnitEStepwiseAround
import ProofsWithoutSyntax.LKStarUnitEStepwiseFresh
import ProofsWithoutSyntax.LKStarUnitEElementaryNaming

/-! # Fresh names

The internal coordinates of a panel are private to each leaf. The
relation does not depend on them. An injective renaming may be chosen
at every leaf independently, also in the middle of a deletion. The box
of a literal edge may be drawn anew at any moment. At the outer level
the components may be replaced by isomorphic ones over the fixed
targets, and the vertices of a drawing may have any names. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing Drop Plain)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch Fresh SimpleRow Reads Batch Box Represents Named)
open PWS.LKStar.Units.Structural.CutTree (State Diagram Node Same)
open PWS.LKStar.Units.Structural.Gentzen.Schedule (Models Scene)

/-! ## Pruning -/

section
variable {ι κ : Type} {f : ι → κ} {K : Set ι} {K' : Set κ} {A : Formula} {x y z : Cell ι}
  {l m d e k p : Row ι}

/-- The second set of wires has the first as its trace. -/
def Pulls (f : ι → κ) (K : Set ι) (K' : Set κ) := ∀ i, f i ∈ K' ↔ i ∈ K

lemma touches_rename (h : Pulls f K K') (g : Graph ι) :
    touches K' (g.rename f) ↔ touches K g := by
  have c {J : Type} {L : Set J} {g : Graph J} : touches L g ↔ ∃ u ∈ g.support, u.1 ∈ L :=
    exists_congr fun _ => keep_token
  rw [c,c,support_rename]
  constructor
  · rintro ⟨w,m,k⟩
    obtain ⟨u,n,e⟩ := Multiset.mem_map.mp m
    subst e
    exact ⟨u,n,(h _).mp k⟩
  · rintro ⟨u,m,k⟩
    exact ⟨_,Multiset.mem_map_of_mem _ m,(h _).mpr k⟩

lemma demands_rename (f : ι → κ) (A : Formula) (s : Tree ι A) (p : Graph κ × Graph κ) :
    p ∈ demands A (Tree.rename f A s) ↔
      ∃ q ∈ demands A s, p = (q.1.rename f,q.2.rename f) := by
  induction A with
  | bot => exact s.elim
  | lit | top => simp [demands]
  | conj A B i j =>
    change (∃ t ∈ (Expansion.map _ s).terms,_) ↔ ∃ q, (∃ t ∈ s.terms,_) ∧ _
    simp only [Expansion.map,Multiset.mem_map]
    constructor
    · rintro ⟨_,⟨t,m,rfl⟩,rfl|a|a⟩
      · exact ⟨_,⟨t,m,.inl rfl⟩,by simp only [Prod.map,extract_rename]⟩
      · obtain ⟨q,a,e⟩ := (i _).mp a
        exact ⟨q,⟨t,m,.inr (.inl a)⟩,e⟩
      · obtain ⟨q,a,e⟩ := (j _).mp a
        exact ⟨q,⟨t,m,.inr (.inr a)⟩,e⟩
    · rintro ⟨q,⟨t,m,rfl|a|a⟩,rfl⟩
      · exact ⟨_,⟨t,m,rfl⟩,.inl (by simp only [Prod.map,extract_rename])⟩
      · exact ⟨_,⟨t,m,rfl⟩,.inr (.inl ((i _).mpr ⟨q,a,rfl⟩))⟩
      · exact ⟨_,⟨t,m,rfl⟩,.inr (.inr ((j _).mpr ⟨q,a,rfl⟩))⟩
  | disj A B i j =>
    cases s with
    | left a => exact i a
    | right b => exact j b
    | both a b =>
      change p ∈ demands A _ ∪ demands B _ ↔ ∃ q ∈ demands A _ ∪ demands B _, _
      simp only [Set.mem_union,i,j]
      constructor
      · rintro (⟨q,a,e⟩|⟨q,a,e⟩)
        · exact ⟨q,.inl a,e⟩
        · exact ⟨q,.inr a,e⟩
      · rintro ⟨q,a|a,e⟩
        · exact .inl ⟨q,a,e⟩
        · exact .inr ⟨q,a,e⟩

lemma balanced_rename (h : Pulls f K K') (x : Cell ι) :
    Balanced K' (x.rename f) ↔ Balanced K x := by
  cases x with
  | gap => exact iff_of_true (fun _ m => m.elim) (fun _ m => m.elim)
  | hit a =>
    constructor
    · intro b p m
      have := b _ ((demands_rename f a.1 a.2 _).mpr ⟨p,m,rfl⟩)
      rwa [touches_rename h,touches_rename h] at this
    · intro b p m
      obtain ⟨q,o,rfl⟩ := (demands_rename f a.1 a.2 _).mp m
      rw [touches_rename h,touches_rename h]
      exact b q o

lemma away_rename (h : Pulls f K K') (x : Cell ι) (l : Row ι) :
    ClosedAway (x.rename f) (tag f l) K' ↔ ClosedAway x l K := by
  rw [ClosedAway,ClosedAway,rename_draw,touches_rename h]
  simp only [tag,List.forall_mem_map,balanced_rename h]

/-- The greatest balanced subset is natural in the names of wires. -/
theorem survivor_rename (i : Function.Injective f) (x : Cell ι) (l : Row ι) :
    Pulls f (survivor x l) (survivor (x.rename f) (tag f l)) := by
  intro j
  constructor
  · rintro ⟨K,h,m⟩
    exact ⟨f ⁻¹' K,(away_rename (f:=f) (K:=f ⁻¹' K) (fun _ => Iff.rfl) x l).mp h,m⟩
  · rintro ⟨K,h,m⟩
    exact ⟨f '' K,(away_rename (fun _ => i.mem_set_image) x l).mpr h,_,m,rfl⟩

lemma slice_rename (h : Pulls f K K') (s : Slice K x y) :
    Slice K' (x.rename f) (y.rename f) := by
  induction s with
  | gap A => exact .gap A
  | lit a b i =>
    have := Slice.lit (K:=K') a b (f i)
    simp only [h i] at this
    split_ifs with c
    · rw [ite_eq_left c] at this; exact this
    · rw [ite_eq_right c] at this; exact this
  | one i =>
    have := Slice.one (K:=K') (f i)
    simp only [h i] at this
    split_ifs with c
    · rw [ite_eq_left c] at this; exact this
    · rw [ite_eq_right c] at this; exact this
  | par _ _ i j => rw [tag_par,tag_par]; exact .par i j
  | tensor _ _ i j => exact .tensor i j
  | drop _ _ i j => exact .drop i j
  | plus a b _ _ i j => exact .plus (tag_add f a) (tag_add f b) i j

lemma slices_rename (h : Pulls f K K') (s : Slices K l m) :
    Slices K' (tag f l) (tag f m) := by
  induction s with
  | nil => exact .nil
  | cons a _ i => exact .cons (slice_rename h a) i

lemma prune_rename (i : Function.Injective f) (h : Prune x l m) :
    Prune (x.rename f) (tag f l) (tag f m) := slices_rename (survivor_rename i x l) h

lemma fold_rename (f : ι → κ) (h : Fold d e k) : Fold (tag f d) (tag f e) (tag f k) := by
  induction h with
  | nil => exact .nil
  | cons a _ i => exact .cons (tag_add f a) i

lemma spin_rename (i : Function.Injective f) (h : Spin x l y m z p) :
    Spin (x.rename f) (tag f l) (y.rename f) (tag f m) (z.rename f) (tag f p) := by
  cases h with
  | join a b => rw [tag_app]; exact .join (a.rename f) (b.rename f) _ _
  | @left y _ _ _ A h =>
    rw [tag_app]
    have := Spin.left (l:=tag f l) A (prune_rename i h)
    rwa [ty_rename] at this
  | @right x _ _ _ B h =>
    rw [tag_app]
    have := Spin.right (m:=tag f m) B (prune_rename i h)
    rwa [ty_rename] at this

end

variable {f : ℕ → ℕ} {x y z : Slot} {l m d e p k : Rows} {c : Ctl} {a b : Panel}
  {U V : Mask} {w α β : Marks} {A : Formula}

/-! ## Panels -/

/-- Rename the colours of marked rows. -/
def marks (f : ℕ → ℕ) (w : Marks) : Marks := w.map fun t => (t.1.rename f,t.2)

@[simp] lemma marks_input (f : ℕ → ℕ) (w : Marks) : input (marks f w) = tag f (input w) := by
  simp [marks,input,tag,Function.comp_def]

@[simp] lemma marks_pattern (f : ℕ → ℕ) (w : Marks) : pattern (marks f w) = pattern w := by
  simp [marks,pattern,Function.comp_def]

@[simp] lemma marks_stay (f : ℕ → ℕ) (w : Marks) : stay (marks f w) = tag f (stay w) := by
  induction w with
  | nil => rfl
  | cons t w i =>
    rcases t with ⟨x,_|_⟩
    · exact congrArg (List.cons _) i
    · exact i

lemma marks_act (s : Shuffle) (f : ℕ → ℕ) (w : Marks) :
    marks f (s.act w) = s.act (marks f w) := s.map _ _

@[simp] lemma look_tag (f : ℕ → ℕ) (l : Rows) : look (tag f l) = look l := by
  simp [look,tag,Function.comp_def]

/-- One renaming of a whole bookkeeping panel. The names of deleted
wires are renamed with the wires. -/
def recolour (f : ℕ → ℕ) : Panel → Panel
  | .val l d => .val (tag f l) (tag f d)
  | .zip p l m => .zip (tag f p) (tag f l) (tag f m)
  | .joint x l y m => .joint (x.rename f) (tag f l) (y.rename f) (tag f m)
  | .loss x l K => .loss (x.rename f) (tag f l) (f '' Kᶜ)ᶜ
  | .one (.push x) a => .one (.push (x.rename f)) (recolour f a)
  | .one (.again c) a => .one (.again (tag f c)) (recolour f a)
  | .one (.dropL A m B) a => .one (.dropL A (tag f m) B) (recolour f a)
  | .one (.dropR A B m) a => .one (.dropR A B (tag f m)) (recolour f a)
  | .one o a => .one o (recolour f a)
  | a => a

lemma simple_tag (i : Function.Injective f) (h : SimpleRow l) : SimpleRow (tag f l) := by
  intro y m
  obtain ⟨u,o,rfl⟩ := List.mem_map.mp m
  rw [rename_draw,support_rename]
  exact (h u o).map (i.prodMap Function.injective_id)

lemma fresh_tag (i : Function.Injective f) (h : Fresh l) : Fresh (tag f l) := by
  rw [Fresh,ends_tag]
  exact h.map (i.prodMap Function.injective_id)

theorem book_recolour (i : Function.Injective f) (h : Book a) : Book (recolour f a) := by
  induction a with
  | val | zip => trivial
  | joint => exact ⟨simple_tag i h.1,simple_tag i h.2⟩
  | loss x l K =>
    refine ⟨simple_tag i h.1,?_,?_⟩
    · rw [compl_compl]; exact h.2.1.image f
    · rintro _ m ⟨j,o,rfl⟩
      exact o (h.2.2 ((survivor_rename i x l j).mp m))
  | one o a j =>
    cases o with
    | push | again | dropL | dropR | weave => exact ⟨trivial,j h.2⟩
    | _ => exact h.1.elim
  | _ => exact h.elim

/-- The value of a bookkeeping panel is renamed with it. -/
theorem reads_recolour (i : Function.Injective f) (h : Book a) (r : Reads a p k) :
    Reads (recolour f a) (tag f p) (tag f k) := by
  induction a generalizing p k with
  | val => obtain ⟨rfl,rfl⟩ := r; exact ⟨rfl,rfl⟩
  | zip => obtain ⟨rfl,t⟩ := r; exact ⟨rfl,fold_rename f t⟩
  | joint => obtain ⟨z,rfl,t⟩ := r; exact ⟨_,rfl,spin_rename i t⟩
  | loss => obtain ⟨rfl,t⟩ := r; exact ⟨rfl,fun _ => prune_rename i (t h.2.2)⟩
  | one o a j =>
    obtain ⟨l,d,r,t⟩ := r
    cases o with
    | push => obtain ⟨rfl,rfl⟩ := t; exact ⟨_,_,j h.2 r,rfl,rfl⟩
    | again => obtain ⟨rfl,t⟩ := t; exact ⟨_,_,j h.2 r,rfl,fold_rename f t⟩
    | dropL =>
      obtain ⟨rfl,rfl,rfl⟩ := t
      exact ⟨_,_,j h.2 r,rfl,rfl,tag_app ..⟩
    | dropR =>
      obtain ⟨rfl,rfl,rfl⟩ := t
      exact ⟨_,_,j h.2 r,rfl,rfl,tag_app ..⟩
    | weave =>
      obtain ⟨z,a,b,c,g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,t⟩ := t
      refine ⟨_,_,j h.2 r,z.rename f,tag f a,tag f b,tag f c,tag f g,rfl,?_,
        ctx_tag ..,ctx_tag ..,ctx_tag ..,ctx_tag ..,?_,fold_rename f t⟩
      · simp only [tag_app]
      · simp only [tag_cons,tag_app]
    | _ => exact h.1.elim
  | _ => exact h.elim

/-! ## One renaming for every leaf -/

/-- Two panels that differ by injective renamings. Every operand and
every finished component has its own renaming. -/
inductive Alpha : Panel → Panel → Prop
  | book {f : ℕ → ℕ} {a : Panel} : Function.Injective f → Book a → Alpha a (recolour f a)
  | cut {f g : ℕ → ℕ} {n : ℕ} {x y : Slot} {l m : Rows} : Function.Injective f →
      Function.Injective g →
      Alpha (.cut n x l y m) (.cut n (x.rename f) (tag f l) (y.rename g) (tag g m))
  | send {f g : ℕ → ℕ} {n : ℕ} {A : Formula} {z : Slot} {k : Rows} {w : Marks} :
      Function.Injective f → Function.Injective g →
      Alpha (.send n A z k w) (.send n A (z.rename g) (tag g k) (marks f w))
  | route {f : ℕ → ℕ} {w t : Marks} {a b : Panel} : Function.Injective f → Alpha a b →
      Alpha (.one (.route w t) a) (.one (.route (marks f w) (marks f t)) b)
  | pad {A : Formula} {a b : Panel} : Alpha a b → Alpha (.one (.pad A) a) (.one (.pad A) b)
  | par {a b : Panel} : Alpha a b → Alpha (.one .par a) (.one .par b)
  | sum {a b : Panel} : Alpha a b → Alpha (.one .sum a) (.one .sum b)
  | swap {a b : Panel} : Alpha a b → Alpha (.one .swap a) (.one .swap b)
  | wait {g : ℕ → ℕ} {r : Bool} {n : ℕ} {L D M E : Seq} {y : Slot} {m : Rows} {a b : Panel} :
      Function.Injective g → Alpha a b →
      Alpha (.one (.wait r n L D M E y m) a) (.one (.wait r n L D M E (y.rename g) (tag g m)) b)
  | «seal» {r : Bool} {L D M E : Seq} {a b : Panel} : Alpha a b →
      Alpha (.one (.seal r L D M E) a) (.one (.seal r L D M E) b)
  | mix {a b a' b' : Panel} : Alpha a a' → Alpha b b' →
      Alpha (.two .mix a b) (.two .mix a' b')
  | tensor {a b a' b' : Panel} : Alpha a a' → Alpha b b' →
      Alpha (.two .tensor a b) (.two .tensor a' b')
  | fire {g : ℕ → ℕ} {n : ℕ} {z : Slot} {k : Rows} {a b a' b' : Panel} :
      Function.Injective g → Alpha a a' → Alpha b b' →
      Alpha (.two (.fire n z k) a b) (.two (.fire n (z.rename g) (tag g k)) a' b')

/-- The relation does not see the names. -/
theorem Match.alpha (h : Match c a U V) (e : Alpha a b) : Match c b U V := by
  induction h generalizing b with
  | done o r t u v =>
    cases e with
    | book i _ =>
      refine .done (book_recolour i o) (reads_recolour i o r) ?_ (u.tag _) (v.tag _)
      rw [← tag_app]
      exact t.rename i
    | route | pad | par | sum | swap | wait | «seal» => exact o.1.elim
    | _ => exact o.elim
  | cut p q e₁ e₂ n s t u v =>
    cases e with
    | book _ o => exact o.elim
    | cut i j =>
      exact .cut (p.rename i) (q.rename j) ((ty_rename ..).trans e₁) ((ty_rename ..).trans e₂) n
        s t (u.tag _) (v.tag _)
  | send p e₁ c q e₂ r n s u v =>
    cases e with
    | book _ o => exact o.elim
    | send i j =>
      refine .send ?_ ((marks_pattern ..).trans e₁) c (q.rename j) ((ty_rename ..).trans e₂) r n s
        ?_ (v.tag _)
      · rw [marks_input]; exact p.rename i
      · rw [marks_stay]; exact u.tag _
  | ex s t n u _ j =>
    cases e with
    | book _ o => exact o.1.elim
    | route i e =>
      refine .ex ((marks_act ..).symm.trans (congrArg _ s)) ((marks_pattern ..).trans t) ?_ ?_ ?_
      · rw [marks_input]; exact fresh_tag i n
      · rw [marks_stay]; exact u.tag _
      · rw [marks_stay,look_tag]; exact j e
  | wk u _ j => cases e with | book _ o => exact o.1.elim | pad e => exact .wk u (j e)
  | par u _ j => cases e with | book _ o => exact o.1.elim | par e => exact .par u (j e)
  | ctr u _ j => cases e with | book _ o => exact o.1.elim | sum e => exact .ctr u (j e)
  | mix r s t u _ _ i j =>
    cases e with
    | book _ o => exact o.elim
    | mix e e' => exact .mix r s t u (i e) (j e')
  | tensor r s t u _ _ i j =>
    cases e with
    | book _ o => exact o.elim
    | tensor e e' => exact .tensor r s t u (i e) (j e')
  | fire a b c d e₁ q t n v _ _ i j =>
    cases e with
    | book _ o => exact o.elim
    | fire g e e' =>
      exact .fire a b c d e₁ (q.rename g) ((ty_rename ..).trans t) n (v.tag _) (i e) (j e')
  | turn r s _ j => cases e with | book _ o => exact o.1.elim | swap e => exact .turn r s (j e)
  | wait r s t u q v n i _ j =>
    cases e with
    | book _ o => exact o.1.elim
    | wait g e =>
      exact .wait r s t u (q.rename g) ((ty_rename ..).trans v) n (i.tag _) (j e)
  | «seal» r s t u _ j =>
    cases e with | book _ o => exact o.1.elim | «seal» e => exact .seal r s t u (j e)

/-! ## The tree -/

section
variable {V E : Type} [Fintype V] {D : Diagram V E} {s t : State D} {P : V → Schedule.Book}
  {Γ Ω Ω' : ASeq} {n n' l' r' : Node} {o o' : Bool} {i j : Addr} {A : Formula}
  {b b' : Batch} {r : Finset b.L.Hit} {e : E} {g g' : Scope D}
  {T : Term E Γ} {x : Desk E Γ}

lemma models_iso {q : Schedule.Book} (h : Models n q) (u : n.Iso n') : Models n' q := by
  obtain ⟨p,e,v⟩ := h
  cases u with | mk u => exact ⟨p,e,iso_trans v u⟩

lemma scene_same (h : Scene s P T) (u : Same s t) : Scene t P T := by
  refine ⟨⟨fun v => models_iso (h.board.models v) (u.iso v),fun k => h.board.same ?_⟩,?_⟩
  · rwa [u.names]
  · obtain ⟨vs,p,c⟩ := h.leaves
    refine ⟨vs,p,fun v => ?_⟩
    rw [← u.names]
    exact c v

lemma Sided.map (h : Sided i j o A n n' Ω b) (u : n.Iso l') (v : n'.Iso r') :
    Sided i j o A l' r' Ω b := by
  cases h with
  | left f p q k => exact .left f (p.map u) (q.map v) k
  | right f p q k => exact .right f (p.map u) (q.map v) k

/-- The polarity of the first port tells from which side the box copies. -/
lemma Sided.orient (h : Sided i j o A n n' Ω b) (k : Sided i j o' A l' r' Ω' b')
    (e : b.L.s = b'.L.s) : o = o' := by
  cases h <;> cases k
  · rfl
  · exact ((Bool.not_ne_self _).symm e).elim
  · exact ((Bool.not_ne_self _) e).elim
  · rfl

lemma represents_same {Δ Δ' : ASeq} {X : Annals Δ} {X' : Annals Δ'} (h : Represents n X)
    (k : Represents n X') : ∃ e : Δ = Δ', (e ▸ X : Annals Δ').toData.Iso X'.toData := by
  obtain ⟨Y,⟨_,_,e⟩,u⟩ := h
  obtain ⟨Y',⟨_,_,e'⟩,v⟩ := k
  subst e
  cases e'
  exact ⟨rfl,iso_trans u (iso_symm v)⟩

/-- Two boxes for the same components differ by names. -/
theorem Sided.renaming (h : Sided i j o A n n' Ω b) (k : Sided i j o A n n' Ω b') :
    Nonempty (Renaming b.L b'.L) ∧ Nonempty (Renaming b.R b'.R) := by
  cases h with
  | left f p q => cases k with | left f' p' q' =>
    exact ⟨Renaming.of_same ⟨rfl,represents_same p p'⟩,
      Renaming.of_same ⟨rfl,represents_same q q'⟩⟩
  | right f p q => cases k with | right f' p' q' =>
    exact ⟨Renaming.of_same ⟨rfl,represents_same q q'⟩,
      Renaming.of_same ⟨rfl,represents_same p p'⟩⟩

lemma shows_moved {Δ Δ' Ω : ASeq} {r : Paper Ω} {U : Annals Δ} {W : Annals Δ'}
    (h : Shows r U) (q : Δ = Δ') (w : (q ▸ U : Annals Δ').toData.Iso W.toData) : Shows r W := by
  subst q
  obtain ⟨X,a,b,c⟩ := h
  exact ⟨X,a,b,iso_trans c w⟩

/-- Isomorphic components over the fixed targets, and private names in
the active box. In a literal box the pending copies get the new names. -/
inductive Renamed : Scope D → Scope D → Prop
  | rest {s t : State D} : Same s t → Renamed (.rest s) (.rest t)
  | aim {s t : State D} {e : E} {xs ys : List Addr} : Same s t →
      Renamed (.aim s e xs ys) (.aim t e xs ys)
  | copies {s t : State D} {e : E} {o : Bool} {b b' : Batch} {r : Finset b.L.Hit}
      (l : Renaming b.L b'.L) : Renaming b.R b'.R → Same s t →
      Sided (D.port e false) (D.port e true) o (D.A e) (t.side e false) (t.side e true)
        (D.merged t.todo e) b' →
      Renamed (.busy s e (.copies b r)) (.busy t e (.copies b' (rehit l r)))
  | chart {s t : State D} {e : E} {xs ys : List Addr} {a b : Panel} : Same s t → Alpha a b →
      Renamed (.busy s e (.chart xs ys a)) (.busy t e (.chart xs ys b))
  | graph {s t : State D} {e : E} {U : Annals (D.merged s.todo e)}
      {W : Annals (D.merged t.todo e)} (u : Same s t) :
      (∃ h : D.merged s.todo e = D.merged t.todo e, (h ▸ U : Annals _).toData.Iso W.toData) →
      Renamed (.busy s e (.graph U)) (.busy t e (.graph W))

/-- The relation is closed under fresh names and under isomorphism over
the fixed targets. The term is the same. -/
theorem Meets.renamed (m : Meets x g) (u : Renamed g g') : Meets x g' := by
  cases u with
  | rest u => cases m with | rest h => exact .rest (scene_same h u)
  | aim u => cases m with | aim ha hb h p q => exact .aim ha hb (scene_same h u) p q
  | copies l k u w =>
    cases m with
    | copies h q c =>
      cases q.orient w l.pol
      exact .copies (scene_same h u) w (c.carry l k)
  | chart u a =>
    cases m with
    | chart h n c d e => exact .chart (scene_same h u) n (c.alpha a) d e
  | graph u w =>
    cases m with
    | settle h k =>
      obtain ⟨q,w⟩ := w
      obtain ⟨X,a,b,c⟩ := k
      exact .settle (scene_same h u) (shows_moved ⟨X,a,b,c⟩ q w)

/-- The box of a literal edge may be drawn anew in the middle of the
phase. The same number of copies is pending. -/
theorem Meets.redrawn (m : Meets x (.busy s e (.copies b r)))
    (w : Sided (D.port e false) (D.port e true) o (D.A e) (s.side e false) (s.side e true)
      (D.merged s.todo e) b') (p : b.L.s = b'.L.s) :
    ∃ l : Renaming b.L b'.L, Meets x (.busy s e (.copies b' (rehit l r))) ∧
      (rehit l r).card = r.card := by
  cases m with
  | copies h q c =>
    cases q.orient w p
    obtain ⟨⟨l⟩,⟨k⟩⟩ := q.renaming w
    exact ⟨l,.copies h w (c.carry l k),Finset.card_map _⟩

/-- The relation with a drawing whose vertices are arbitrary objects. -/
def Drawn (x : Desk E Γ) (a : Named D) := ∃ g : Scope D, g.config = a.graph ∧ Meets x g

/-- Names of vertices are not used, for any bijection to other names. -/
theorem drawn_rename {a : Named D} {ι : Type} (e : a.carrier ≃ ι) :
    Drawn x (a.rename e) ↔ Drawn x a := Iff.rfl

lemma meets_drawn (m : Meets x g) : Drawn x (Elementary.present g.config) := ⟨g,rfl,m⟩

end

end PWS.LKStar.Units.Structural.Stepwise
