import ProofsWithoutSyntax.LKStarHughesSingle

/-!
# How G8b joins the links of single copies

Let both ports use the cut formula as a single copy. Then every result of G8b consists of
the contexts of both inputs with new names for the links, and the two links at the ends of
a leaf of the cut formula get the same name. So the calculation joins links along the
leaves of the cut formula and does nothing else.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Compound.Cell

variable {x y z u v : Slot} {l m p q d e f k : Rows} {w t : Marks} {A : Formula}
  {R : Compound.Cut} {α β γ : ℕ → ℕ}

/-! ## Renaming -/

lemma tree_comp (α β : ℕ → ℕ) (A : Formula) (t : Tree ℕ A) :
    Tree.rename β A (Tree.rename α A t) = Tree.rename (β ∘ α) A t := by
  have lift {κ μ ν : Type} {f : κ → μ} {g : μ → ν} {h : κ → ν} (s : Expansion κ)
      (e : ∀ x, g (f x) = h x) : (s.map f).map g = s.map h := by
    refine terms_ext ?_
    change Multiset.map g (Multiset.map f s.terms) = Multiset.map h s.terms
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => e x
  induction A with
  | lit x s => exact lift t fun _ => rfl
  | conj A B i j => exact lift t fun p => Prod.ext (i p.1) (j p.2)
  | disj A B i j => cases t <;> simp [Tree.rename,i,j] <;> rfl

lemma tree_id (A : Formula) (t : Tree ℕ A) : Tree.rename id A t = t := by
  have lift {κ : Type} {f : κ → κ} (s : Expansion κ) (e : ∀ x, f x = x) : s.map f = s :=
    terms_ext ((Multiset.map_congr rfl fun x _ => e x).trans (Multiset.map_id _))
  induction A with
  | lit x s => exact lift t fun _ => rfl
  | conj A B i j => exact lift t fun p => Prod.ext (i p.1) (j p.2)
  | disj A B i j => cases t <;> simp [Tree.rename,i,j] <;> rfl

lemma tree_congr (A : Formula) (t : Tree ℕ A)
    (h : ∀ u ∈ (extract A t).support, α u.1 = β u.1) : Tree.rename α A t = Tree.rename β A t := by
  induction A with
  | lit x s =>
    refine terms_ext (Multiset.map_congr rfl fun n m => h (n,s) ?_)
    exact mem_support_collect.mpr ⟨n,m,by simp [support,point]⟩
  | conj A B i j =>
    refine terms_ext (Multiset.map_congr rfl fun p m => ?_)
    have g (u) (k : u ∈ (fork true (extract A p.1) (extract B p.2)).support) : α u.1 = β u.1 :=
      h u (mem_support_collect.mpr ⟨p,m,k⟩)
    simp only [support_fork,Multiset.mem_add] at g
    exact Prod.ext (i _ fun u k => g u (.inl k)) (j _ fun u k => g u (.inr k))
  | disj A B i j =>
    cases t with
    | left a =>
      exact congrArg OrTree.left (i a fun u k => h u (by
        change u ∈ (fork false (extract A a) .empty).support
        rw [support_fork]; exact Multiset.mem_add.mpr (.inl k)))
    | right b =>
      exact congrArg OrTree.right (j b fun u k => h u (by
        change u ∈ (fork false .empty (extract B b)).support
        rw [support_fork]; exact Multiset.mem_add.mpr (.inr k)))
    | both a b =>
      have g (u) (k : u ∈ (fork false (extract A a) (extract B b)).support) : α u.1 = β u.1 := h u k
      simp only [support_fork,Multiset.mem_add] at g
      exact congrArg₂ OrTree.both (i a fun u k => g u (.inl k)) (j b fun u k => g u (.inr k))

lemma cell_comp (α β : ℕ → ℕ) (x : Slot) : (x.rename α).rename β = x.rename (β ∘ α) := by
  cases x with
  | gap A => rfl
  | hit v => exact congrArg (fun t => hit ⟨v.1,t⟩) (tree_comp α β v.1 v.2)

lemma cell_id (x : Slot) : x.rename id = x := by
  cases x with
  | gap A => rfl
  | hit v => exact congrArg (fun t => hit ⟨v.1,t⟩) (tree_id v.1 v.2)

lemma cell_congr (x : Slot) (h : ∀ u ∈ x.draw.support, α u.1 = β u.1) :
    x.rename α = x.rename β := by
  cases x with
  | gap A => rfl
  | hit v => exact congrArg (fun t => hit ⟨v.1,t⟩) (tree_congr v.1 v.2 h)

lemma tag_comp (α β : ℕ → ℕ) (l : Rows) : tag β (tag α l) = tag (β ∘ α) l := by
  unfold tag
  rw [List.map_map]
  exact List.map_congr_left fun x _ => cell_comp α β x

lemma tag_id (l : Rows) : tag id l = l :=
  (List.map_congr_left fun x _ => cell_id x).trans l.map_id

lemma mem_ends {u : Token ℕ} : u ∈ ends l ↔ ∃ x ∈ l, u ∈ x.draw.support := by
  induction l with
  | nil => exact iff_of_false (Multiset.notMem_zero _) (by simp)
  | cons x l ih => rw [ends_cons,Multiset.mem_add,ih]; simp

lemma tag_congr (l : Rows) (h : ∀ u ∈ ends l, α u.1 = β u.1) : tag α l = tag β l :=
  List.map_congr_left fun x m => cell_congr x fun u k => h u (mem_ends.mpr ⟨x,m,k⟩)

lemma tag_head {a : Slot} (h : a :: l = tag α (x :: m)) : a = x.rename α ∧ l = tag α m :=
  List.cons.inj h

lemma rename_par (f : ℕ → ℕ) (x y : Slot) : (par x y).rename f = par (x.rename f) (y.rename f) := by
  cases x <;> cases y <;> rfl

lemma rename_join (f : ℕ → ℕ) (a b : Val ℕ) :
    (hit (Perm.andVal a b)).rename f = hit (Perm.andVal (a.rename f) (b.rename f)) := rfl

lemma rename_glue (f : ℕ → ℕ) (A : Formula) (s t : Tree ℕ A) :
    Tree.rename f A (Atomic.glue A s t) =
      Atomic.glue A (Tree.rename f A s) (Tree.rename f A t) := by
  induction A with
  | lit => exact Perm.Expansion.map_plus _ _ _
  | conj => exact Perm.Expansion.map_plus _ _ _
  | disj A B i j => cases s <;> cases t <;> simp [Tree.rename,Atomic.glue,i,j] <;> rfl

lemma rename_add (f : ℕ → ℕ) (h : AddCell x y z) :
    AddCell (x.rename f) (y.rename f) (z.rename f) := by
  cases h with
  | left y =>
    have := AddCell.left (y.rename f)
    rwa [ty_rename] at this
  | right x =>
    have := AddCell.right (x.rename f)
    rwa [ty_rename] at this
  | plus A s t =>
    change AddCell (hit ⟨A,_⟩) (hit ⟨A,_⟩) (hit ⟨A,Tree.rename f A (Atomic.glue A s t)⟩)
    rw [rename_glue]
    exact .plus _ _ _

lemma draw_rename {f : ℕ → ℕ} {n : ℕ} {b : Bool} {r : Path} (h : ((n,b),r) ∈ x.draw.vertices) :
    ((f n,b),r) ∈ (x.rename f).draw.vertices := by
  rw [rename_draw]
  exact Multiset.mem_map.mpr ⟨_,h,rfl⟩

/-! ## The ends of a list of slots -/

lemma ends_perm (h : l.Perm m) : ends l = ends m := bag_perm (h.filterMap Cell.val)

lemma add_ends (h : AddCell x y z) (l : Rows) : ends (z :: l) = ends (x :: y :: l) := by
  rw [ends_cons,ends_cons,ends_cons,h.draw,support_merge,add_assoc]

lemma join_ends (a b : Val ℕ) (l m : Rows) :
    ends (hit (Perm.andVal a b) :: (l ++ m)) = ends (hit a :: l) + ends (hit b :: m) := by
  rw [ends_cons,ends_app,ends_cons,ends_cons]
  change (Image.graph (Perm.andVal a b)).support + _ = _
  rw [graph_and,support_fork]
  change _ = (Image.graph a).support + _ + ((Image.graph b).support + _)
  exact add_add_add_comm _ _ _ _

lemma route_input (h : Route w t l m) : (input w).Perm (input t) := by
  obtain ⟨a,b,p,_,rfl,rfl,_⟩ := h
  exact (p.map _).map _

lemma stay_input {u : Token ℕ} (h : u ∈ ends (stay w)) : u ∈ ends (input w) := by
  obtain ⟨x,m,k⟩ := mem_ends.mp h
  obtain ⟨⟨y,b⟩,n,e⟩ := List.mem_filterMap.mp m
  refine mem_ends.mpr ⟨y,List.mem_map.mpr ⟨_,n,rfl⟩,?_⟩
  cases b
  · cases e; exact k
  · cases e

lemma asked_input {v : Val ℕ} (h : v ∈ live (asked w)) {u : Token ℕ}
    (k : u ∈ (hit v).draw.support) : u ∈ ends (input w) := by
  obtain ⟨x,m,e⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨y,b⟩,n,g⟩ := List.mem_filterMap.mp m
  refine mem_ends.mpr ⟨y,List.mem_map.mpr ⟨_,n,rfl⟩,?_⟩
  cases b
  · cases g
  · cases g
    cases y with
    | gap A => cases e
    | hit v' => cases e; exact k

/-- Every link has both ends in the input of a sweep. -/
lemma sweep_mate (h : Sweep forest R A z f w l d) {n : ℕ} {b : Bool} :
    (n,b) ∈ ends (input w) → (n,!b) ∈ ends (input w) := by
  have pair (a i : ℕ) (s r : Bool) : (n,b) ∈ ends (input [(hit (atom a false i),s),
      (hit (atom a true i),r)]) → (n,!b) ∈ ends (input [(hit (atom a false i),s),
        (hit (atom a true i),r)]) := by
    have : ends (input [(hit (atom a false i),s),(hit (atom a true i),r)]) =
        {(i,false),(i,true)} := by
      change (Image.graph (atom a false i)).support + ((Image.graph (atom a true i)).support + 0) = _
      rw [graph_atom,graph_atom]; rfl
    rw [this]
    simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton,Prod.mk.injEq]
    cases b <;> simp
  induction h with
  | ax a i => exact pair a i _ _
  | plugL i e => exact pair _ i _ _
  | plugR i e => exact pair _ i _ _
  | perm r _ ih => rw [← ends_perm (route_input r)]; exact ih
  | gap B _ ih =>
    rw [input_cons,ends_cons]
    simpa [Cell.draw] using ih
  | par _ ih => rw [input_cons]; exact (par_ends _ _ _).symm ▸ ih
  | sum g _ _ ih | split g _ ih => rw [input_cons,add_ends g]; exact ih
  | mix _ _ _ i j =>
    rw [input_app,ends_app,Multiset.mem_add,Multiset.mem_add]
    exact Or.imp i j
  | tensor _ _ _ i j =>
    rw [input_cons,input_app]
    change _ ∈ ends (hit (Perm.andVal _ _) :: _) → _ ∈ ends (hit (Perm.andVal _ _) :: _)
    rw [join_ends,Multiset.mem_add,Multiset.mem_add]
    exact Or.imp i j
  | fire _ _ _ _ i j =>
    rw [input_cons,input_app]
    change _ ∈ ends (hit (Perm.andVal _ _) :: _) → _ ∈ ends (hit (Perm.andVal _ _) :: _)
    rw [join_ends,Multiset.mem_add,Multiset.mem_add]
    exact Or.imp i j

/-- Names from two disjoint sets of links. -/
def patch (S : Multiset (Token ℕ)) (α β : ℕ → ℕ) (n : ℕ) : ℕ :=
  if ∃ b, (n,b) ∈ S then α n else β n

section Patch

variable {S T : Multiset (Token ℕ)}

lemma patch_in {u : Token ℕ} (h : u ∈ S) : patch S α β u.1 = α u.1 := ite_eq_left ⟨u.2,h⟩

lemma patch_out (nd : (S + T).Nodup) (mate : ∀ {n b}, (n,b) ∈ S → (n,!b) ∈ S) {u : Token ℕ}
    (h : u ∈ T) : patch S α β u.1 = β u.1 := by
  refine ite_eq_right ?_
  rintro ⟨b,k⟩
  have sep := (Multiset.nodup_add.mp nd).2.2
  obtain ⟨n,c⟩ := u
  by_cases e : b = c
  · subst e; exact Multiset.disjoint_left.mp sep k h
  · have := mate k
    rw [show (!b) = c by cases b <;> cases c <;> simp_all] at this
    exact Multiset.disjoint_left.mp sep this h

end Patch

/-! ## Sweeps without marks -/

lemma tickets_tag {a : List Ticket} (d : ∀ p ∈ a, Fits p) :
    a.filterMap Prod.snd = tag α (stay (a.map Prod.fst)) ↔
      ∀ p ∈ a, ∀ y, p.2 = some y → y = p.1.1.rename α := by
  induction a with
  | nil => exact iff_of_true rfl (fun _ m => by cases m)
  | cons p a ih =>
    obtain ⟨e,f⟩ := List.forall_mem_cons.mp d
    rw [List.forall_mem_cons,← ih f]
    rcases p with ⟨⟨x,b⟩,_|y⟩
    · obtain rfl : b = true := e
      exact ⟨fun h => ⟨fun _ k => (by cases k),h⟩,fun h => h.2⟩
    · obtain ⟨rfl,_⟩ : b = false ∧ y.ty = x.ty := e
      change y :: _ = x.rename α :: _ ↔ _
      rw [List.cons.injEq]
      exact and_congr_left' ⟨fun h z k => Option.some.inj k ▸ h,fun h => h y rfl⟩

lemma route_tag (r : Route w t l m) (h : l = tag α (stay w)) : m = tag α (stay t) := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := r
  exact (tickets_tag fun x m => f x (p.mem_iff.mpr m)).mpr
    fun x m => (tickets_tag f).mp h x (p.mem_iff.mpr m)

lemma patch_stay {S : Multiset (Token ℕ)} (h : ends (input w) ≤ S) :
    tag (patch S α β) (stay w) = tag α (stay w) :=
  tag_congr _ fun _ m => patch_in (Multiset.mem_of_le h (stay_input m))

/-- Without a marked link a sweep only renames links. -/
lemma quiet_names (h : Sweep forest R A z f w l d) (n : live (asked w) = [])
    (nd : (ends (input w)).Nodup) : ∃ α : ℕ → ℕ, l = tag α (stay w) := by
  induction h with
  | ax a i => exact ⟨id,(tag_id _).symm⟩
  | plugL i e => cases n
  | plugR i e => cases n
  | perm r _ ih =>
    obtain ⟨α,h⟩ := ih (List.Perm.eq_nil (n ▸ route_asked r))
      (by rwa [ends_perm (route_input r)])
    exact ⟨α,route_tag r h⟩
  | gap B _ ih =>
    obtain ⟨α,h⟩ := ih n (by simpa [Cell.draw] using nd)
    exact ⟨α,congrArg (List.cons _) h⟩
  | @par x y a b w l d _ ih =>
    obtain ⟨α,h⟩ := ih n (by rw [input_cons] at nd; exact (par_ends _ _ _) ▸ nd)
    obtain ⟨p,q⟩ := List.cons.inj h
    obtain ⟨q,r⟩ := List.cons.inj q
    exact ⟨α,congrArg₂ List.cons ((congrArg₂ par p q).trans (rename_par α x y).symm) r⟩
  | @sum x y u a b c w l d g g' _ ih =>
    obtain ⟨α,h⟩ := ih n (by rw [input_cons,add_ends g] at nd; exact nd)
    obtain ⟨rfl,q⟩ := List.cons.inj h
    obtain ⟨rfl,r⟩ := List.cons.inj q
    exact ⟨α,congrArg₂ List.cons (add_unique g' (rename_add α g)) r⟩
  | @split x y u w l d g _ ih =>
    cases u with
    | hit v => cases n
    | gap B =>
      obtain ⟨rfl,rfl⟩ := add_gap g
      exact ih n (by rw [input_cons,add_ends g] at nd; exact nd)
  | @mix w t l m d e p k h h' g i j =>
    rw [asked_app,live_app,List.append_eq_nil_iff] at n
    rw [input_app,ends_app] at nd
    obtain ⟨n₁,n₂,_⟩ := Multiset.nodup_add.mp nd
    obtain ⟨α,rfl⟩ := i n.1 n₁
    obtain ⟨β,rfl⟩ := j n.2 n₂
    refine ⟨patch (ends (input w)) (even ∘ α) (odd ∘ β),?_⟩
    rw [g.1,tag_comp,tag_comp,stay_app,tag_app,patch_stay le_rfl]
    exact congrArg _ (tag_congr _ fun u m => (patch_out nd (sweep_mate h) (stay_input m)).symm)
  | @tensor b c x y u w t l m d e p k h h' g i j =>
    change live (asked (w ++ t)) = [] at n
    rw [asked_app,live_app,List.append_eq_nil_iff] at n
    rw [input_cons,input_app] at nd
    change (ends (hit (Perm.andVal b c) :: _)).Nodup at nd
    rw [join_ends] at nd
    obtain ⟨n₁,n₂,_⟩ := Multiset.nodup_add.mp nd
    obtain ⟨α,e₁⟩ := i n.1 n₁
    obtain ⟨β,e₂⟩ := j n.2 n₂
    obtain ⟨rfl,rfl⟩ := tag_head (x:=hit b) (m:=stay w) e₁
    obtain ⟨rfl,rfl⟩ := tag_head (x:=hit c) (m:=stay t) e₂
    obtain ⟨rfl,rfl,_⟩ := rejoin_live (v:=b.rename α) (v':=c.rename β) g
    have left (u) (m : u ∈ ends (hit b :: input w)) :
        patch (ends (hit b :: input w)) (even ∘ α) (odd ∘ β) u.1 = (even ∘ α) u.1 := patch_in m
    have right (u) (m : u ∈ ends (hit c :: input t)) :
        patch (ends (hit b :: input w)) (even ∘ α) (odd ∘ β) u.1 = (odd ∘ β) u.1 :=
      patch_out nd (fun {n b} => sweep_mate h) m
    refine ⟨patch (ends (hit b :: input w)) (even ∘ α) (odd ∘ β),congrArg₂ List.cons ?_ ?_⟩
    · change _ = (hit (Perm.andVal b c)).rename _
      have one := cell_congr (hit b) fun u m => left u (by
        rw [ends_cons]; exact Multiset.mem_add.mpr (.inl m))
      have two := cell_congr (hit c) fun u m => right u (by
        rw [ends_cons]; exact Multiset.mem_add.mpr (.inl m))
      rw [rename_join,Cell.hit.inj one,Cell.hit.inj two]
      exact congrArg₂ (fun a b => hit (Perm.andVal a b)) (Cell.hit.inj (cell_comp α even (hit b)))
        (Cell.hit.inj (cell_comp β odd (hit c)))
    · change _ = tag _ (stay (w ++ t))
      rw [tag_comp,tag_comp,stay_app,tag_app]
      refine congrArg₂ _ (tag_congr _ fun u m => (left u ?_).symm)
        (tag_congr _ fun u m => (right u ?_).symm) <;>
      · rw [ends_cons]; exact Multiset.mem_add.mpr (.inr (stay_input m))
  | fire => cases n

/-! ## Cuts of single copies -/

/-- The two links at every leaf get the same name. -/
def Meet (α : ℕ → ℕ) (x : Slot) (β : ℕ → ℕ) (z : Slot) : Prop :=
  ∀ ⦃u v r⦄, (u,r) ∈ x.draw.vertices → (v,r) ∈ z.draw.vertices → α u.1 = β v.1

lemma Meet.symm (h : Meet α x β z) : Meet β z α x := fun _ _ _ a b => (h b a).symm

/-- A cut of single copies only renames links, and it joins the links at every leaf. -/
def Names (R : Compound.Cut) : Prop := ∀ {x l y m p q}, R x l y m p q → y.ty = x.ty.dual →
  Whole x → Whole y → Compound.Sound (x :: l) → Compound.Sound (y :: m) →
    ∃ α β, p = tag α l ∧ q = tag β m ∧ Meet α x β y

lemma tag_parts (h : p ++ q = tag α (l ++ m)) (e : ctx p = ctx l) :
    p = tag α l ∧ q = tag α m := by
  rw [tag_app] at h
  exact List.append_inj h (by
    have := congrArg List.length e
    simpa [ctx,tag] using this)

lemma whole_rename (h : Whole x) (α : ℕ → ℕ) : Whole (x.rename α) := h.of (bare_rename α x)

lemma Names.chain (s : Names R) (safe : Safe R) (h : Chain R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (hx : Whole x) (hy : Whole y) (hu : Whole u)
    (hv : Whole v) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m))
    (k : Compound.Sound (u :: v :: d)) : ∃ α β γ, p = tag α l ∧ q = tag β m ∧ e = tag γ d ∧
      Meet α x γ u ∧ Meet β y γ v := by
  obtain ⟨f,w,t,g,r,hp⟩ := h
  obtain ⟨α,γ,rfl,h₂,m₁⟩ := s g a hx hu i k
  obtain ⟨rfl,rfl⟩ := tag_head h₂
  have so := (safe g a i k).2.2
  obtain ⟨β,δ,rfl,h₄,m₂⟩ := s r (by rw [ty_rename,b]) hy (whole_rename hv γ) j
    (so.perm List.perm_middle)
  rw [tag_app,tag_comp,tag_comp,← tag_comp] at h₄
  have len : p.length = (tag δ (tag α l)).length := by
    have := congrArg List.length hp
    simpa [ctx,tag] using this
  obtain ⟨rfl,rfl⟩ := List.append_inj h₄ len
  exact ⟨δ ∘ α,β,δ ∘ γ,tag_comp _ _ _,rfl,rfl,
    fun _ _ _ a b => congrArg δ (m₁ a b),fun _ _ _ a b => m₂ a (draw_rename b)⟩

lemma Names.orders (s : Names R) (safe : Safe R) (h : Orders R x l y m u v d p q e)
    (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) (hx : Whole x) (hy : Whole y) (hu : Whole u)
    (hv : Whole v) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m))
    (k : Compound.Sound (u :: v :: d)) : ∃ α β γ, p = tag α l ∧ q = tag β m ∧ e = tag γ d ∧
      Meet α x γ u ∧ Meet β y γ v := by
  rcases h with h|h
  · exact s.chain safe h a b hx hy hu hv i j k
  · obtain ⟨α,β,γ,a₁,a₂,a₃,a₄,a₅⟩ := s.chain safe h b a hy hx hv hu j i (k.perm (.swap ..))
    exact ⟨β,α,γ,a₂,a₁,a₃,a₅,a₄⟩

lemma Names.principal (s : Names R) (safe : Safe R) (h : Principal R x l d y m e z f p k)
    (a : z.ty = (conj x.ty y.ty).dual) (hx : Whole x) (hy : Whole y) (hz : Whole z)
    (hd : d = blanks (ctx f)) (he : e = blanks (ctx f)) (i : Compound.Sound (x :: (l ++ d)))
    (j : Compound.Sound (y :: (m ++ e))) (t : Compound.Sound (z :: f)) :
    ∃ α β γ u v, z = par u v ∧ p = tag α l ++ tag β m ∧ k = tag γ f ∧
      Meet α x γ u ∧ Meet β y γ v := by
  obtain ⟨u,v,p,q,b,c,r,g,rfl,h,hp,hq,rfl,F,G⟩ := h
  obtain ⟨hu,hv⟩ := whole_par hz
  rw [par_ty,dual] at a
  obtain ⟨a₁,a₂⟩ := disj.inj a
  obtain ⟨α,β,γ,i₁,j₁,rfl,m₁,m₂⟩ := s.orders safe h a₁ a₂ hx hy hu hv i j t.openPar
  obtain ⟨rfl,rfl⟩ := tag_parts i₁ hp
  obtain ⟨rfl,rfl⟩ := tag_parts j₁ hq
  rw [hd,he,tag_blanks,tag_blanks] at F
  have F' : Fold (blanks (ctx f)) (blanks (ctx (blanks (ι:=ℕ) (ctx f)))) g := by
    rwa [ctx_blanks]
  obtain rfl := fold_right F'
  have G' : Fold (blanks (ctx (tag γ f))) (tag γ f) k := by rwa [ctx_tag]
  obtain rfl := fold_left G'
  exact ⟨α,β,γ,u,v,rfl,rfl,rfl,m₁,m₂⟩

lemma whole_point {a : ℕ} {s : Bool} (h : Whole z) (t : z.ty = lit a s) :
    ∃ j, z = hit (atom a s j) := by
  obtain ⟨⟨B,v⟩,rfl⟩ := h.live
  obtain rfl : B = lit a s := t
  obtain ⟨j,e,_⟩ := one_of_map (f:=fun _ => ())
    (eq_of_heq (Sigma.mk.inj (Cell.hit.inj h)).2 : Expansion.map (fun _ => ()) v = Expansion.one ())
  exact ⟨j,congrArg (fun t => hit ⟨lit a s,t⟩) e⟩

lemma point_vertex {a i : ℕ} {s : Bool} {u : Token ℕ} {r : Path}
    (h : (u,r) ∈ (hit (atom a s i)).draw.vertices) : u.1 = i := by
  change (u,r) ∈ (Image.graph (atom a s i)).vertices at h
  rw [graph_atom] at h
  exact congrArg (fun p => p.1.1) (Multiset.mem_singleton.mp h)

/-- One marked single copy: the opposite context comes in once with new names. -/
lemma whole_names (h : Sweep forest R A z f w l d) (o : Positive A) (s : Names R)
    (safe : Safe R) (zt : z.ty = A.dual) (zw : Whole z) (zs : Compound.Sound (z :: f))
    (nd : (ends (input w)).Nodup) {v : Val ℕ} (n : live (asked w) = [v]) (ty : v.1 = A)
    (wh : Whole (hit v)) : ∃ α β, l = tag α (stay w) ∧ d = tag β f ∧ Meet α (hit v) β z := by
  induction h with
  | ax a i => cases n
  | plugL i e =>
    subst e
    obtain ⟨j,rfl⟩ := whole_point zw zt
    exact ⟨fun _ => j,id,rfl,(tag_id _).symm,fun u v r a b => (point_vertex b).symm⟩
  | plugR i e =>
    subst e
    obtain ⟨j,rfl⟩ := whole_point zw zt
    exact ⟨fun _ => j,id,rfl,(tag_id _).symm,fun u v r a b => (point_vertex b).symm⟩
  | perm r _ ih =>
    obtain ⟨α,β,h,k,g⟩ := ih (by rwa [ends_perm (route_input r)])
      (List.perm_singleton.mp (n ▸ route_asked r))
    exact ⟨α,β,route_tag r h,k,g⟩
  | gap B _ ih =>
    obtain ⟨α,β,h,k,g⟩ := ih (by simpa [Cell.draw] using nd) n
    exact ⟨α,β,congrArg (List.cons _) h,k,g⟩
  | @par x y a b w l d _ ih =>
    obtain ⟨α,β,h,k,g⟩ := ih (by rw [input_cons] at nd; exact (par_ends _ _ _) ▸ nd) n
    obtain ⟨p,q⟩ := List.cons.inj h
    obtain ⟨q,r⟩ := List.cons.inj q
    exact ⟨α,β,congrArg₂ List.cons ((congrArg₂ par p q).trans (rename_par α x y).symm) r,k,g⟩
  | @sum x y u a b c w l d g g' _ ih =>
    obtain ⟨α,β,h,k,g₁⟩ := ih (by rw [input_cons,add_ends g] at nd; exact nd) n
    obtain ⟨rfl,q⟩ := List.cons.inj h
    obtain ⟨rfl,r⟩ := List.cons.inj q
    exact ⟨α,β,congrArg₂ List.cons (add_unique g' (rename_add α g)) r,k,g₁⟩
  | @split x y u w l d g _ ih =>
    refine ih (by rw [input_cons,add_ends g] at nd; exact nd) ?_
    change live (u :: asked w) = [v] at n
    change live (x :: y :: asked w) = [v]
    cases g with
    | left y => exact n
    | right x => cases x <;> exact n
    | plus B s t =>
      obtain ⟨rfl,_⟩ := List.cons.inj n
      obtain rfl : B = A := ty
      exact (not_whole_plus o s t wh).elim
  | @mix w t l m d e p k h h' g i j =>
    rw [asked_app,live_app] at n
    rw [input_app,ends_app] at nd
    obtain ⟨n₁,n₂,_⟩ := Multiset.nodup_add.mp nd
    obtain ⟨rfl,g⟩ := g
    rcases List.append_eq_singleton_iff.mp n with ⟨n,n'⟩|⟨n,n'⟩
    · obtain ⟨-,rfl⟩ := sweep_quiet h n
      obtain ⟨α,rfl⟩ := quiet_names h n n₁
      obtain ⟨α',β,rfl,rfl,mt⟩ := j n₂ n'
      refine ⟨patch (ends (input w)) (even ∘ α) (odd ∘ α'),odd ∘ β,?_,?_,?_⟩
      · rw [tag_comp,tag_comp,stay_app,tag_app,patch_stay le_rfl]
        exact congrArg _ (tag_congr _ fun u m =>
          (patch_out nd (sweep_mate h) (stay_input m)).symm)
      · rw [fold_blank_left (ctx_tag _) g,tag_comp]
      · intro a b r x y
        rw [patch_out nd (sweep_mate h) (asked_input (by rw [n']; simp) (support_of x))]
        exact congrArg odd (mt x y)
    · obtain ⟨-,rfl⟩ := sweep_quiet h' n'
      obtain ⟨α',rfl⟩ := quiet_names h' n' n₂
      obtain ⟨α,β,rfl,rfl,mt⟩ := i n₁ n
      refine ⟨patch (ends (input w)) (even ∘ α) (odd ∘ α'),even ∘ β,?_,?_,?_⟩
      · rw [tag_comp,tag_comp,stay_app,tag_app,patch_stay le_rfl]
        exact congrArg _ (tag_congr _ fun u m =>
          (patch_out nd (sweep_mate h) (stay_input m)).symm)
      · rw [fold_blank_right (ctx_tag _) g,tag_comp]
      · intro a b r x y
        rw [patch_in (asked_input (by rw [n]; simp) (support_of x))]
        exact congrArg even (mt x y)
  | @tensor b c x y u w t l m d e p k h h' g i j =>
    change live (asked (w ++ t)) = [v] at n
    rw [asked_app,live_app] at n
    rw [input_cons,input_app] at nd
    change (ends (hit (Perm.andVal b c) :: _)).Nodup at nd
    rw [join_ends] at nd
    obtain ⟨n₁,n₂,_⟩ := Multiset.nodup_add.mp nd
    have out (α α' : ℕ → ℕ) :
        hit (Perm.andVal ((b.rename α).rename even) ((c.rename α').rename odd)) ::
          (tag even (tag α (stay w)) ++ tag odd (tag α' (stay t))) =
        tag (patch (ends (hit b :: input w)) (even ∘ α) (odd ∘ α'))
          (stay ((hit (Perm.andVal b c),false) :: (w ++ t))) := by
      have left (u) (m : u ∈ ends (hit b :: input w)) :
          patch (ends (hit b :: input w)) (even ∘ α) (odd ∘ α') u.1 = (even ∘ α) u.1 := patch_in m
      have right (u) (m : u ∈ ends (hit c :: input t)) :
          patch (ends (hit b :: input w)) (even ∘ α) (odd ∘ α') u.1 = (odd ∘ α') u.1 :=
        patch_out nd (fun {n b} => sweep_mate h) m
      refine congrArg₂ List.cons ?_ ?_
      · have one := cell_congr (hit b) fun u m => left u (by
          rw [ends_cons]; exact Multiset.mem_add.mpr (.inl m))
        have two := cell_congr (hit c) fun u m => right u (by
          rw [ends_cons]; exact Multiset.mem_add.mpr (.inl m))
        rw [rename_join,Cell.hit.inj one,Cell.hit.inj two]
        exact congrArg₂ (fun a b => hit (Perm.andVal a b))
          (Cell.hit.inj (cell_comp α even (hit b))) (Cell.hit.inj (cell_comp α' odd (hit c)))
      · change _ = tag _ (stay (w ++ t))
        rw [tag_comp,tag_comp,stay_app,tag_app]
        refine congrArg₂ _ (tag_congr _ fun u m => (left u ?_).symm)
          (tag_congr _ fun u m => (right u ?_).symm) <;>
        · rw [ends_cons]; exact Multiset.mem_add.mpr (.inr (stay_input m))
    rcases List.append_eq_singleton_iff.mp n with ⟨n,n'⟩|⟨n,n'⟩
    · obtain ⟨-,rfl⟩ := sweep_quiet h n
      obtain ⟨α,e₁⟩ := quiet_names h n n₁
      obtain ⟨α',β,e₂,rfl,mt⟩ := j n₂ n'
      obtain ⟨rfl,rfl⟩ := tag_head (x:=hit b) (m:=stay w) e₁
      obtain ⟨rfl,rfl⟩ := tag_head (x:=hit c) (m:=stay t) e₂
      obtain ⟨rfl,rfl,g₁⟩ := rejoin_live (v:=b.rename α) (v':=c.rename α') g
      refine ⟨_,odd ∘ β,out α α',?_,?_⟩
      · rw [fold_blank_left (ctx_tag _) g₁,tag_comp]
      · intro a b' r x y
        rw [patch_out nd (fun {n b} => sweep_mate h)
          (asked_input (w:=(hit c,false) :: t) (by change v ∈ live (asked t); rw [n']; simp)
            (support_of x))]
        exact congrArg odd (mt x y)
    · obtain ⟨-,rfl⟩ := sweep_quiet h' n'
      obtain ⟨α',e₂⟩ := quiet_names h' n' n₂
      obtain ⟨α,β,e₁,rfl,mt⟩ := i n₁ n
      obtain ⟨rfl,rfl⟩ := tag_head (x:=hit b) (m:=stay w) e₁
      obtain ⟨rfl,rfl⟩ := tag_head (x:=hit c) (m:=stay t) e₂
      obtain ⟨rfl,rfl,g₁⟩ := rejoin_live (v:=b.rename α) (v':=c.rename α') g
      refine ⟨_,even ∘ β,out α α',?_,?_⟩
      · rw [fold_blank_right (ctx_tag _) g₁,tag_comp]
      · intro a b' r x y
        have k : a ∈ Compound.ends (hit b :: input w) := asked_input (w:=(hit b,false) :: w)
          (by change v ∈ live (asked w); rw [n]; simp) (support_of x)
        rw [patch_in k]
        exact congrArg even (mt x y)
  | @fire b c x y w t l m d e p k eq h h' g _ _ =>
    change Perm.andVal b c :: live (asked (w ++ t)) = [v] at n
    obtain ⟨rfl,n'⟩ := List.cons.inj n
    rw [asked_app,live_app,List.append_eq_nil_iff] at n'
    rw [input_cons,input_app] at nd
    change (ends (hit (Perm.andVal b c) :: _)).Nodup at nd
    rw [join_ends] at nd
    obtain ⟨n₁,n₂,_⟩ := Multiset.nodup_add.mp nd
    obtain ⟨-,hd⟩ := sweep_quiet h n'.1
    obtain ⟨-,he⟩ := sweep_quiet h' n'.2
    have so := (h.safe safe zt zs).2.2
    have so' := (h'.safe safe zt zs).2.2
    obtain ⟨α,e₁⟩ := quiet_names h n'.1 n₁
    obtain ⟨α',e₂⟩ := quiet_names h' n'.2 n₂
    obtain ⟨rfl,rfl⟩ := tag_head (x:=hit b) (m:=stay w) e₁
    obtain ⟨rfl,rfl⟩ := tag_head (x:=hit c) (m:=stay t) e₂
    obtain ⟨wb,wc⟩ := whole_and wh
    have ty₁ : ((hit b).rename α).ty = b.1 := ty_rename _ _
    have ty₂ : ((hit c).rename α').ty = c.1 := ty_rename _ _
    obtain ⟨γ,γ',δ,u,v,rfl,rfl,rfl,m₁,m₂⟩ := s.principal safe g (by rw [zt,ty₁,ty₂,eq])
      (whole_rename wb α) (whole_rename wc α') zw hd he so so' zs
    refine ⟨patch (ends (hit b :: input w)) (γ ∘ α) (γ' ∘ α'),δ,?_,rfl,?_⟩
    · change _ = tag _ (stay (w ++ t))
      rw [tag_comp,tag_comp,stay_app,tag_app]
      refine congrArg₂ _ (tag_congr _ fun u m => (patch_in ?_).symm)
        (tag_congr _ fun u m => (patch_out nd (fun {n b} => sweep_mate h) ?_).symm) <;>
      · rw [ends_cons]; exact Multiset.mem_add.mpr (.inr (stay_input m))
    · rintro ⟨n,s'⟩ ⟨n₀,s₀⟩ r a a'
      change _ ∈ (Image.graph (Perm.andVal b c)).vertices at a
      rw [graph_and] at a
      rw [par_draw] at a'
      rcases fork_record.mp a with ⟨r,rfl,k⟩|⟨r,rfl,k⟩
      · have k : ((n,s'),r) ∈ (hit b).draw.vertices := k
        rw [patch_in (by rw [ends_cons]; exact Multiset.mem_add.mpr (.inl (support_of k)))]
        exact m₁ (draw_rename k) (fork_low.mp a')
      · have k : ((n,s'),r) ∈ (hit c).draw.vertices := k
        rw [patch_out nd (fun {n b} => sweep_mate h)
          (by rw [ends_cons]; exact Multiset.mem_add.mpr (.inl (support_of k)))]
        exact m₂ (draw_rename k) (fork_high.mp a')

lemma Names.receive (s : Names R) (safe : Safe R) : Names (Receive forest R) := by
  rintro x l y m p q ⟨o,h⟩ e hx hy i j
  obtain ⟨v,rfl⟩ := hx.live
  have k := whole_names h o s safe e hy j
    (by rw [input_cons,input_quiet]; exact i.nd)
    (by rw [asked_true,asked_quiet]; rfl) rfl hx
  rwa [stay_true,stay_quiet] at k

lemma Names.round (s : Names R) (safe : Safe R) : Names (Round forest R) := by
  intro x l y m p q h e hx hy i j
  cases h with
  | erase g => cases g <;> [cases hx; cases hy]
  | left _ _ g => exact s.receive safe g e hx hy i j
  | right _ _ g =>
    obtain ⟨α,β,a,b,c⟩ := s.receive safe g (turn e) hy hx j i
    exact ⟨β,α,b,a,c.symm⟩

/-- A cut of two single copies renames the links of both contexts. The two links at a
leaf of the cut formula get the same name. -/
theorem linear_names (h : Calculate forest x l y m p q) (e : y.ty = x.ty.dual)
    (hx : Whole x) (hy : Whole y) (i : Compound.Sound (x :: l)) (j : Compound.Sound (y :: m)) :
    ∃ α β, p = tag α l ∧ q = tag β m ∧ Meet α x β y := by
  have all (n : ℕ) : Names (run forest n) := by
    induction n with
    | zero => intro _ _ _ _ _ _ h; exact False.elim h
    | succ n ih => exact ih.round (run_correct n).1
  exact all _ h e hx hy i j

end PWS.LKStar.Hughes
