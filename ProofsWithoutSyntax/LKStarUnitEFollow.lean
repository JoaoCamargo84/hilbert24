import ProofsWithoutSyntax.LKStarUnitEFaithful
import ProofsWithoutSyntax.LKStarUnitEElementaryLimits

/-! G7e. A run of the calculation can be repeated on akin rows.

Two copies of one truth leaf can come from different summands and have
different fates in the run. If the other side has one leaf there, it is
given to a summand whose copy lasts and is blanked in the other. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

variable {x y z u v a b c x' y' z' u' : Slot} {l m p q d e k f l' m' p' q' d' e' k' f' : Rows}
  {F G : ℕ → ℕ} {s t τ : List Mask} {σ : Mask} {R : Cut} {A B : Formula} {w : Marks}

/-! ## Sharing a sum -/

lemma split_exp {α β γ : Type} (φ : α → γ) (ψ : β → γ) (s t : Expansion α) (r : Expansion β)
    (h : Expansion.map φ (s.plus t) = Expansion.map ψ r) :
    ∃ r₁ r₂, r = r₁.plus r₂ ∧ Expansion.map φ s = Expansion.map ψ r₁ ∧
      Expansion.map φ t = Expansion.map ψ r₂ := by
  have h : r.terms.map ψ = s.terms.map φ + t.terms.map φ := by
    rw [← Multiset.map_add]; exact (congrArg Expansion.terms h).symm
  obtain ⟨r₁,r₂,a,b,e⟩ := Multiset.rel_add_right.mp (Multiset.rel_map_left.mp (Multiset.rel_eq.mpr h))
  have a := Multiset.rel_eq.mp (Multiset.rel_map_left.mpr a)
  have b := Multiset.rel_eq.mp (Multiset.rel_map_left.mpr b)
  refine ⟨⟨r₁,?_⟩,⟨r₂,?_⟩,exp_ext e,exp_ext a.symm,exp_ext b.symm⟩
  · rintro rfl; exact s.nonempty (Multiset.map_eq_zero.mp a.symm)
  · rintro rfl; exact t.nonempty (Multiset.map_eq_zero.mp b.symm)

/-- How a sum is shared between its summands, and what this does to a sum of
result slots. -/
def Shared (F G : ℕ → ℕ) (σ : Mask) (x y a b c u' : Slot) : Prop :=
  ∃ (σ₁ σ₂ : Mask) (x' y' : Slot), AddCell x' y' u' ∧ shade F (wipe σ₁ x) = shade G x' ∧
    shade F (wipe σ₂ y) = shade G y' ∧
      ∀ v, AddCell (wipe σ₁ a) (wipe σ₂ b) v → ∀ f : ℕ → ℕ, shade f v = shade f (wipe σ c)

lemma share_left (k : AddCell a b c) (e : shade F (wipe σ y) = shade G u') :
    Shared F G σ (gap y.ty) y a b c u' := by
  have t : y.ty = u'.ty := by rw [← wipe_ty σ y,← shade_ty F,e,shade_ty]
  exact ⟨σ,σ,gap u'.ty,u',.left u',by simp [t],e,fun v h f => by rw [h.unique (k.wipe σ)]⟩

lemma share_right (k : AddCell a b c) (e : shade F (wipe σ x) = shade G u') :
    Shared F G σ x (gap x.ty) a b c u' := by
  have t : x.ty = u'.ty := by rw [← wipe_ty σ x,← shade_ty F,e,shade_ty]
  exact ⟨σ,σ,u',gap u'.ty,.right u',e,by simp [t],fun v h f => by rw [h.unique (k.wipe σ)]⟩

/-- A mask that blanks everything. -/
def Mask.all : Mask := fun _ => True

theorem share (h : AddCell x y u) (k : AddCell a b c) (ty : a.ty = x.ty)
    (e : shade F (wipe σ u) = shade G u') : Shared F G σ x y a b c u' := by
  generalize g : x.ty = C at ty
  induction C generalizing x y u a b c u' σ with
  | lit n s =>
    cases h with
    | left => exact share_left k e
    | right => exact share_right k e
    | plus D r t =>
      change D = _ at g
      subst g
      obtain ⟨⟨D,q⟩,rfl,e'⟩ := hit_shade (a:=⟨_,_⟩) e
      cases congrArg Sigma.fst e'
      obtain ⟨r₁,r₂,rfl,i,j⟩ := split_exp F G r t q (eq_of_heq (Sigma.mk.inj e').2)
      exact ⟨σ,σ,hit ⟨lit n s,r₁⟩,hit ⟨lit n s,r₂⟩,.plus (lit n s) r₁ r₂,
        congrArg (fun t => hit ⟨lit n s,t⟩) i,congrArg (fun t => hit ⟨lit n s,t⟩) j,
        fun v h f => by rw [h.unique (k.wipe σ)]⟩
  | conj A B =>
    cases h with
    | left => exact share_left k e
    | right => exact share_right k e
    | plus D r t =>
      change D = _ at g
      subst g
      obtain ⟨⟨D,q⟩,rfl,e'⟩ := hit_shade (a:=⟨_,_⟩) e
      cases congrArg Sigma.fst e'
      obtain ⟨r₁,r₂,rfl,i,j⟩ := split_exp
        (fun t : Tree ℕ A × Tree ℕ B => (dye F A t.1,dye F B t.2))
        (fun t : Tree ℕ A × Tree ℕ B => (dye G A t.1,dye G B t.2)) r t q (eq_of_heq (Sigma.mk.inj e').2)
      exact ⟨σ,σ,hit ⟨conj A B,r₁⟩,hit ⟨conj A B,r₂⟩,.plus (conj A B) r₁ r₂,
        congrArg (fun t => hit ⟨conj A B,t⟩) i,congrArg (fun t => hit ⟨conj A B,t⟩) j,
        fun v h f => by rw [h.unique (k.wipe σ)]⟩
  | bot =>
    cases h with
    | left => exact share_left k e
    | right => exact share_right k e
    | plus D r t => change D = _ at g; subst g; exact Empty.elim r
  | top =>
    cases h with
    | left => exact share_left k e
    | right => exact share_right k e
    | plus D r t =>
      change D = _ at g
      subst g
      by_cases n : σ []
      · have w {s : Tree ℕ top} : wipe σ (hit ⟨top,s⟩) = gap top := ite_eq_left n
        change shade F (wipe σ (hit ⟨top,_⟩)) = _ at e
        rw [w] at e
        cases gap_shade e
        exact ⟨σ,σ,gap top,gap top,add_gap top,by rw [w]; rfl,by rw [w]; rfl,
          fun v h f => by rw [h.unique (k.wipe σ)]⟩
      have w {s : Tree ℕ top} : wipe σ (hit ⟨top,s⟩) = hit ⟨top,s⟩ := ite_eq_right n
      change shade F (wipe σ (hit ⟨top,_⟩)) = _ at e
      rw [w] at e
      obtain ⟨⟨D,q⟩,rfl,e'⟩ := hit_shade e
      cases congrArg Sigma.fst e'
      have all {s : Tree ℕ top} : wipe Mask.all (hit ⟨top,s⟩) = gap top := ite_eq_left trivial
      rcases a with C|⟨C,i⟩
      · change C = top at ty
        subst ty
        refine ⟨Mask.all,Mask.none,gap top,hit ⟨top,q⟩,.left (hit ⟨top,q⟩),by rw [all]; rfl,
          by rw [wipe_none]; rfl,fun v h f => ?_⟩
        rw [wipe_none,wipe_gap] at h
        rw [h.unique k]
        rcases c with C|⟨C,j⟩
        · rfl
        · cases k.types.2
          rw [w]
      · change C = top at ty
        subst ty
        refine ⟨Mask.none,Mask.all,hit ⟨top,q⟩,gap top,.right (hit ⟨top,q⟩),
          by rw [wipe_none]; rfl,by rw [all]; rfl,fun v h f => ?_⟩
        have g : wipe Mask.all b = gap top := by
          rcases b with C|⟨C,j⟩
          · exact congrArg gap k.types.1.symm
          · cases k.types.1; exact all
        rw [wipe_none,g] at h
        rw [h.unique (.right (hit ⟨top,i⟩))]
        cases k with
        | right => rw [w]
        | plus _ _ j => rw [w]; rfl
  | disj A B i j =>
    obtain ⟨x₁,x₂,y₁,y₂,u₁,u₂,rfl,rfl,rfl,⟨g₁,g₂⟩,h₁,h₂⟩ := h.open g
    obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂,rfl,rfl,rfl,⟨t₁,t₂⟩,k₁,k₂⟩ := k.open ty
    have hu : u'.ty = disj u₁.ty u₂.ty := by
      rw [← shade_ty G,← e,shade_ty,wipe_ty,par_ty]
    obtain ⟨u₁',u₂',_,_,rfl⟩ := split_par hu
    rw [wipe_par,shade_par,shade_par] at e
    obtain ⟨e₁,e₂⟩ := par_inj.mp e
    obtain ⟨σ₁,σ₂,x₁',y₁',o₁,p₁,q₁,r₁⟩ := i h₁ k₁ e₁ g₁ t₁
    obtain ⟨τ₁,τ₂,x₂',y₂',o₂,p₂,q₂,r₂⟩ := j h₂ k₂ e₂ g₂ t₂
    refine ⟨.pair σ₁ τ₁,.pair σ₂ τ₂,par x₁' x₂',par y₁' y₂',o₁.pair o₂,
      by simp only [wipe_par,shade_par,Mask.pair_left,Mask.pair_right,p₁,p₂],
      by simp only [wipe_par,shade_par,Mask.pair_left,Mask.pair_right,q₁,q₂],fun v h f => ?_⟩
    rw [wipe_par,wipe_par] at h
    obtain ⟨m₁,m₂,n₁,n₂,v₁,v₂,E₁,E₂,rfl,_,o₁,o₂⟩ := h.open (by simp [t₁,t₂]; exact ⟨rfl,rfl⟩)
    obtain ⟨rfl,rfl⟩ := par_inj.mp E₁
    obtain ⟨rfl,rfl⟩ := par_inj.mp E₂
    rw [wipe_par,shade_par,shade_par,r₁ _ o₁ f,r₂ _ o₂ f]

/-! ## Paired marks -/

/-- A slot of the given run with its mark and a mask, and the slot of the new
run in the same place. -/
structure Pair where
  src : Slot
  mark : Bool
  mask : Mask
  dst : Slot

def Pair.old (p : Pair) : Mark := (p.src,p.mark)
def Pair.new (p : Pair) : Mark := (p.dst,p.mark)

/-- The masks of the unmarked slots. -/
def cover (W : List Pair) : List Mask := W.filterMap fun p => if p.mark then none else some p.mask

def Agree (F G : ℕ → ℕ) (W : List Pair) : Prop :=
  ∀ p ∈ W, shade F (wipe p.mask p.src) = shade G p.dst

@[simp] lemma cover_app (V W : List Pair) : cover (V ++ W) = cover V ++ cover W :=
  List.filterMap_append

@[simp] lemma cover_true (x : Slot) (σ : Mask) (y : Slot) (W : List Pair) :
    cover (⟨x,true,σ,y⟩ :: W) = cover W := rfl

@[simp] lemma cover_false (x : Slot) (σ : Mask) (y : Slot) (W : List Pair) :
    cover (⟨x,false,σ,y⟩ :: W) = σ :: cover W := rfl

variable {W V : List Pair}

lemma cover_len (W : List Pair) : (cover W).length = (stay (W.map Pair.old)).length := by
  induction W with
  | nil => rfl
  | cons p W ih =>
    rcases p with ⟨x,_|_,σ,y⟩
    · exact congrArg Nat.succ ih
    · exact ih

lemma Agree.types (h : Agree F G W) :
    ctx (stay (W.map Pair.old)) = ctx (stay (W.map Pair.new)) := by
  induction W with
  | nil => rfl
  | cons p W ih =>
    have i := ih fun q m => h q (List.mem_cons_of_mem _ m)
    have e := h p (List.mem_cons_self ..)
    rcases p with ⟨x,_|_,σ,y⟩
    · refine congrArg₂ List.cons ?_ i
      change x.ty = y.ty
      rw [← wipe_ty σ x,← shade_ty F,e,shade_ty]
    · exact i

lemma pullback {α β γ : Type} {f : α → γ} {g : β → γ} {a : List α} {b : List β}
    (h : a.map f = b.map g) :
    ∃ c : List (α × β), c.map Prod.fst = a ∧ c.map Prod.snd = b ∧ ∀ p ∈ c, f p.1 = g p.2 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons => cases h
  | cons x a ih =>
    cases b with
    | nil => cases h
    | cons y b =>
      obtain ⟨e,h⟩ := List.cons.inj h
      obtain ⟨c,rfl,rfl,k⟩ := ih h
      exact ⟨(x,y) :: c,rfl,rfl,List.forall_mem_cons.mpr ⟨e,k⟩⟩

/-- Two tickets for one pair, one for each run. -/
def Fit₂ (e : (Ticket × Pair) × Ticket) : Prop :=
  Fits e.1.1 ∧ Fits e.2 ∧ e.1.1.1 = e.1.2.old ∧ e.2.1 = e.1.2.new

lemma entries (E : List ((Ticket × Pair) × Ticket)) (h : ∀ e ∈ E, Fit₂ e) (F G : ℕ → ℕ) :
    shades F (wipes (cover (E.map fun e => e.1.2)) (E.filterMap fun e => e.1.1.2)) =
        shades G (E.filterMap fun e => e.2.2) ↔
      ∀ e ∈ E, ∀ x y, e.1.1.2 = some x → e.2.2 = some y →
        shade F (wipe e.1.2.mask x) = shade G y := by
  induction E with
  | nil => simp [cover]
  | cons e E ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp h
    specialize ih h₂
    rw [List.forall_mem_cons,← ih]
    obtain ⟨⟨⟨⟨x,b⟩,o⟩,⟨x₀,b₀,σ,y₀⟩⟩,⟨⟨y,b'⟩,o'⟩⟩ := e
    obtain ⟨i,j,k,k'⟩ := h₁
    change (x,b) = (x₀,b₀) at k
    change (y,b') = (y₀,b₀) at k'
    cases k
    cases k'
    cases o with
    | none =>
      change b = true at i
      subst i
      cases o' with
      | none => simp
      | some y' => exact nomatch j.1
    | some x' =>
      obtain ⟨rfl,_⟩ : b = false ∧ _ := i
      cases o' with
      | none => exact nomatch j
      | some y' =>
        change shade F (wipe σ x') :: _ = shade G y' :: _ ↔ _
        rw [List.cons.injEq]
        exact and_congr_left fun _ => ⟨fun h _ _ a b => by cases a; cases b; exact h,
          fun h => h _ _ rfl rfl⟩

/-- Exchange acts on both runs in the same way. -/
theorem follow_perm {v : Marks} (h : Route w v l m) (e : W.map Pair.old = v) :
    ∃ V : List Pair, V.Perm W ∧ V.map Pair.old = w ∧
      ∀ l', ctx l' = ctx (stay (V.map Pair.new)) →
        ∃ m', Route (V.map Pair.new) (W.map Pair.new) l' m' ∧
          ∀ F G, shades F (wipes (cover V) l) = shades G l' →
            shades F (wipes (cover W) m) = shades G m' := by
  obtain ⟨a,b,p,i,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨C,rfl,rfl,hC⟩ := pullback e.symm
  obtain ⟨D,q,rfl⟩ := lift_perm Prod.fst p.symm rfl
  refine ⟨D.map Prod.snd,(q.map Prod.snd).symm,?_,fun l' hl => ?_⟩
  · rw [List.map_map,List.map_map]
    exact List.map_congr_left fun d m => (hC d (q.mem_iff.mpr m)).symm
  obtain ⟨c,fc,ec,rfl⟩ := get_tickets hl
  rw [List.map_map] at ec
  obtain ⟨E,rfl,rfl,hE⟩ := pullback ec.symm
  obtain ⟨E',r,rfl⟩ := lift_perm Prod.fst q.symm rfl
  have ok : ∀ e ∈ E, Fit₂ e := fun e m =>
    ⟨i _ (List.mem_map_of_mem (List.mem_map_of_mem m)),fc _ (List.mem_map_of_mem m),
      hC _ (q.mem_iff.mpr (List.mem_map_of_mem m)),(hE e m).symm⟩
  have ok' : ∀ e ∈ E', Fit₂ e := fun e m => ok e (r.mem_iff.mpr m)
  refine ⟨(E'.map Prod.snd).filterMap Prod.snd,
    ⟨E.map Prod.snd,E'.map Prod.snd,r.map _,fc,?_,?_,rfl,rfl⟩,fun F G h => ?_⟩
  · simp only [List.map_map]
    exact List.map_congr_left fun e m => (ok e m).2.2.2
  · simp only [List.map_map]
    exact List.map_congr_left fun e m => (ok' e m).2.2.2
  · have k := entries E ok F G
    have k' := entries E' ok' F G
    simp only [List.map_map,List.filterMap_map] at h ⊢
    exact k'.mpr fun e m => k.mp h e (r.mem_iff.mpr m)

/-! ## Rows without marks -/

lemma Fold.unique {d e k k' : Rows} (h : Fold d e k) (h' : Fold d e k') : k = k' := by
  induction h generalizing k' with
  | nil => cases h'; rfl
  | cons a _ ih =>
    cases h' with
    | cons b h' => exact congrArg₂ List.cons (a.unique b) (ih h')

lemma fold_blanks (Δ : Seq) : Fold (blanks (ι:=ℕ) Δ) (blanks Δ) (blanks Δ) := by
  induction Δ with
  | nil => exact .nil
  | cons A Δ ih => exact .cons (add_gap A) ih

lemma fold_right (d : Rows) : Fold d (blanks (ctx d)) d := by
  induction d with
  | nil => exact .nil
  | cons x d ih => exact .cons (.right x) ih

lemma fold_left (d : Rows) : Fold (blanks (ctx d)) d d := by
  induction d with
  | nil => exact .nil
  | cons x d ih => exact .cons (.left x) ih

@[simp] lemma tag_blanks (f : ℕ → ℕ) (Δ : Seq) : tag f (blanks Δ) = blanks Δ := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => exact congrArg _ ih

@[simp] lemma shades_blanks (f : ℕ → ℕ) (Δ : Seq) : shades f (blanks Δ) = blanks Δ := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => exact congrArg _ ih

lemma shades_blank {Δ : Seq} (h : shades F l = blanks Δ) : l = blanks Δ := by
  induction Δ generalizing l with
  | nil => cases l with
    | nil => rfl
    | cons => cases h
  | cons A Δ ih => cases l with
    | nil => cases h
    | cons x l =>
      obtain ⟨a,b⟩ := List.cons.inj h
      exact congrArg₂ List.cons (shade_gap_iff.mp a) (ih b)

/-- The pattern of live leaves, without wires. -/
def zero : ℕ → ℕ := fun _ => 0

lemma ticket_shades {a : List Ticket} (h : ∀ p ∈ a, Fits p) :
    shades zero (a.filterMap Prod.snd) = shades zero (stay (a.map Prod.fst)) ↔
      ∀ p ∈ a, ∀ y, p.2 = some y → shade zero y = shade zero p.1.1 := by
  induction a with
  | nil => simp [stay]
  | cons p a ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp h
    rw [List.forall_mem_cons,← ih h₂]
    obtain ⟨⟨x,b⟩,o⟩ := p
    cases o with
    | none => change b = true at h₁; subst h₁; simp
    | some y =>
      obtain ⟨rfl,_⟩ : b = false ∧ _ := h₁
      change shade zero y :: _ = shade zero x :: _ ↔ _
      rw [List.cons.injEq]
      exact and_congr_left fun _ => ⟨fun h _ a => by cases a; exact h,fun h => h _ rfl⟩

/-- Without marks a run rebuilds the given row and sends nothing. -/
theorem Sweep.ghost (h : Sweep forest R A z f w l k) (q : ∀ x, (x,true) ∉ w) :
    shades zero l = shades zero (stay w) ∧ k = blanks (ctx f) := by
  have tagged (f : ℕ → ℕ) (l : Rows) : shades zero (tag f l) = shades zero l := shades_tag ..
  have fold {k : Rows} (h : Fold (tag even (blanks (ctx f))) (tag odd (blanks (ctx f))) k) :
      k = blanks (ctx f) := by
    rw [tag_blanks,tag_blanks] at h; exact h.unique (fold_blanks _)
  induction h with
  | one | ax => exact ⟨rfl,rfl⟩
  | plugL | plugR => simp at q
  | perm r _ ih =>
    obtain ⟨i,j⟩ := ih fun x m => q x ((Elementary.route_perm r).mem_iff.mp m)
    refine ⟨?_,j⟩
    obtain ⟨a,b,p,fa,rfl,rfl,rfl,rfl⟩ := r
    exact (ticket_shades fun e m => fa e (p.mem_iff.mpr m)).mpr fun e m =>
      (ticket_shades fa).mp i e (p.mem_iff.mpr m)
  | gap B _ ih =>
    obtain ⟨i,j⟩ := ih fun x m => q x (List.mem_cons_of_mem _ m)
    exact ⟨congrArg (List.cons (Cell.gap B)) i,j⟩
  | par _ ih =>
    obtain ⟨i,j⟩ := ih (by simpa using q)
    obtain ⟨a,i⟩ := List.cons.inj i
    obtain ⟨b,i⟩ := List.cons.inj i
    refine ⟨congrArg₂ List.cons ?_ i,j⟩
    change shade zero (Compound.par _ _) = shade zero (Compound.par _ _)
    rw [shade_par,shade_par,a,b]
  | sum e g _ ih =>
    obtain ⟨i,j⟩ := ih (by simpa using q)
    obtain ⟨a,i⟩ := List.cons.inj i
    obtain ⟨b,i⟩ := List.cons.inj i
    exact ⟨congrArg₂ List.cons (shade_add g e a b) i,j⟩
  | split => exact (q _ List.mem_cons_self).elim
  | mix _ _ o i j =>
    obtain ⟨i₁,rfl⟩ := i fun x m => q x (List.mem_append_left _ m)
    obtain ⟨j₁,rfl⟩ := j fun x m => q x (List.mem_append_right _ m)
    obtain ⟨rfl,o⟩ := o
    exact ⟨by simp only [stay_app,shades_app,tagged,i₁,j₁],fold o⟩
  | @tensor a b x y u w t l m d e p k _ _ o i j =>
    obtain ⟨i₁,rfl⟩ := i (by
      intro x m
      exact q x (List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa using m))))
    obtain ⟨j₁,rfl⟩ := j (by
      intro x m
      exact q x (List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa using m))))
    obtain ⟨ex,i₂⟩ := List.cons.inj i₁
    obtain ⟨ey,j₂⟩ := List.cons.inj j₁
    obtain ⟨a',rfl,ha⟩ := hit_shade ex.symm
    obtain ⟨b',rfl,hb⟩ := hit_shade ey.symm
    obtain ⟨p₁,p₂,p₃,p₄,s,c₁,c₂,c₃,c₄,rfl,o⟩ := o
    generalize E : p₁ ++ p₂ ++ (p₃ ++ p₄) = r at s
    cases s with
    | join v v' l₀ m₀ =>
    obtain ⟨E₁,E₂⟩ := List.append_inj E (by simp [ctx_len c₁,ctx_len c₂,tag])
    obtain ⟨rfl,rfl⟩ := List.append_inj E₁ (by simp [ctx_len c₁,tag])
    obtain ⟨rfl,rfl⟩ := List.append_inj E₂ (by simp [ctx_len c₃,tag])
    refine ⟨congrArg₂ List.cons ?_ ?_,fold o⟩
    · have r (g : ℕ → ℕ) (v : Val ℕ) : (⟨(v.rename g).1,dye zero _ (v.rename g).2⟩ : Val ℕ) =
          ⟨v.1,dye zero v.1 v.2⟩ := Cell.hit.inj (shade_rename zero g (hit v))
      rw [shade_and]
      change _ = shade zero (hit (Perm.andVal a b))
      rw [shade_and,r,r,ha,hb]
    · change shades zero (tag even l ++ tag odd m) = shades zero (stay (w ++ t))
      rw [stay_app,shades_app,shades_app,tagged,tagged]
      exact congrArg₂ (· ++ ·) i₂ j₂
  | fire => exact (q _ List.mem_cons_self).elim

/-! ## Padding -/

lemma Sweep.pad_left (h : Sweep forest R A z f w l k) (Δ : Seq) :
    Sweep forest R A z f (quiet (blanks Δ) ++ w) (blanks Δ ++ l) k := by
  induction Δ with
  | nil => exact h
  | cons B Δ ih => exact .gap B ih

lemma Sweep.pad_right (h : Sweep forest R A z f w l k) (e : ctx l = ctx (stay w)) (Δ : Seq) :
    Sweep forest R A z f (w ++ quiet (blanks Δ)) (l ++ blanks Δ) k := by
  obtain ⟨a,fa,ea,la⟩ := get_tickets e
  obtain ⟨b,fb,eb,lb⟩ := get_tickets (l:=blanks Δ) (w:=quiet (blanks Δ)) (by simp)
  refine .perm ⟨b ++ a,a ++ b,List.perm_append_comm,?_,?_,?_,?_,?_⟩ (h.pad_left Δ)
  · exact fun p m => (List.mem_append.mp m).elim (fb p) (fa p)
  all_goals simp only [List.map_append,List.filterMap_append,ea,la,eb,lb]

/-! ## Truth leaves with several wires -/

/-- A single truth leaf may carry any number of wires. -/
lemma thick (z : Slot) (f : Rows) (r : Tree ℕ top) : ∃ c : Tree ℕ top,
    Sweep forest R A z f [(hit ⟨top,r⟩,false)] [hit ⟨top,c⟩] (blanks (ctx f)) := by
  change Expansion ℕ at r
  obtain ⟨q,rfl⟩ := Perm.Bracket.ofExpansion r
  induction q with
  | leaf i => exact ⟨_,.one i⟩
  | node p q i j =>
    obtain ⟨c₁,h₁⟩ := i
    obtain ⟨c₂,h₂⟩ := j
    refine ⟨_,.sum (AddCell.plus top p.total q.total)
      (AddCell.plus top (Tree.rename even top c₁) (Tree.rename odd top c₂))
      (.mix h₁ h₂ ⟨rfl,?_⟩)⟩
    rw [tag_blanks,tag_blanks]
    exact fold_blanks _

/-! ## Repeating a run -/

lemma atom_shade {n : ℕ} {b : Bool} {i : ℕ} (h : shade F (hit (atom n b i)) = shade G x) :
    ∃ j, x = hit (atom n b j) ∧ G j = F i := by
  obtain ⟨⟨D,s⟩,rfl,e⟩ := hit_shade h
  cases congrArg Sigma.fst e
  have e := congrArg Expansion.terms (eq_of_heq (Sigma.mk.inj e).2)
  change Multiset.map F {i} = Multiset.map G (Expansion.terms (α:=ℕ) s) at e
  rw [Multiset.map_singleton] at e
  obtain ⟨j,hj,r⟩ := Multiset.map_eq_singleton.mp e.symm
  exact ⟨j,congrArg (fun t : Expansion ℕ => hit ⟨lit n b,t⟩) (exp_ext hj),r⟩

lemma and_shade {a b : Val ℕ} (h : shade F (hit (Perm.andVal a b)) = shade G x) :
    ∃ c d : Val ℕ, x = hit (Perm.andVal c d) ∧ shade F (hit a) = shade G (hit c) ∧
      shade F (hit b) = shade G (hit d) := by
  obtain ⟨A,s⟩ := a
  obtain ⟨B,t⟩ := b
  obtain ⟨⟨D,q⟩,rfl,e⟩ := hit_shade h
  cases congrArg Sigma.fst e
  have e := congrArg Expansion.terms (eq_of_heq (Sigma.mk.inj e).2)
  change Multiset.map (fun t : Tree ℕ A × Tree ℕ B => (dye F A t.1,dye F B t.2)) {(s,t)} =
    Multiset.map (fun t : Tree ℕ A × Tree ℕ B => (dye G A t.1,dye G B t.2))
      (Expansion.terms (α:=Tree ℕ A × Tree ℕ B) q) at e
  rw [Multiset.map_singleton] at e
  obtain ⟨⟨s',t'⟩,hj,r⟩ := Multiset.map_eq_singleton.mp e.symm
  exact ⟨⟨A,s'⟩,⟨B,t'⟩,
    congrArg (fun t : Expansion (Tree ℕ A × Tree ℕ B) => hit ⟨conj A B,t⟩) (exp_ext hj),
    congrArg (fun t => hit ⟨A,t⟩) (congrArg Prod.fst r).symm,
    congrArg (fun t => hit ⟨B,t⟩) (congrArg Prod.snd r).symm⟩

lemma par_val : (par x y).val = none ↔ x.val = none ∧ y.val = none := by
  cases x <;> cases y <;> simp [par,Cell.val]

lemma pair_cons {m : Mark} (h : W.map Pair.old = m :: w) :
    ∃ σ y V, W = ⟨m.1,m.2,σ,y⟩ :: V ∧ V.map Pair.old = w := by
  cases W with
  | nil => cases h
  | cons p V =>
    obtain ⟨a,b⟩ := List.cons.inj h
    exact ⟨p.mask,p.dst,V,by rw [← a]; rfl,b⟩

lemma dead_row (q : Agree F G W) (n : ∀ p ∈ W, p.dst.val = none)
    (nm : ∀ p ∈ W, p.mark = false) :
    wipes (cover W) (stay (W.map Pair.old)) = blanks (ctx (stay (W.map Pair.old))) ∧
      W.map Pair.new = quiet (blanks (ctx (stay (W.map Pair.old)))) := by
  induction W with
  | nil => exact ⟨rfl,rfl⟩
  | cons p W ih =>
    obtain ⟨i,j⟩ := ih (fun p m => q p (List.mem_cons_of_mem _ m))
      (fun p m => n p (List.mem_cons_of_mem _ m)) (fun p m => nm p (List.mem_cons_of_mem _ m))
    have q := q p (List.mem_cons_self ..)
    have n := n p (List.mem_cons_self ..)
    have nm := nm p (List.mem_cons_self ..)
    rcases p with ⟨x,b,σ,y⟩
    change b = false at nm
    subst nm
    cases y with
    | hit => cases n
    | gap B =>
      have e : wipe σ x = gap B := shade_gap_iff.mp q
      have t : x.ty = B := by rw [← wipe_ty σ x,e]; rfl
      exact ⟨congrArg₂ List.cons (e.trans (congrArg gap t.symm)) i,
        congrArg₂ List.cons (congrArg (fun B => (gap B,false)) t.symm) j⟩

/-- A run on slots which are all blanked rebuilds blanked slots and sends
nothing. -/
lemma dead_run (nd : ∀ B C, A ≠ disj B C) (nt : A ≠ top)
    (h : Sweep forest R A z f (W.map Pair.old) l k) (e : ctx l = ctx (stay (W.map Pair.old)))
    (q : Agree F G W) (n : ∀ p ∈ W, p.dst.val = none) :
    wipes (cover W) l = blanks (ctx l) ∧ k = blanks (ctx f) ∧
      W.map Pair.new = quiet (blanks (ctx l)) := by
  have nm : ∀ p ∈ W, p.mark = false := by
    intro p m
    by_contra t
    have t : p.mark = true := by simpa using t
    have m' : (p.src,true) ∈ W.map Pair.old := List.mem_map.mpr ⟨p,m,by rw [Pair.old,t]⟩
    obtain ⟨ty,live⟩ := Elementary.return_proper h _ m'
    have q := q p m
    rw [wipe_solid (by rw [ty]; exact nd) (by rw [ty]; exact nt)] at q
    exact live (shade_none.mp (by rw [q]; exact shade_none.mpr (n p m)))
  obtain ⟨i,j⟩ := h.ghost fun x m => by
    obtain ⟨p,m,e⟩ := List.mem_map.mp m
    exact Bool.noConfusion ((nm p m).symm.trans (congrArg Prod.snd e))
  obtain ⟨u,v⟩ := dead_row q n nm
  refine ⟨?_,j,by rw [e]; exact v⟩
  apply shades_blank (F:=zero)
  rw [shades_wipes,i,← shades_wipes,u,shades_blanks,e]

theorem Sweep.follow (r : Faithful R) (sf : Safe R) (h : Sweep forest R A z f w l k)
    (a : z.ty = A.dual) (nd : ∀ B C, A ≠ disj B C) (nt : A ≠ top)
    (o : Sound (z :: f)) (o' : Sound (z' :: f')) (nf : τ.length = f.length)
    (kz : Akin (z :: wipes τ f) (z' :: f')) :
    ∀ W : List Pair, W.map Pair.old = w → ∀ F G : ℕ → ℕ, Function.Injective F →
      Function.Injective G → Agree F G W → (∃ p ∈ W, p.dst.val ≠ none) →
        ∃ l' k', Sweep forest R A z' f' (W.map Pair.new) l' k' ∧
          Akin (wipes (cover W) l ++ wipes τ k) (l' ++ k') := by
  obtain ⟨hz,hf⟩ := kz.wiped
  have a' : z'.ty = A.dual := hz ▸ a
  have ok {w l k} (h : Sweep forest R A z f w l k) := h.safe sf a o
  have ok' {w l k} (h : Sweep forest R A z' f' w l k) := h.safe sf a' o'
  have same {V : List Pair} {l l' k k' : Rows} {F G : ℕ → ℕ}
      (h : Sweep forest R A z f (V.map Pair.old) l k)
      (h' : Sweep forest R A z' f' (V.map Pair.new) l' k') (q : Agree F G V) : ctx l = ctx l' :=
    (ok h).1.trans (q.types.trans (ok' h').1.symm)
  have size {V : List Pair} {l k : Rows} (h : Sweep forest R A z f (V.map Pair.old) l k) :
      (cover V).length = l.length := (cover_len V).trans (ctx_len (ok h).1).symm
  induction h with
  | one i =>
    intro W e F G hF hG q live
    obtain ⟨σ,y,V,rfl,e₁⟩ := pair_cons e
    cases List.map_eq_nil_iff.mp e₁
    have q := q _ (List.mem_cons_self ..)
    obtain ⟨p,m,live⟩ := live
    cases List.mem_singleton.mp m
    cases y with
    | gap => exact (live rfl).elim
    | hit y =>
      obtain ⟨D,s⟩ := y
      have t : top = D := by
        have := congrArg Cell.ty q
        rwa [shade_ty,shade_ty,wipe_ty] at this
      subst t
      obtain ⟨c,g⟩ := thick (R:=R) (A:=A) z' f' s
      refine ⟨_,_,g,F,G,hF,hG,?_⟩
      rw [wipes_blanks,hf,shades_app,shades_app,shades_blanks,shades_blanks]
      exact congrArg (fun x => [x] ++ blanks (ctx f')) q
  | ax n i =>
    intro W e F G hF hG q _
    obtain ⟨σ₁,y₁,V,rfl,e₁⟩ := pair_cons e
    obtain ⟨σ₂,y₂,V,rfl,e₂⟩ := pair_cons e₁
    cases List.map_eq_nil_iff.mp e₂
    have q₁ : shade F (hit (atom n false i)) = shade G y₁ := q _ (List.mem_cons_self ..)
    have q₂ : shade F (hit (atom n true i)) = shade G y₂ :=
      q _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨j₁,rfl,g₁⟩ := atom_shade q₁
    obtain ⟨j₂,rfl,g₂⟩ := atom_shade q₂
    cases hG (g₁.trans g₂.symm)
    refine ⟨_,_,.ax n j₁,F,G,hF,hG,?_⟩
    rw [wipes_blanks,hf,shades_app,shades_app,shades_blanks,shades_blanks]
    exact congrArg₂ (fun x y => [x,y] ++ blanks (ctx f')) q₁ q₂
  | @plugL n i g =>
    intro W e F G hF hG q _
    obtain ⟨σ₁,y₁,V,rfl,e₁⟩ := pair_cons e
    obtain ⟨σ₂,y₂,V,rfl,e₂⟩ := pair_cons e₁
    cases List.map_eq_nil_iff.mp e₂
    have q₁ : shade F (hit (atom n false i)) = shade G y₁ := q _ (List.mem_cons_self ..)
    have q₂ : shade F (hit (atom n true i)) = shade G y₂ :=
      q _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨j₁,rfl,g₁⟩ := atom_shade q₁
    obtain ⟨j₂,rfl,g₂⟩ := atom_shade q₂
    cases hG (g₁.trans g₂.symm)
    refine ⟨_,_,.plugL j₁ g,?_⟩
    have w : wipe σ₂ z = z := by
      subst g; exact wipe_solid (by rw [a]; exact fun _ _ h => nomatch h) (by rw [a]; exact fun h => nomatch h)
    change Akin (wipe σ₂ z :: wipes τ f) (z' :: f')
    rwa [w]
  | @plugR n i g =>
    intro W e F G hF hG q _
    obtain ⟨σ₁,y₁,V,rfl,e₁⟩ := pair_cons e
    obtain ⟨σ₂,y₂,V,rfl,e₂⟩ := pair_cons e₁
    cases List.map_eq_nil_iff.mp e₂
    have q₁ : shade F (hit (atom n false i)) = shade G y₁ := q _ (List.mem_cons_self ..)
    have q₂ : shade F (hit (atom n true i)) = shade G y₂ :=
      q _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨j₁,rfl,g₁⟩ := atom_shade q₁
    obtain ⟨j₂,rfl,g₂⟩ := atom_shade q₂
    cases hG (g₁.trans g₂.symm)
    refine ⟨_,_,.plugR j₁ g,?_⟩
    have w : wipe σ₁ z = z := by
      subst g; exact wipe_solid (by rw [a]; exact fun _ _ h => nomatch h) (by rw [a]; exact fun h => nomatch h)
    change Akin (wipe σ₁ z :: wipes τ f) (z' :: f')
    rwa [w]
  | perm g h ih =>
    intro W e F G hF hG q live
    obtain ⟨V,pv,ev,K⟩ := follow_perm g e
    have qV : Agree F G V := fun p m => q p (pv.mem_iff.mp m)
    obtain ⟨l',k',h',φ,ψ,hφ,hψ,E⟩ := ih V ev F G hF hG qV
      (live.imp fun p m => ⟨pv.mem_iff.mpr m.1,m.2⟩)
    obtain ⟨m',g',K⟩ := K l' (ok' h').1
    subst ev
    obtain ⟨E₁,E₂⟩ := shades_split E (by rw [wipes_ctx]; exact same h h' qV)
    exact ⟨m',k',.perm g' h',φ,ψ,hφ,hψ,by rw [shades_app,shades_app,K φ ψ E₁,E₂]⟩
  | gap B h ih =>
    intro W e F G hF hG q live
    obtain ⟨σ,y,V,rfl,e₁⟩ := pair_cons e
    cases gap_shade (q _ (List.mem_cons_self ..))
    obtain ⟨p,m,live⟩ := live
    obtain ⟨l',k',h',φ,ψ,hφ,hψ,E⟩ := ih V e₁ F G hF hG
      (fun p m => q p (List.mem_cons_of_mem _ m)) (by
        rcases List.mem_cons.mp m with rfl|m
        · exact (live rfl).elim
        · exact ⟨p,m,live⟩)
    exact ⟨Cell.gap B :: l',k',.gap B h',φ,ψ,hφ,hψ,congrArg (List.cons (Cell.gap B)) E⟩
  | @par x y a b w l d h ih =>
    intro W e F G hF hG q live
    obtain ⟨σ,u,V,rfl,e₁⟩ := pair_cons e
    subst e₁
    have q₀ : shade F (wipe σ (Compound.par x y)) = shade G u := q _ (List.mem_cons_self ..)
    have hu : u.ty = disj x.ty y.ty := by rw [← shade_ty G,← q₀,shade_ty,wipe_ty,par_ty]
    obtain ⟨x',y',_,_,rfl⟩ := split_par hu
    rw [wipe_par,shade_par,shade_par] at q₀
    obtain ⟨q₁,q₂⟩ := par_inj.mp q₀
    have qV : Agree F G (⟨x,false,σ.on false,x'⟩ :: ⟨y,false,σ.on true,y'⟩ :: V) :=
      List.forall_mem_cons.mpr ⟨q₁,List.forall_mem_cons.mpr
        ⟨q₂,fun p m => q p (List.mem_cons_of_mem _ m)⟩⟩
    obtain ⟨L,k',h',φ,ψ,hφ,hψ,E⟩ := ih _ rfl F G hF hG qV (by
      obtain ⟨p,m,live⟩ := live
      rcases List.mem_cons.mp m with rfl|m
      · by_cases v : x'.val = none
        · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),fun v' => live ?_⟩
          exact par_val.mpr ⟨v,v'⟩
        · exact ⟨_,List.mem_cons_self ..,v⟩
      · exact ⟨p,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m),live⟩)
    obtain ⟨a',L,rfl,_,tL⟩ := cons_ctx (ok' h').1
    obtain ⟨b',l',rfl,_,_⟩ := cons_ctx tL
    refine ⟨_,k',.par h',φ,ψ,hφ,hψ,?_⟩
    obtain ⟨E₁,E⟩ := List.cons.inj E
    obtain ⟨E₂,E⟩ := List.cons.inj E
    refine congrArg₂ List.cons ?_ E
    change shade φ (wipe σ (Compound.par a b)) = shade ψ (Compound.par a' b')
    rw [wipe_par,shade_par,shade_par,E₁,E₂]
  | @sum x y u a b c w l d g₁ g₂ h ih =>
    intro W e F G hF hG q live
    obtain ⟨σ,u',V,rfl,e₁⟩ := pair_cons e
    subst e₁
    have t := (ok h).1
    obtain ⟨tx,t⟩ := List.cons.inj t
    obtain ⟨σ₁,σ₂,x',y',g',q₁,q₂,K⟩ := share g₁ g₂ tx (q _ (List.mem_cons_self ..))
    have qV : Agree F G (⟨x,false,σ₁,x'⟩ :: ⟨y,false,σ₂,y'⟩ :: V) :=
      List.forall_mem_cons.mpr ⟨q₁,List.forall_mem_cons.mpr
        ⟨q₂,fun p m => q p (List.mem_cons_of_mem _ m)⟩⟩
    obtain ⟨L,k',h',φ,ψ,hφ,hψ,E⟩ := ih _ rfl F G hF hG qV (by
      obtain ⟨p,m,live⟩ := live
      rcases List.mem_cons.mp m with rfl|m
      · by_cases v : x'.val = none
        · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),fun v' => live ?_⟩
          cases g' <;> first | exact v' | exact v | cases v
        · exact ⟨_,List.mem_cons_self ..,v⟩
      · exact ⟨p,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m),live⟩)
    obtain ⟨a',L,rfl,ta,tL⟩ := cons_ctx (ok' h').1
    obtain ⟨b',l',rfl,tb,_⟩ := cons_ctx tL
    obtain ⟨c',g₃⟩ := AddCell.exists (x:=a') (y:=b') (ta.trans (g'.types.1.trans tb.symm))
    refine ⟨_,k',.sum g' g₃ h',φ,ψ,hφ,hψ,?_⟩
    obtain ⟨E₁,E⟩ := List.cons.inj E
    obtain ⟨E₂,E⟩ := List.cons.inj E
    obtain ⟨v,g₄⟩ := AddCell.exists (x:=wipe σ₁ a) (y:=wipe σ₂ b)
      (by rw [wipe_ty,wipe_ty]; exact g₂.types.1)
    exact congrArg₂ List.cons ((K v g₄ φ).symm.trans (shade_add g₄ g₃ E₁ E₂)) E
  | @split x y u w l d g h ih =>
    intro W e F G hF hG q live
    obtain ⟨σ,u',V,rfl,e₁⟩ := pair_cons e
    subst e₁
    obtain ⟨σ₁,σ₂,x',y',g',q₁,q₂,_⟩ := share g (add_gap x.ty) rfl (q _ (List.mem_cons_self ..))
    have qV : Agree F G (⟨x,true,σ₁,x'⟩ :: ⟨y,true,σ₂,y'⟩ :: V) :=
      List.forall_mem_cons.mpr ⟨q₁,List.forall_mem_cons.mpr
        ⟨q₂,fun p m => q p (List.mem_cons_of_mem _ m)⟩⟩
    obtain ⟨l',k',h',E⟩ := ih _ rfl F G hF hG qV (by
      obtain ⟨p,m,live⟩ := live
      rcases List.mem_cons.mp m with rfl|m
      · by_cases v : x'.val = none
        · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),fun v' => live ?_⟩
          cases g' <;> first | exact v' | exact v | cases v
        · exact ⟨_,List.mem_cons_self ..,v⟩
      · exact ⟨p,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m),live⟩)
    exact ⟨l',k',.split g' h',E⟩
  | @mix w t l m d e p k h₁ h₂ g i j =>
    intro W E F G hF hG q live
    obtain ⟨V₁,V₂,rfl,e₁,e₂⟩ := List.map_eq_append_iff.mp E
    subst e₁ e₂
    have q₁ : Agree F G V₁ := fun p m => q p (List.mem_append_left _ m)
    have q₂ : Agree F G V₂ := fun p m => q p (List.mem_append_right _ m)
    have n₁ := size h₁
    rw [cover_app,List.map_append]
    by_cases v₁ : ∃ p ∈ V₁, p.dst.val ≠ none
    · obtain ⟨l',d',h₁',K₁⟩ := i _ rfl F G hF hG q₁ v₁
      by_cases v₂ : ∃ p ∈ V₂, p.dst.val ≠ none
      · obtain ⟨m',e',h₂',K₂⟩ := j _ rfl F G hF hG q₂ v₂
        obtain ⟨p',k',g'⟩ := Parallel.total l' m' (d:=d') (e:=e')
          ((ok' h₁').2.1.trans (ok' h₂').2.1.symm)
        exact ⟨p',k',.mix h₁' h₂' g',g.akin g' n₁ K₁ K₂ (same h₁ h₁' q₁) (same h₂ h₂' q₂)⟩
      · obtain ⟨u₁,rfl,u₂⟩ := dead_run nd nt h₂ (ok h₂).1 q₂ (by simpa using v₂)
        obtain ⟨rfl,g⟩ := g
        rw [tag_blanks] at g
        cases g.unique (by have := fold_right (tag even d); rwa [ctx_tag,(ok h₁).2.1] at this)
        obtain ⟨φ,ψ,hφ,hψ,E⟩ := K₁
        obtain ⟨E₁,E₂⟩ := shades_split E (by rw [wipes_ctx]; exact same h₁ h₁' q₁)
        refine ⟨_,_,by rw [u₂]; exact h₁'.pad_right (ok' h₁').1 (ctx m),
          blend φ id,blend ψ id ∘ even,blend_inj hφ Function.injective_id,
          (blend_inj hψ Function.injective_id).comp inj_even,?_⟩
        rw [wipes_app (by simpa [tag] using n₁),wipes_tag (cover V₂),u₁,tag_blanks]
        simp only [shades_app,shades_blanks]
        rw [shades_even (g₁:=id) E₁,shades_even (g₁:=id) E₂,shades_tag,shades_tag]
    · obtain ⟨u₁,rfl,u₂⟩ := dead_run nd nt h₁ (ok h₁).1 q₁ (by simpa using v₁)
      obtain ⟨m',e',h₂',K₂⟩ := j _ rfl F G hF hG q₂ (by
        obtain ⟨p,m,v⟩ := live
        rcases List.mem_append.mp m with m|m
        · exact (v₁ ⟨p,m,v⟩).elim
        · exact ⟨p,m,v⟩)
      obtain ⟨rfl,g⟩ := g
      rw [tag_blanks] at g
      cases g.unique (by have := fold_left (tag odd e); rwa [ctx_tag,(ok h₂).2.1] at this)
      obtain ⟨φ,ψ,hφ,hψ,E⟩ := K₂
      obtain ⟨E₁,E₂⟩ := shades_split E (by rw [wipes_ctx]; exact same h₂ h₂' q₂)
      refine ⟨_,_,by rw [u₂]; exact h₂'.pad_left (ctx l),
        blend id φ,blend id ψ ∘ odd,blend_inj Function.injective_id hφ,
        (blend_inj Function.injective_id hψ).comp inj_odd,?_⟩
      rw [wipes_app (by simpa [tag] using n₁),wipes_tag (cover V₁),u₁,tag_blanks]
      simp only [shades_app,shades_blanks]
      rw [shades_odd (f₁:=id) E₁,shades_odd (f₁:=id) E₂,shades_tag,shades_tag]
  | @tensor a₀ b₀ x y u w t l m d e p k h₁ h₂ g i j =>
    intro W E F G hF hG q live
    obtain ⟨σ,u₀,V,rfl,E₀⟩ := pair_cons E
    obtain ⟨V₁,V₂,rfl,e₁,e₂⟩ := List.map_eq_append_iff.mp E₀
    subst e₁ e₂
    have q₀ : shade F (wipe σ (hit (Perm.andVal a₀ b₀))) = shade G u₀ :=
      q _ (List.mem_cons_self ..)
    rw [wipe_and] at q₀
    obtain ⟨a₁,b₁,rfl,qa,qb⟩ := and_shade q₀
    have q₁ : Agree F G (⟨hit a₀,false,Mask.none,hit a₁⟩ :: V₁) :=
      List.forall_mem_cons.mpr ⟨by rw [wipe_none]; exact qa,
        fun p m => q p (List.mem_cons_of_mem _ (List.mem_append_left _ m))⟩
    have q₂ : Agree F G (⟨hit b₀,false,Mask.none,hit b₁⟩ :: V₂) :=
      List.forall_mem_cons.mpr ⟨by rw [wipe_none]; exact qb,
        fun p m => q p (List.mem_cons_of_mem _ (List.mem_append_right _ m))⟩
    obtain ⟨L₁,d',h₁',K₁⟩ := i _ rfl F G hF hG q₁
      ⟨_,List.mem_cons_self ..,Option.some_ne_none _⟩
    obtain ⟨L₂,e',h₂',K₂⟩ := j _ rfl F G hF hG q₂
      ⟨_,List.mem_cons_self ..,Option.some_ne_none _⟩
    obtain ⟨x',l',rfl,_,_⟩ := cons_ctx (ok' h₁').1
    obtain ⟨y',m',rfl,_,_⟩ := cons_ctx (ok' h₂').1
    have n₁ := size (V:=⟨hit a₀,false,Mask.none,hit a₁⟩ :: V₁) h₁
    have n₂ := size (V:=⟨hit b₀,false,Mask.none,hit b₁⟩ :: V₂) h₂
    have t₁ := (List.cons.inj (same (V:=⟨hit a₀,false,Mask.none,hit a₁⟩ :: V₁) h₁ h₁' q₁)).2
    have t₂ := (List.cons.inj (same (V:=⟨hit b₀,false,Mask.none,hit b₁⟩ :: V₂) h₂ h₂' q₂)).2
    obtain ⟨u',p',k',g'⟩ := Rejoin.total x' y' l' m' (d:=d') (e:=e')
      ((ok' h₁').2.1.trans (ok' h₂').2.1.symm)
    rw [List.map_cons,List.map_append]
    refine ⟨u' :: p',k',.tensor h₁' h₂' g',?_⟩
    simp only [cover_false,wipes_cons,wipe_none,List.cons_append] at K₁ K₂
    have K := g.akin g' (ok h₁).2.2 (ok h₂).2.2 (ok' h₁').2.2 (ok' h₂').2.2
      (Nat.succ.inj n₁) (Nat.succ.inj n₂) (nf.trans (ctx_len (ok h₁).2.1).symm)
      ((ok h₁).2.1.trans (ok h₂).2.1.symm) K₁ K₂ t₁ t₂
    have tu := (g.safe (ok h₁).2.2 (ok h₂).2.2).1
    have wu : wipe σ u = u := wipe_solid (by rw [tu]; exact fun _ _ h => nomatch h)
      (by rw [tu]; exact fun h => nomatch h)
    change Akin (wipe σ u :: (wipes (cover (V₁ ++ V₂)) p ++ wipes τ k)) (u' :: (p' ++ k'))
    rw [wu,cover_app]
    exact K
  | @fire a₀ b₀ x y w t l m d e p k eq h₁ h₂ g i j =>
    intro W E F G hF hG q live
    obtain ⟨σ,u₀,V,rfl,E₀⟩ := pair_cons E
    obtain ⟨V₁,V₂,rfl,e₁,e₂⟩ := List.map_eq_append_iff.mp E₀
    subst e₁ e₂
    have q₀ : shade F (wipe σ (hit (Perm.andVal a₀ b₀))) = shade G u₀ :=
      q _ (List.mem_cons_self ..)
    rw [wipe_and] at q₀
    obtain ⟨a₁,b₁,rfl,qa,qb⟩ := and_shade q₀
    have q₁ : Agree F G (⟨hit a₀,false,Mask.none,hit a₁⟩ :: V₁) :=
      List.forall_mem_cons.mpr ⟨by rw [wipe_none]; exact qa,
        fun p m => q p (List.mem_cons_of_mem _ (List.mem_append_left _ m))⟩
    have q₂ : Agree F G (⟨hit b₀,false,Mask.none,hit b₁⟩ :: V₂) :=
      List.forall_mem_cons.mpr ⟨by rw [wipe_none]; exact qb,
        fun p m => q p (List.mem_cons_of_mem _ (List.mem_append_right _ m))⟩
    obtain ⟨L₁,d',h₁',K₁⟩ := i _ rfl F G hF hG q₁
      ⟨_,List.mem_cons_self ..,Option.some_ne_none _⟩
    obtain ⟨L₂,e',h₂',K₂⟩ := j _ rfl F G hF hG q₂
      ⟨_,List.mem_cons_self ..,Option.some_ne_none _⟩
    obtain ⟨x',l',rfl,_,_⟩ := cons_ctx (ok' h₁').1
    obtain ⟨y',m',rfl,_,_⟩ := cons_ctx (ok' h₂').1
    have n₁ := size (V:=⟨hit a₀,false,Mask.none,hit a₁⟩ :: V₁) h₁
    have n₂ := size (V:=⟨hit b₀,false,Mask.none,hit b₁⟩ :: V₂) h₂
    have t₁ := (List.cons.inj (same (V:=⟨hit a₀,false,Mask.none,hit a₁⟩ :: V₁) h₁ h₁' q₁)).2
    have t₂ := (List.cons.inj (same (V:=⟨hit b₀,false,Mask.none,hit b₁⟩ :: V₂) h₂ h₂' q₂)).2
    simp only [cover_false,wipes_cons,wipe_none,List.cons_append] at K₁ K₂
    have tx : x.ty = a₀.1 := (List.cons.inj (ok h₁).1).1
    have ty : y.ty = b₀.1 := (List.cons.inj (ok h₂).1).1
    obtain ⟨p',k',g',K⟩ := g.akin r sf (by rw [a,← eq,tx,ty])
      (ok h₁).2.2 (ok h₂).2.2 o (ok' h₁').2.2 (ok' h₂').2.2 o'
      (Nat.succ.inj n₁) (Nat.succ.inj n₂) nf (ok h₁).2.1 (ok h₂).2.1 t₁ t₂ K₁ K₂ kz
    have eq' : conj a₁.1 b₁.1 = A := by
      have ta : a₀.1 = a₁.1 := congrArg Cell.ty qa
      have tb : b₀.1 = b₁.1 := congrArg Cell.ty qb
      rw [← ta,← tb,eq]
    rw [List.map_cons,List.map_append]
    refine ⟨p',k',.fire eq' h₁' h₂' g',?_⟩
    change Akin (wipes (cover (V₁ ++ V₂)) p ++ wipes τ k) (p' ++ k')
    rw [cover_app]
    exact K

/-! ## Induction on the rank -/

/-- Unmarked slots with given masks, and the slots of the new run. -/
def still : List Mask → Rows → Rows → List Pair
  | σ :: s,x :: l,y :: m => ⟨x,false,σ,y⟩ :: still s l m
  | _,_,_ => []

lemma still_spec (h : s.length = l.length) (e : shades F (wipes s l) = shades G l') :
    (still s l l').map Pair.old = quiet l ∧ (still s l l').map Pair.new = quiet l' ∧
      cover (still s l l') = s ∧ Agree F G (still s l l') := by
  induction l generalizing s l' with
  | nil =>
    cases List.length_eq_zero_iff.mp h
    cases l' with
    | nil => exact ⟨rfl,rfl,rfl,fun _ m => nomatch m⟩
    | cons => cases e
  | cons x l ih =>
    cases s with
    | nil => cases h
    | cons σ s =>
      cases l' with
      | nil => cases e
      | cons y l' =>
        obtain ⟨e₁,e₂⟩ := List.cons.inj e
        obtain ⟨a,b,c,d⟩ := ih (Nat.succ.inj h) e₂
        exact ⟨congrArg (List.cons _) a,congrArg (List.cons _) b,congrArg (List.cons σ) c,
          List.forall_mem_cons.mpr ⟨e₁,d⟩⟩

lemma positive_solid {A : Formula} (h : Positive A) (B C : Formula) : A ≠ disj B C := by
  rintro rfl; exact h

/-- One receiving proof with a live cut slot on both sides. -/
theorem Receive.akin (r : Faithful R) (sf : Safe R) (h : Receive forest R x l y m p q)
    (vx : x.val ≠ none) (vy : y.val ≠ none) (a : y.ty = x.ty.dual)
    (j : Sound (y :: m)) (j' : Sound (y' :: m')) (n : s.length = l.length)
    (n' : t.length = m.length) (kx : Akin (x :: wipes s l) (x' :: l'))
    (ky : Akin (y :: wipes t m) (y' :: m')) :
    ∃ p' q', Receive forest R x' l' y' m' p' q' ∧ Akin (wipes s p ++ wipes t q) (p' ++ q') := by
  obtain ⟨pos,h⟩ := h
  have nt : x.ty ≠ top := by
    intro e
    rw [e] at a
    rcases y with B|⟨B,v⟩
    · exact vy rfl
    · change B = bot at a; subst a; exact Empty.elim v
  obtain ⟨tx,_⟩ := kx.wiped
  obtain ⟨F,G,hF,hG,E⟩ := kx
  obtain ⟨E₁,E₂⟩ := List.cons.inj E
  obtain ⟨i₁,i₂,i₃,i₄⟩ := still_spec n E₂
  obtain ⟨p',q',h',K⟩ := h.follow r sf a (positive_solid pos) nt j j' n' ky
    (⟨x,true,Mask.none,x'⟩ :: still s l l') (congrArg (List.cons (x,true)) i₁) F G hF hG
    (List.forall_mem_cons.mpr ⟨by rw [wipe_none]; exact E₁,i₄⟩)
    ⟨_,List.mem_cons_self ..,fun v => vx (shade_none.mp (by
      rw [show shade F x = shade G x' from E₁]; exact shade_none.mpr v))⟩
  rw [List.map_cons,i₂,tx] at h'
  rw [cover_true,i₃] at K
  exact ⟨p',q',⟨tx ▸ pos,h'⟩,K⟩

lemma live_shade (h : shade F x = shade G y) (v : x.val ≠ none) : y.val ≠ none :=
  fun w => v (shade_none.mp (by rw [h]; exact shade_none.mpr w))

lemma Akin.live (h : Akin (x :: l) (x' :: l')) (v : x.val ≠ none) : x'.val ≠ none := by
  obtain ⟨F,G,_,_,E⟩ := h
  exact live_shade (List.cons.inj E).1 v

theorem Round.faithful (r : Faithful R) (sf : Safe R) : Faithful (Round forest R) := by
  intro x l y m p q h a i j s t x' l' y' m' n n' i' j' kx ky
  obtain ⟨tx,tl⟩ := kx.wiped
  obtain ⟨ty,tm⟩ := ky.wiped
  cases h with
  | erase h =>
    cases h with
    | left A l y m =>
      obtain ⟨F,G,hF,hG,E⟩ := kx
      obtain ⟨E₁,E₂⟩ := List.cons.inj E
      cases gap_shade E₁
      refine ⟨_,_,.erase (.left A l' y' m'),F,G,hF,hG,?_⟩
      rw [wipes_blanks,shades_app,shades_app,shades_blanks,shades_blanks,tm]
      exact congrArg (· ++ blanks (ctx m')) E₂
    | right x l B m =>
      obtain ⟨F,G,hF,hG,E⟩ := ky
      obtain ⟨E₁,E₂⟩ := List.cons.inj E
      cases gap_shade E₁
      refine ⟨_,_,.erase (.right x' l' B m'),F,G,hF,hG,?_⟩
      rw [wipes_blanks,shades_app,shades_app,shades_blanks,shades_blanks,tl]
      exact congrArg (blanks (ctx l') ++ ·) E₂
  | left vx vy h =>
    obtain ⟨p',q',h',K⟩ := h.akin r sf vx vy a j j' n n' kx ky
    exact ⟨p',q',.left (kx.live vx) (ky.live vy) h',K⟩
  | right vx vy h =>
    have a₂ := turn a
    obtain ⟨q',p',h',K⟩ := h.akin r sf vy vx a₂ i i' n' n ky kx
    refine ⟨p',q',.right (kx.live vx) (ky.live vy) h',?_⟩
    have c := (h.safe sf a₂ j i).1
    have c' := (h'.safe sf (by rw [← tx,← ty,a₂]) j' i').1
    obtain ⟨φ,ψ,hφ,hψ,E⟩ := K
    obtain ⟨E₁,E₂⟩ := shades_split E (by rw [wipes_ctx,c,c',tm])
    exact ⟨φ,ψ,hφ,hψ,by rw [shades_app,shades_app,E₁,E₂]⟩

theorem run_faithful (n : ℕ) : Faithful (run forest n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact False.elim h
  | succ n ih => exact Round.faithful ih (run_correct n).1

/-- The calculation can be repeated on akin rows, with an akin result. -/
theorem calculate_faithful : Faithful (Calculate forest) := by
  intro x l y m p q h a i j s t x' l' y' m' n n' i' j' kx ky
  obtain ⟨p',q',h',K⟩ := run_faithful _ h a i j n n' i' j' kx ky
  exact ⟨p',q',by unfold Calculate; rw [← kx.wiped.1]; exact h',K⟩

end PWS.LKStar.Units.Structural.Compound
