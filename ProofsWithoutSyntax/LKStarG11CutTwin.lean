import ProofsWithoutSyntax.LKStarG11CutOnceMore
import ProofsWithoutSyntax.LKStarMcKinleyTrees
import ProofsWithoutSyntax.LKStarMcKinleyNames

/-!
# The trees that a cut with one request does not copy

If the outer conjunction of the cut formula has one witness and its second conjunct is an atom,
then a root of the first input without this atom keeps the size of its tree. A proof also does not
change when its wires are renamed.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Hughes (asked asked_true asked_quiet)
open Perm (Val Addr ASeq NetAt)
open Compound.Cell

variable {A B : Formula} {x y z u v : Slot} {l m p q d e f k : Rows} {R : Compound.Cut}

/-! ## The literals of a tree -/

/-- The literal occurs in the formula. -/
def Occ (a : ℕ) (s : Bool) : Formula → Prop
  | .lit b r => a = b ∧ s = r
  | .conj A B | .disj A B => Occ a s A ∨ Occ a s B

lemma occ_of_named {name : ℕ → ℕ} {t : Tree ℕ A} (h : Named name A t) {i : ℕ} {s : Bool}
    (m : (i,s) ∈ supp A t) : Occ (name i) s A := by
  induction A with
  | lit b r =>
    rw [supp_lit] at m
    obtain ⟨j,k,e⟩ := Multiset.mem_map.mp m
    cases e
    exact ⟨h _ k,rfl⟩
  | conj A B ih ik =>
    rw [supp_conj] at m
    obtain ⟨w,k,m⟩ := Multiset.mem_bind.mp m
    exact (Multiset.mem_add.mp m).imp (ih (h w k).1) (ik (h w k).2)
  | disj A B ih ik =>
    rcases t with t|t|⟨s,t⟩
    · exact .inl (ih h (by rwa [supp_left] at m))
    · exact .inr (ik h (by rwa [supp_right] at m))
    · rw [supp_both] at m
      exact (Multiset.mem_add.mp m).imp (ih h.1) (ik h.2)

lemma live_hit_mem {v : Val ℕ} : v ∈ live l ↔ hit v ∈ l := by
  unfold live
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x,m,e⟩; cases x <;> cases e; exact m
  · exact fun m => ⟨_,m,rfl⟩

/-- Every end has a partner in some tree, at a dual literal. -/
theorem partner (h : Sound l) {v : Val ℕ} (m : hit v ∈ l) {i : ℕ} {s : Bool} (k : (i,s) ∈ v.toks) :
    ∃ a, Occ a s v.1 ∧ ∃ w, hit w ∈ l ∧ (i,!s) ∈ w.toks ∧ Occ a (!s) w.1 := by
  obtain ⟨name,r⟩ := h.raw
  have go {w : Val ℕ} (n : hit w ∈ l) {s} (k : (i,s) ∈ w.toks) : Occ (name i) s w.1 :=
    occ_of_named ((labelled_iff w.2).mp (r.labels w (live_hit_mem.mpr n))) k
  have q := r.paired (i,s) (Hughes.mem_ends.mpr ⟨_,m,k⟩)
  obtain ⟨x,n,k'⟩ := Hughes.mem_ends.mp q
  cases x with
  | gap => simp [Cell.draw,Graph.empty,support] at k'
  | hit w => exact ⟨_,go m k,w,n,k',go n k'⟩

lemma supp_some (t : Tree ℕ A) : ∃ u, u ∈ supp A t :=
  Multiset.exists_mem_of_ne_zero (supp_ne t)

/-! ## Roots without the atom -/

/-- Every leaf is a negative literal over an atom other than a. -/
def Off (a : ℕ) : Formula → Prop
  | .lit b s => b ≠ a ∧ s = false
  | .conj A B | .disj A B => Off a A ∧ Off a B

abbrev Bare (P : Formula → Prop) (x : Slot) : Prop := Void x ∨ P x.ty

lemma mild_bare {P : Formula → Prop} (hc : ∀ {A B}, P (conj A B) → P A ∧ P B)
    (hd : ∀ {A B}, P (disj A B) → P A ∧ P B) : Mild (Bare P) where
  closed x y h k := h.imp (fun h => void_closed x y h k) fun h => by rwa [k.ty]
  gap A := .inl (void_gap A)
  par {x y} h := by
    rcases h with h|h
    · exact (void_par h).imp .inl .inl
    · rw [par_ty] at h; exact (hd h).imp .inr .inr
  add {x y z} h k := by
    rcases k with k|k
    · exact (void_add h k).imp .inl .inl
    · have a := h.types.2
      exact ⟨.inr (a ▸ k),.inr (h.types.1 ▸ a ▸ k)⟩
  join h := by
    rcases h with h|h
    · exact (not_void h).elim
    · exact (hc h).imp .inr .inr

lemma off_occ {a b : ℕ} {s : Bool} (h : Off a A) (k : Occ b s A) : b ≠ a ∧ s = false := by
  induction A with
  | lit => obtain ⟨rfl,rfl⟩ := k; exact h
  | conj A B i j | disj A B i j => exact k.elim (i h.1) (j h.2)

lemma low_occ {b : ℕ} {s : Bool} (h : Low A) (k : Occ b s A) : s = false := by
  induction A with
  | lit => obtain ⟨rfl,rfl⟩ := k; exact h
  | conj A B i j | disj A B i j => exact k.elim (i h.1) (j h.2)

/-- In a proof whose only positive literal is a, a root without a has no link. -/
theorem unlinked {a : ℕ} (h : Sound (y :: m)) (ty : y.ty = lit a true) (n : ∀ c ∈ m, Bare Low c)
    {c : Slot} (k : c ∈ m) (o : Off a c.ty) : Void c := by
  cases c with
  | gap => rfl
  | hit v =>
    exfalso
    obtain ⟨⟨i,s⟩,hu⟩ := supp_some v.2
    obtain ⟨b,p,w,q,-,r⟩ := partner h (List.mem_cons_of_mem _ k) hu
    obtain ⟨nb,rfl⟩ := off_occ o p
    rcases List.mem_cons.mp q with rfl|q
    · have e : w.1 = lit a true := ty
      rw [e] at r; exact nb r.1
    · rcases n _ q with e|e
      · exact not_void e
      · cases low_occ e r

lemma rel_bare {P : Formula → Prop} (h : Rel Void l m) (v : ∀ x ∈ l, P x.ty → Void x) :
    Rel (Bare P) l m := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp v
    exact .cons ⟨a.1,fun s => a.2 (s.elim id b)⟩ (ih c)

/-- A cut on B ∧ a with B half and one witness: roots of the premise of B ∧ a do not
grow if they have only negative literals over other atoms. -/
theorem inner_bound {B : Formula} {a : ℕ} (h : Calculate forest x l y m p q)
    (ex : x.ty = conj B (lit a true)) (hB : Half B) (e : y.ty = x.ty.dual) (tx : Tight x)
    (ty : Tight y) (one : girth x ≤ 1) (n : ∀ c ∈ l, Bare Low c) (so : Sound (x :: l))
    (so' : Sound (y :: m)) : Rel (Bare (Off a)) l p := by
  have hr : run forest (rank x.ty) x l y m p q := h
  cases hk : rank x.ty with
  | zero => rw [hk] at hr; exact hr.elim
  | succ r =>
  rw [hk] at hr
  have s := fine_run r
  cases hr with
  | erase g => cases g <;> [exact .refl _; exact rel_blanks _]
  | right _ _ g => have := g.1; rw [e,ex] at this; exact this.elim
  | left _ _ g =>
    have K := sweep_once (σ:=Bare (Off a)) (ν:=Bare Low) g.2 (run_correct r).1 so' e g.1
      (mild_bare id id) (mild_bare id id) (by rw [ex]; exact fun _ _ h => nomatch h) ?_
      (marks_start ⟨rfl,tx⟩) (by rw [stay_true,stay_quiet]; exact n) (load_start.trans_le one)
    · rwa [stay_true,stay_quiet] at K
    intro x' y' u v l m p q c g zz t₁ t₂ n₁ n₂ s₁ s₂ O
    obtain ⟨i,j⟩ := split_types g (zz ▸ e)
    obtain ⟨g₁,g₂⟩ := conj.inj (g.trans ex)
    obtain ⟨tu,tv⟩ := (zz ▸ ty : Tight (par u v)).par
    obtain ⟨X,Y,-⟩ := s.orders_keep O i j
    refine ⟨?_,rel_bare Y fun c k => unlinked s₂ g₂ n₂ k⟩
    rcases O with ⟨a',w,b',G,H,hp⟩|⟨a',w,b',G,H,hp⟩
    · obtain ⟨L,M⟩ := s.left G i (g₁ ▸ hB) t₁ tu
      cases M with | cons i' M =>
      have N := s.first H (i'.1.trans j) g₂ t₂
      obtain ⟨N,-⟩ := parts N (chain_len (σ:=fun _ => True) L.rel hp)
      exact (L.trans N).rel
    · have M := s.first G j g₂ t₂
      cases M with | cons i' M =>
      exact (s.left H (i'.ty.trans i) (g₁ ▸ hB) t₁ (tu.fit i')).1.rel

/-! ## Names of wires -/

lemma used_map {N : NetAt ℕ} {φ : ℕ → ℕ} {w : Token ℕ} :
    Used (fun z => (N z).map (Val.rename φ)) w ↔ ∃ u, Used N u ∧ Prod.map φ id u = w := by
  have go (z) : w ∈ Perm.toksAt (fun z => (N z).map (Val.rename φ)) z ↔
      ∃ u ∈ Perm.toksAt N z, Prod.map φ id u = w := by
    cases e : N z with
    | none => simp [Perm.toksAt_of_none,e]
    | some v =>
      rw [Perm.toksAt_of_some e,Perm.toksAt_of_some (v:=v.rename φ) (by rw [e]; rfl)]
      have k : (v.rename φ).toks = v.toks.map (Prod.map φ id) := by
        refine (congrArg support (rename_draw (.hit v) φ)).trans ?_
        change (Multiset.map _ _).map _ = (Multiset.map _ _).map _
        rw [Multiset.map_map,Multiset.map_map]; rfl
      rw [k,Multiset.mem_map]
  constructor
  · rintro ⟨z,m⟩; obtain ⟨u,m,k⟩ := (go z).mp m; exact ⟨u,⟨z,m⟩,k⟩
  · rintro ⟨u,⟨z,m⟩,k⟩; exact ⟨z,(go z).mpr ⟨u,m,k⟩⟩

theorem View.tagged {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {φ : ℕ → ℕ} (h : View X zs l)
    (hφ : Function.Injective φ) : View X zs (tag φ l) := by
  obtain ⟨f,N,d,e,adj,col,rec⟩ := h
  have inj := hφ.prodMap (Function.injective_id (α:=Bool))
  refine ⟨?_,fun z => (N z).map (Val.rename φ),⟨?_,fun z m => by rw [d.off z m]; rfl⟩,?_⟩
  · unfold FitsAt at f ⊢; rw [ctx_tag]; exact f
  · have k := congrArg (List.map (Option.map (Val.rename φ))) d.slots
    rw [List.map_map,List.map_map] at k
    refine k.trans ?_
    rw [tag,List.map_map]
    exact List.map_congr_left fun x _ => by cases x <;> rfl
  let g : Vertices N ≃ Vertices (fun z => (N z).map (Val.rename φ)) :=
    Equiv.ofBijective (fun u => ⟨Prod.map φ id u.1,used_map.mpr ⟨_,u.2,rfl⟩⟩) ⟨
      fun a b k => Subtype.ext (inj (congrArg Subtype.val k)),
      fun ⟨w,k⟩ => by obtain ⟨u,m,rfl⟩ := used_map.mp k; exact ⟨⟨u,m⟩,rfl⟩⟩
  have E (z) : Perm.E (fun z => (N z).map (Val.rename φ)) z = (Perm.E N z).map (Graph.rename φ) := by
    unfold Perm.E
    rw [Option.map_map,Option.map_map]
    exact congrArg (fun f => (N z).map f) (funext fun v => rename_draw (.hit v) φ)
  refine ⟨g.symm.trans e,fun u v => ?_,fun u v => ?_,fun u z s => ?_⟩
  · obtain ⟨u,rfl⟩ := g.surjective u
    obtain ⟨v,rfl⟩ := g.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (label_edge hφ E).symm.trans (adj u v)
  · obtain ⟨u,rfl⟩ := g.surjective u
    obtain ⟨v,rfl⟩ := g.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact hφ.eq_iff.trans (col u v)
  · obtain ⟨u,rfl⟩ := g.surjective u
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (label_record hφ E).symm.trans (rec u z s)

end PWS.LKStar.McKinley
