import ProofsWithoutSyntax.LKStarAgreementColour
import ProofsWithoutSyntax.LKStarMcKinleyExample15Run
import ProofsWithoutSyntax.LKStarMcKinleySigned

/-!
# Example 15: the coloured Mix-free nets

The wires of a net over p̄, q̄ ∧ q̄, (p ∨ p) ∧ (q ∧ p) are coloured. Every witness of the
last formula has one of two forms: a wire of colour 0 on the left with links of colour 2, or a
wire of colour 1 on the right with links of colour 3. The two q̄ have colours 2 and 3.
If each positive leaf has one wire and the net needs no Mix, it is the net with six links.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Example15

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks left right
open PWS.LKStar.Compound
open Perm (Val andVal Addr ASeq NetAt)
open Compound.Cell

/-! ## Renaming the wires of a view -/

theorem view_tag {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l : Rows} (hi : Perm.Incomp Γ)
    (e : Enumerates Γ zs) (v : View X zs l) (s : Sound l) {φ : ℕ → ℕ} (h : Function.Injective φ) :
    View X zs (tag φ l) := by
  obtain ⟨ι,_,d,N,l',g,ig,de,fl,rfl⟩ := signed_view hi e v s
  have := (Gentzen.Graft.flat_view de fl hi (h.comp ig)).1
  convert this using 1
  simp only [tag,List.map_map]
  exact List.map_congr_left fun x _ => rename_twice ..

/-- A map that is injective on finitely many wires agrees there with an injective map. -/
lemma injective_extend (s : Finset ℕ) (f : ℕ → ℕ) (h : Set.InjOn f s) :
    ∃ g : ℕ → ℕ, Function.Injective g ∧ ∀ i ∈ s, g i = f i := by
  let M := s.sup f + 1
  have b (i) (m : i ∈ s) : f i < M := Nat.lt_succ_of_le (Finset.le_sup m)
  refine ⟨fun n => if n ∈ s then f n else n + M,?_,fun i m => ite_eq_left m⟩
  intro x y e
  dsimp only at e
  split_ifs at e with p q q
  · exact h p q e
  · have := b x p; omega
  · have := b y q; omega
  · omega

/-! ## Wires of the trees -/

abbrev PP : Formula := disj (lit 0 true) (lit 0 true)
abbrev QP : Formula := conj (lit 1 true) (lit 0 true)

abbrev Leaf := Expansion ℕ
abbrev Pick := OrTree Leaf Leaf
abbrev Wit := Pick × Expansion (Leaf × Leaf)

def picks : Pick → Multiset ℕ
  | .left a => a.terms
  | .right b => b.terms
  | .both a b => a.terms + b.terms

/-- The wires on q and on the last p of a witness. -/
def qs (w : Wit) : Multiset ℕ := w.2.terms.bind fun v => v.1.terms
def ps (w : Wit) : Multiset ℕ := w.2.terms.bind fun v => v.2.terms

/-- The coloured net data. -/
structure Dyed (χ : ℕ → ℕ) (L : Leaf) (T : Expansion (Leaf × Leaf)) (D : Expansion Wit) : Prop where
  neg : ∀ i ∈ L.terms, χ i = 0 ∨ χ i = 1 ∨ χ i = 4
  two : ∀ w ∈ T.terms, (∀ i ∈ w.1.terms, χ i = 2) ∧ ∀ i ∈ w.2.terms, χ i = 3
  pos : ∀ w ∈ D.terms, ∃ b : Bool,
    Colour.Has χ PP (.fork (.lit {cond b 5 0}) (.lit {cond b 1 6})) w.1 ∧
    ∀ v ∈ w.2.terms, (∀ i ∈ v.1.terms, χ i = cond b 3 2) ∧ ∀ i ∈ v.2.terms, χ i = 4
  one : ∀ w ∈ D.terms, (∀ a, w.1 = .left a → a.terms.card ≤ 1) ∧
    (∀ a, w.1 = .right a → a.terms.card ≤ 1) ∧
    ∀ v ∈ w.2.terms, v.1.terms.card ≤ 1 ∧ v.2.terms.card ≤ 1

variable {χ : ℕ → ℕ} {L : Leaf} {T : Expansion (Leaf × Leaf)} {D : Expansion Wit}

/-- A row with three live roots. -/
def net (L : Leaf) (T : Expansion (Leaf × Leaf)) (D : Expansion Wit) : Rows :=
  [.hit ⟨lit 0 false,L⟩,.hit ⟨conj (lit 1 false) (lit 1 false),T⟩,.hit ⟨conj PP QP,D⟩]

def used (T : Expansion (Leaf × Leaf)) : Multiset ℕ := T.terms.bind fun w => w.1.terms + w.2.terms

lemma supp_pick (t : Tree ℕ PP) : supp PP t = (picks t).map (fun i => (i,true)) := by
  cases t with
  | left a => exact (Image.toks_left (⟨lit 0 true,a⟩ : Val ℕ) (lit 0 true)).trans (supp_lit _)
  | right a => exact (Image.toks_right (lit 0 true) (⟨lit 0 true,a⟩ : Val ℕ)).trans (supp_lit _)
  | both a b =>
    refine (toks_or (v:=⟨lit 0 true,a⟩) (w:=⟨lit 0 true,b⟩)).trans ?_
    refine Eq.trans ?_ (Multiset.map_add _ a.terms b.terms).symm
    exact congrArg₂ _ (supp_lit _) (supp_lit _)

lemma bind_add' {α : Type} (S : Multiset α) (f g : α → Multiset ℕ) :
    (S.bind fun a => f a + g a) = S.bind f + S.bind g := Multiset.bind_add ..

lemma ends_net : ends (net L T D) = (L.terms + used T).map (fun i => (i,false)) +
    (D.terms.bind fun w => picks w.1 + (qs w + ps w)).map (fun i => (i,true)) := by
  refine (ends_hits [⟨lit 0 false,L⟩,⟨conj (lit 1 false) (lit 1 false),T⟩,⟨conj PP QP,D⟩]).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Multiset.map_add]
  rw [← add_assoc]
  refine congrArg₂ _ (congrArg₂ _ (supp_lit _) ?_) ?_
  · refine (supp_conj _).trans ?_
    rw [used,Multiset.map_bind]
    refine Multiset.bind_congr fun w _ => ?_
    rw [Multiset.map_add]
    exact congrArg₂ _ (supp_lit _) (supp_lit _)
  · refine (supp_conj _).trans ?_
    rw [Multiset.map_bind]
    refine Multiset.bind_congr fun w _ => ?_
    rw [Multiset.map_add]
    refine congrArg₂ _ (supp_pick _) ((supp_conj _).trans ?_)
    rw [show qs w + ps w = _ from (bind_add' w.2.terms (fun v => v.1.terms) (fun v => v.2.terms)).symm,
      Multiset.map_bind]
    refine Multiset.bind_congr fun v _ => ?_
    rw [Multiset.map_add]
    exact congrArg₂ _ (supp_lit _) (supp_lit _)

/-- Every wire has both ends. -/
lemma balance (s : Sound (net L T D)) :
    L.terms + used T = D.terms.bind (fun w => picks w.1 + (qs w + ps w)) := by
  obtain ⟨name,raw⟩ := s.raw
  have nd := s.nd
  have pr : ∀ u ∈ ends (net L T D), Ports.flip u ∈ ends (net L T D) := raw.paired
  rw [ends_net] at nd pr
  generalize L.terms + used T = P at *
  generalize D.terms.bind _ = Q at *
  obtain ⟨p,q,-⟩ := Multiset.nodup_add.mp nd
  refine (Multiset.Nodup.ext p.of_map q.of_map).mpr fun i => ⟨fun m => ?_,fun m => ?_⟩
  · have := pr (i,false) (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ m)))
    simpa [Ports.flip] using this
  · have := pr (i,true) (Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ m)))
    simpa [Ports.flip] using this

lemma one_of {S : Expansion ℕ} (h : S.terms.card ≤ 1) : ∃ i, S = Expansion.one i := by
  obtain ⟨i,e⟩ := Multiset.card_eq_one.mp (le_antisymm h (Multiset.card_pos.mpr S.nonempty))
  exact ⟨i,by cases S; cases e; rfl⟩

/-- The two forms of a witness. The names of the colours that no mate has drop out. -/
lemma Dyed.form (d : Dyed χ L T D) (s : Sound (net L T D)) {w : Wit} (m : w ∈ D.terms) :
    ∃ b i, χ i = cond b 1 0 ∧ w.1 = cond b (OrTree.right (Expansion.one i)) (.left (.one i)) ∧
      ∀ v ∈ w.2.terms, ∃ q z, v = (Expansion.one q,Expansion.one z) ∧ χ q = cond b 3 2 := by
  have live : ∀ i ∈ picks w.1, χ i < 5 := by
    intro i k
    have : i ∈ L.terms + used T := by
      rw [balance s]
      exact Multiset.mem_bind.mpr ⟨w,m,Multiset.mem_add.mpr (.inl k)⟩
    rcases Multiset.mem_add.mp this with h|h
    · rcases d.neg i h with h|h|h <;> omega
    · obtain ⟨v,a,h⟩ := Multiset.mem_bind.mp h
      rcases Multiset.mem_add.mp h with h|h
      · rw [(d.two v a).1 i h]; omega
      · rw [(d.two v a).2 i h]; omega
  obtain ⟨b,c,e⟩ := d.pos w m
  obtain ⟨o₁,o₂,o₃⟩ := d.one w m
  have inner : ∀ v ∈ w.2.terms, ∃ q z, v = (Expansion.one q,Expansion.one z) ∧ χ q = cond b 3 2 := by
    intro v k
    obtain ⟨q,hq⟩ := one_of (o₃ v k).1
    obtain ⟨z,hz⟩ := one_of (o₃ v k).2
    exact ⟨q,z,Prod.ext hq hz,(e v k).1 q (hq ▸ Multiset.mem_singleton_self q)⟩
  obtain ⟨t,M⟩ := w
  cases t with
  | left a =>
    obtain ⟨i,rfl⟩ := one_of (o₁ a rfl)
    have x : χ i = cond b 5 0 := c i (Multiset.mem_singleton_self i)
    have y := live i (Multiset.mem_singleton_self i)
    cases b with
    | true => rw [x] at y; exact absurd y (by decide)
    | false => exact ⟨false,i,x,rfl,inner⟩
  | right a =>
    obtain ⟨i,rfl⟩ := one_of (o₂ a rfl)
    have x : χ i = cond b 1 6 := c i (Multiset.mem_singleton_self i)
    have y := live i (Multiset.mem_singleton_self i)
    cases b with
    | false => rw [x] at y; exact absurd y (by decide)
    | true => exact ⟨true,i,x,rfl,inner⟩
  | both a a' =>
    exfalso
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero a.nonempty
    obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero a'.nonempty
    have x : χ i = cond b 5 0 := c.1 i hi
    have y : χ j = cond b 1 6 := c.2 j hj
    have x' := live i (Multiset.mem_add.mpr (.inl hi))
    have y' := live j (Multiset.mem_add.mpr (.inr hj))
    cases b
    · rw [y] at y'; exact absurd y' (by decide)
    · rw [x] at x'; exact absurd x' (by decide)

lemma filter_bind' {α : Type} (p : ℕ → Prop) [DecidablePred p] (S : Multiset α) (f : α → Multiset ℕ) :
    (S.bind f).filter p = S.bind fun a => (f a).filter p := by
  induction S using Multiset.induction with
  | empty => rfl
  | cons a S ih => rw [Multiset.cons_bind,Multiset.cons_bind,Multiset.filter_add,ih]

/-- The wires on q link the two q̄ with the witnesses. -/
lemma Dyed.links (d : Dyed χ L T D) (s : Sound (net L T D)) :
    used T = D.terms.bind qs ∧ L.terms = D.terms.bind fun w => picks w.1 + ps w := by
  have b := balance s
  let p : ℕ → Prop := fun i => χ i = 2 ∨ χ i = 3
  have l : L.terms.filter p = 0 := Multiset.filter_eq_nil.mpr fun i m => by
    rcases d.neg i m with h|h|h <;> simp [p,h]
  have t : (used T).filter p = used T := Multiset.filter_eq_self.mpr fun i m => by
    obtain ⟨v,a,h⟩ := Multiset.mem_bind.mp m
    exact (Multiset.mem_add.mp h).imp ((d.two v a).1 i) ((d.two v a).2 i)
  have q : ∀ w ∈ D.terms, (picks w.1 + (qs w + ps w)).filter p = qs w := by
    intro w m
    obtain ⟨b,i,c,e,k⟩ := d.form s m
    obtain ⟨b',-,e'⟩ := d.pos w m
    have h₁ : (picks w.1).filter p = 0 := Multiset.filter_eq_nil.mpr fun j n => by
      rw [e] at n
      have : j = i := by cases b <;> exact Multiset.mem_singleton.mp n
      cases b <;> simp [p,this,c]
    have h₂ : (qs w).filter p = qs w := Multiset.filter_eq_self.mpr fun j n => by
      obtain ⟨v,a,h⟩ := Multiset.mem_bind.mp n
      have := (e' v a).1 j h
      cases b' <;> simp [p,this]
    have h₃ : (ps w).filter p = 0 := Multiset.filter_eq_nil.mpr fun j n => by
      obtain ⟨v,a,h⟩ := Multiset.mem_bind.mp n
      simp [p,(e' v a).2 j h]
    rw [Multiset.filter_add,Multiset.filter_add,h₁,h₂,h₃,zero_add,add_zero]
  have key : used T = D.terms.bind qs := by
    have := congrArg (Multiset.filter p) b
    rwa [Multiset.filter_add,l,t,zero_add,filter_bind',Multiset.bind_congr q] at this
  refine ⟨key,?_⟩
  have e : (D.terms.bind fun w => picks w.1 + (qs w + ps w)) =
      (D.terms.bind fun w => picks w.1 + ps w) + D.terms.bind qs := by
    rw [← bind_add']
    exact Multiset.bind_congr fun w _ => by
      rw [add_comm (qs w),add_assoc]
  rw [e,key] at b
  exact add_right_cancel b

/-- Six different wires are the wires of the net with six links under a renaming. -/
lemma names {i α z j γ z' : ℕ} (nd : [i,α,z,j,γ,z'].Nodup) : ∃ t : ℕ → ℕ, Function.Injective t ∧
    t 11 = i ∧ t 15 = α ∧ t 17 = z ∧ t 12 = j ∧ t 14 = γ ∧ t 16 = z' := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,
    List.nodup_nil,and_true] at nd
  obtain ⟨⟨_,_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_⟩,⟨_,_⟩,_⟩ := nd
  let f : ℕ → ℕ := fun n => if n = 11 then i else if n = 12 then j else if n = 14 then γ else
    if n = 15 then α else if n = 16 then z' else z
  obtain ⟨t,it,ht⟩ := injective_extend {11,12,14,15,16,17} f (by
    intro x hx y hy e
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | (simp [f] at e; omega))
  exact ⟨t,it,ht 11 (by decide),ht 15 (by decide),ht 17 (by decide),ht 12 (by decide),
    ht 14 (by decide),ht 16 (by decide)⟩

/-- A coloured net whose root q̄ ∧ q̄ has two wires is the net with six links. -/
theorem Dyed.six {α γ : ℕ} (d : Dyed χ L (.one (.one α,.one γ)) D)
    (s : Sound (net L (.one (.one α,.one γ)) D)) :
    ∃ t : ℕ → ℕ, Function.Injective t ∧ net L (.one (.one α,.one γ)) D = tag t six := by
  obtain ⟨hT,hL⟩ := d.links s
  have nd : (D.terms.bind fun w => picks w.1 + (qs w + ps w)).Nodup := by
    have := s.nd
    rw [ends_net] at this
    exact (Multiset.nodup_add.mp this).2.1.of_map
  have cq {w} (h : w ∈ D.terms) : (qs w).card = w.2.terms.card := by
    obtain ⟨b,i,c,e,k⟩ := d.form s h
    rw [qs,Multiset.card_bind,Multiset.map_congr rfl (g:=fun _ => 1) fun v n => ?_]
    · simp
    · obtain ⟨q,z,rfl,-⟩ := k v n; rfl
  have count : (D.terms.map fun w => w.2.terms.card).sum = 2 := by
    have : (D.terms.bind qs).card = 2 := by rw [← hT]; rfl
    rw [Multiset.card_bind] at this
    rw [← this]
    exact congrArg _ (Multiset.map_congr rfl fun w h => (cq h).symm)
  have mT : ((Expansion.one α,Expansion.one γ) : Leaf × Leaf) ∈
      (Expansion.one (Expansion.one α,Expansion.one γ) : Expansion (Leaf × Leaf)).terms :=
    Multiset.mem_singleton_self _
  have cα : χ α = 2 := (d.two _ mT).1 α (Multiset.mem_singleton_self _)
  have cγ : χ γ = 3 := (d.two _ mT).2 γ (Multiset.mem_singleton_self _)
  have uα : α ∈ used (.one (.one α,.one γ)) := Multiset.mem_bind.mpr
    ⟨_,mT,Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self α))⟩
  have uγ : γ ∈ used (.one (.one α,.one γ)) := Multiset.mem_bind.mpr
    ⟨_,mT,Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self γ))⟩
  rw [hT] at uα uγ
  obtain ⟨w,mw,hw⟩ := Multiset.mem_bind.mp uα
  obtain ⟨w',mw',hw'⟩ := Multiset.mem_bind.mp uγ
  obtain ⟨b,i,ci,ei,ki⟩ := d.form s mw
  obtain ⟨b',j,cj,ej,kj⟩ := d.form s mw'
  obtain ⟨v,mv,hv⟩ := Multiset.mem_bind.mp hw
  obtain ⟨v',mv',hv'⟩ := Multiset.mem_bind.mp hw'
  obtain ⟨q,z,rfl,cq₁⟩ := ki v mv
  obtain ⟨q',z',rfl,cq₂⟩ := kj v' mv'
  obtain rfl := Multiset.mem_singleton.mp hv
  obtain rfl := Multiset.mem_singleton.mp hv'
  obtain rfl : b = false := by cases b <;> [rfl; (rw [cα] at cq₁; cases cq₁)]
  obtain rfl : b' = true := by cases b' <;> [(rw [cγ] at cq₂; cases cq₂); rfl]
  have ne : w' ≠ w := by rintro rfl; rw [ei] at ej; cases ej
  obtain ⟨S,hS⟩ := Multiset.exists_cons_of_mem mw
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp (hS ▸ mw')).resolve_left ne)
  have big (u) (h : u ∈ D.terms) : 1 ≤ u.2.terms.card := Multiset.card_pos.mpr u.2.nonempty
  rw [hS,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons] at count
  have b₁ := big w mw
  have b₂ := big w' mw'
  obtain rfl : R = 0 := by
    by_contra h
    obtain ⟨u,hu⟩ := Multiset.exists_mem_of_ne_zero h
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hu
    have b₃ := big u (by rw [hS]; simp)
    rw [Multiset.map_cons,Multiset.sum_cons] at count
    omega
  have single {M : Expansion (Leaf × Leaf)} {v : Leaf × Leaf} (h : v ∈ M.terms) (c : M.terms.card ≤ 1) :
      M = Expansion.one v := by
    obtain ⟨u,e⟩ := Multiset.card_eq_one.mp (le_antisymm c (Multiset.card_pos.mpr M.nonempty))
    rw [e] at h
    obtain rfl := Multiset.mem_singleton.mp h
    cases M; cases e; rfl
  have e₁ := single mv (by omega)
  have e₂ := single mv' (by omega)
  obtain ⟨w₁,w₂⟩ := w
  obtain ⟨w₁',w₂'⟩ := w'
  dsimp only at ei ej e₁ e₂
  subst ei ej e₁ e₂
  rw [hS] at hL nd
  have hL : L.terms = {i} + {z} + ({j} + {z'}) := hL.trans (by
    simp only [Multiset.cons_bind,Multiset.zero_bind,add_zero]; rfl)
  have nd : (({i} + ({α} + {z}) + ({j} + ({γ} + {z'}))) : Multiset ℕ).Nodup := by
    simp only [Multiset.cons_bind,Multiset.zero_bind,add_zero] at nd; exact nd
  obtain ⟨t,it,h11,h15,h17,h12,h14,h16⟩ := names (Multiset.coe_nodup.mp nd)
  refine ⟨t,it,?_⟩
  have E₁ : L = (⟨({t 12} + ({t 11} + ({t 16} + {t 17}))),by simp⟩ : Expansion ℕ) := by
    cases L
    congr 1
    rw [h11,h12,h16,h17]
    refine hL.trans ?_
    rw [add_add_add_comm,add_comm ({i} : Multiset ℕ) {j},add_comm ({z} : Multiset ℕ) {z'},add_assoc]
  have E₃ : D = Expansion.plus
      (.one (OrTree.right (Expansion.one (t 12)),Expansion.one (Expansion.one (t 14),Expansion.one (t 16))))
      (.one (OrTree.left (Expansion.one (t 11)),Expansion.one (Expansion.one (t 15),Expansion.one (t 17)))) := by
    rw [h11,h12,h14,h15,h16,h17]
    cases D
    congr 1
    refine (show _ = _ from hS).trans ?_
    rw [Multiset.cons_swap]; rfl
  rw [E₁,E₃,← h14,← h15]
  rfl

end PWS.LKStar.McKinley.Example15
