import ProofsWithoutSyntax.LKStarMcKinleySmaller
import ProofsWithoutSyntax.LKStarMcKinleyYank
import ProofsWithoutSyntax.LKStarMcKinleyLemma60
import ProofsWithoutSyntax.LKStarTreeClasses

/-!
# The three-node cut tree of G8c

In G8c one order of the two cuts gives four isomorphism classes and the other gives two.
The net of the same tree has one normal form for all of McKinley's reductions, and
both orders reach it.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound (Cell Row Rows Sound live ends View FitsAt Layout)
open PWS.LKStar.CutTree (LiteralTarget hits tag tagged)
open PWS.LKStar.Atomic (Port)
open Perm (Val andVal Addr ASeq NetAt)

/-! ## The number of vertices over a literal root -/

lemma view_hits {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l : Rows} {z : Addr} {c : ℕ} {s : Bool}
    {t : Expansion ℕ} (gx : Perm.Incomp Γ) (e : Enumerates Γ zs) (u : View X zs l) (su : Sound l)
    (m : (z,Cell.hit (⟨lit c s,t⟩ : Val ℕ)) ∈ zs.zip l) : hits X z = t.terms.card := by
  have hz : Γ z = some (lit c s) := by
    have := u.1
    obtain ⟨n,h,k⟩ := List.mem_iff_getElem.mp m
    rw [List.getElem_zip] at k
    obtain ⟨k₁,k₂⟩ := Prod.mk.inj k
    simp only [List.length_zip,lt_min_iff] at h
    have q := congrArg (fun a => a[n]?) this
    simp only [Compound.ctx,List.getElem?_map,List.getElem?_eq_getElem h.1,
      List.getElem?_eq_getElem h.2,Option.map_some,k₁,k₂] at q
    exact Option.some.inj q
  obtain ⟨ι,_,a,N,l₀,g,ig,dN,fN,rfl⟩ := signed_view gx e u su
  let P : Port := ⟨Γ,z,c,s,hz,X,ι,a⟩
  have h₁ : P.mult = hits X z := P.mult_eq
  rw [← h₁]
  obtain ⟨n,h,k⟩ := List.mem_iff_getElem.mp m
  rw [List.getElem_zip] at k
  obtain ⟨k₁,k₂⟩ := Prod.mk.inj k
  have hl : n < zs.length ∧ n < l₀.length := by
    simpa [Compound.tag,List.length_zip,lt_min_iff] using h
  have Nz : N z = (l₀[n]'hl.2).val := by
    have q := congrArg (fun a => a[n]?) fN.slots
    simp only [List.getElem?_map,List.getElem?_eq_getElem hl.1,
      List.getElem?_eq_getElem hl.2,Option.map_some,k₁] at q
    exact Option.some.inj q
  have ey : Cell.hit (⟨lit c s,t⟩ : Val ℕ) = Cell.rename g (l₀[n]'hl.2) := by
    rw [← k₂]; exact List.getElem_map ..
  generalize l₀[n]'hl.2 = y at Nz ey
  cases y with
  | gap => cases ey
  | hit w =>
    obtain ⟨A,t₀⟩ := w
    have q : (⟨lit c s,t⟩ : Val ℕ) = Val.rename g ⟨A,t₀⟩ := Cell.hit.inj ey
    obtain rfl : lit c s = A := congrArg Sigma.fst q
    have q : t.terms = (Expansion.terms t₀).map g :=
      congrArg Expansion.terms (eq_of_heq (Sigma.mk.inj q).2)
    have tN : Atomic.terms (N P.x) = Expansion.terms t₀ := by
      change Atomic.terms (N z) = _; rw [Nz]; rfl
    obtain ⟨nd,sp⟩ := Atomic.terms_spec (L:=P) dN
    rw [q,Multiset.card_map,← tN]
    exact Nat.subtype_card (⟨_,nd⟩ : Finset ι) sp

/-! ## Reductions of cuts on literals with one positive wire -/

def Thin (c : Cut ℕ) : Prop :=
  ∃ a x T, c = ⟨thin a x,wide a T⟩ ∨ c = ⟨wide a T,thin a x⟩

theorem thin_step {N M : State ℕ} (s : Step N M) (h : ∀ c ∈ N.cuts, Thin c) :
    (∃ ds, N.cuts.Perm ds ∧ M = ⟨ds,N.roots⟩) ∨
    (∃ x y cs, N.cuts = ⟨x,y⟩ :: cs ∧ M = ⟨⟨y,x⟩ :: cs,N.roots⟩) ∨
    ∃ a x T cs, N.cuts = ⟨thin a x,wide a T⟩ :: cs ∧ M = State.sub (put x true T) ⟨cs,N.roots⟩ := by
  cases s with
  | order p => exact .inl ⟨_,p,rfl⟩
  | turn => exact .inr (.inl ⟨_,_,_,rfl,rfl⟩)
  | yank => exact .inr (.inr ⟨_,_,_,_,rfl,rfl⟩)
  | logical =>
    obtain ⟨a,x,T,e|e⟩ := h _ List.mem_cons_self <;>
      cases congrArg Sigma.fst (Cut.mk.inj e).1
  | @contraction C p k s₁ s₂ =>
    obtain ⟨a,x,T,e|e⟩ := h _ List.mem_cons_self
    · have e := (Cut.mk.inj e).1
      cases congrArg Sigma.fst e
      cases k
      have := congrArg (fun s : Expansion ℕ => s.terms.card) (eq_of_heq (Sigma.mk.inj e).2)
      have a := Multiset.card_pos.mpr (Expansion.nonempty (s₁ : Expansion ℕ))
      have b := Multiset.card_pos.mpr (Expansion.nonempty (s₂ : Expansion ℕ))
      simp only [contract,Expansion.plus,Expansion.one,Multiset.card_add,
        Multiset.card_singleton] at this
      omega
    · cases congrArg Sigma.fst (Cut.mk.inj e).1
      cases p
  | weak₁ | weak₂ =>
    obtain ⟨a,x,T,e|e⟩ := h _ List.mem_cons_self <;>
      cases congrArg Sigma.fst (Cut.mk.inj e).1

lemma perm_two {α : Type} {u v : α} {ds : List α} (p : [u,v].Perm ds) : ds = [u,v] ∨ ds = [v,u] := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp p.length_eq.symm
  have m := p.symm.subset (a:=a) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · rw [List.singleton_perm_singleton.mp (List.Perm.cons_inv p)]; exact .inl rfl
  · have q := List.Perm.cons_inv ((List.Perm.swap u a []).trans p)
    rw [List.singleton_perm_singleton.mp q]; exact .inr rfl

namespace ThreeNodes

open Smaller (join_one)
open CutTree.Example (diagram initial L M R boundary aPos bPos Negatives rowClass)

/-! ## The net of the tree -/

/-- The two negative wires at the left port. -/
def pair : Expansion ℕ := Expansion.plus (.one 0) (.one 1)

def nodeL : Rows := [.hit (wide 0 pair),.hit (atom 0 true 0),.hit (atom 0 true 1)]
def nodeM : Rows := [.hit (thin 0 2),.hit (wide 0 (.one 2)),.hit (atom 1 false 3),.hit (atom 1 true 3)]
def nodeR : Rows := [.hit (thin 0 4),.hit (wide 0 (.one 4)),.hit (atom 2 false 5),.hit (atom 2 true 5)]

/-- The seven external roots. Only the negative p root of the right node changes. -/
def roots (U : Expansion ℕ) : Rows := [.hit (atom 0 true 0),.hit (atom 0 true 1),.hit (atom 1 false 3),
  .hit (atom 1 true 3),.hit (wide 0 U),.hit (atom 2 false 5),.hit (atom 2 true 5)]

def first : Cut ℕ := ⟨wide 0 pair,thin 0 2⟩
def second : Cut ℕ := ⟨wide 0 (.one 2),thin 0 4⟩

def net : State ℕ := ⟨[first,second],roots (.one 4)⟩

lemma sub_atom {F : Token ℕ → Expansion ℕ} {a x : ℕ} {s : Bool} (h : F (x,s) = .one x) :
    subV F (atom a s x) = atom a s x := by
  rw [Smaller.sub_atom,h]; rfl

lemma sub_wide {F : Token ℕ → Expansion ℕ} {x : ℕ} {T : Expansion ℕ} (h : F (x,false) = T) :
    subV F (wide 0 (.one x)) = wide 0 T :=
  (Smaller.sub_atom (f:=F) 0 false x).trans (by rw [h]; rfl)

lemma put_ne {x y : ℕ} {s : Bool} {T : Expansion ℕ} (h : y ≠ x) : put x true T (y,s) = .one y :=
  ite_eq_right fun e => h (congrArg Prod.fst e)

lemma put_eq {x : ℕ} {T : Expansion ℕ} : put x true T (x,false) = T := ite_eq_left rfl

lemma roots_sub {x y : ℕ} {T U : Expansion ℕ} (h : x = 2 ∨ x = 4)
    (k : put x true T (y,false) = U) :
    (roots (.one y)).map (cell (some ∘ subV (put x true T))) = roots U := by
  have n {z : ℕ} {s : Bool} (h : z ≠ x) := put_ne (s:=s) (T:=T) h
  have n0 : 0 ≠ x := by omega
  have n1 : 1 ≠ x := by omega
  have n3 : 3 ≠ x := by omega
  have n5 : 5 ≠ x := by omega
  change [Cell.hit (subV _ (atom 0 true 0)),.hit (subV _ (atom 0 true 1)),.hit (subV _ (atom 1 false 3)),
    .hit (subV _ (atom 1 true 3)),.hit (subV _ (wide 0 (.one y))),.hit (subV _ (atom 2 false 5)),
    .hit (subV _ (atom 2 true 5))] = _
  rw [sub_atom (n n0),sub_atom (n n1),sub_atom (n n3),sub_atom (n n3),sub_atom (n n5),
    sub_atom (n n5),sub_wide k]
  rfl

lemma first_sub : Cut.map (subV (put 4 true (.one 2))) first = first := by
  have e : subV (put 4 true (.one 2)) (wide 0 pair) = wide 0 pair := by
    refine (Smaller.sub_two (f:=put 4 true (.one 2)) false 0 1).trans ?_
    rw [put_ne (by decide),put_ne (by decide)]; rfl
  exact congrArg₂ Cut.mk e (sub_atom (put_ne (by decide)))

lemma second_sub : Cut.map (subV (put 2 true pair)) second = ⟨wide 0 pair,thin 0 4⟩ :=
  congrArg₂ Cut.mk (sub_wide put_eq) (sub_atom (put_ne (by decide)))

/-! ## All reductions -/

def Pending (N : State ℕ) : Prop := ∃ u v, (u = first ∨ u = ⟨thin 0 2,wide 0 pair⟩) ∧
  (v = second ∨ v = ⟨thin 0 4,wide 0 (.one 2)⟩) ∧ (N.cuts = [u,v] ∨ N.cuts = [v,u]) ∧
    N.roots = roots (.one 4)

def Last (N : State ℕ) : Prop := ∃ x y, put x true pair (y,false) = pair ∧ (x = 2 ∨ x = 4) ∧
  (N = ⟨[⟨thin 0 x,wide 0 pair⟩],roots (.one y)⟩ ∨ N = ⟨[⟨wide 0 pair,thin 0 x⟩],roots (.one y)⟩)

lemma pending_step {N N' : State ℕ} (h : Pending N) (s : Step N N') : Pending N' ∨ Last N' := by
  obtain ⟨u,v,hu,hv,c,r⟩ := h
  have t : ∀ c ∈ N.cuts, Thin c := by
    have tu : Thin u := ⟨0,2,pair,hu.symm⟩
    have tv : Thin v := ⟨0,4,.one 2,hv.symm⟩
    rcases c with c|c <;> rw [c] <;> simp [tu,tv]
  rcases thin_step s t with ⟨ds,p,rfl⟩|⟨x,y,cs,e,rfl⟩|⟨a,x,T,cs,e,rfl⟩
  · refine .inl ⟨u,v,hu,hv,?_,r⟩
    rcases c with c|c <;> rw [c] at p
    · exact perm_two p
    · exact (perm_two p).symm
  · left
    have turnU : (⟨u.right,u.left⟩ : Cut ℕ) = first ∨
        (⟨u.right,u.left⟩ : Cut ℕ) = ⟨thin 0 2,wide 0 pair⟩ := by
      rcases hu with rfl|rfl
      · exact .inr rfl
      · exact .inl rfl
    have turnV : (⟨v.right,v.left⟩ : Cut ℕ) = second ∨
        (⟨v.right,v.left⟩ : Cut ℕ) = ⟨thin 0 4,wide 0 (.one 2)⟩ := by
      rcases hv with rfl|rfl
      · exact .inr rfl
      · exact .inl rfl
    rcases c with c|c <;> rw [c] at e <;> obtain ⟨rfl,rfl⟩ := List.cons.inj e
    · exact ⟨_,v,turnU,hv,.inl rfl,r⟩
    · exact ⟨u,_,hu,turnV,.inr rfl,r⟩
  · right
    have key (w : Cut ℕ) (x₀ : ℕ) (T₀ : Expansion ℕ) (hw : w = ⟨wide 0 T₀,thin 0 x₀⟩ ∨
        w = ⟨thin 0 x₀,wide 0 T₀⟩) (e : w = ⟨thin a x,wide a T⟩) : x = x₀ ∧ T = T₀ := by
      rcases hw with rfl|rfl
      · cases congrArg Sigma.fst (Cut.mk.inj e).1
      · obtain ⟨p,q⟩ := Cut.mk.inj e
        cases congrArg Sigma.fst p
        have p : (Expansion.one x₀ : Expansion ℕ) = Expansion.one x := eq_of_heq (Sigma.mk.inj p).2
        exact ⟨(Multiset.singleton_inj.mp (congrArg Expansion.terms p)).symm,
          (eq_of_heq (Sigma.mk.inj q).2).symm⟩
    rcases c with c|c <;> rw [c] at e <;> obtain ⟨e₁,rfl⟩ := List.cons.inj e
    · obtain ⟨rfl,rfl⟩ := key u 2 pair hu e₁
      refine ⟨4,4,put_eq,.inr rfl,?_⟩
      rw [r]
      have rr := roots_sub (T:=pair) (U:=.one 4) (x:=2) (y:=4) (.inl rfl) (put_ne (by decide))
      rcases hv with rfl|rfl
      · exact .inr (congrArg₂ State.mk (congrArg (fun c => [c]) second_sub) rr)
      · exact .inl (congrArg₂ State.mk (congrArg (fun c => [c]) (congrArg₂ Cut.mk
          (sub_atom (put_ne (by decide))) (sub_wide put_eq))) rr)
    · obtain ⟨rfl,rfl⟩ := key v 4 (.one 2) hv e₁
      refine ⟨2,2,put_eq,.inl rfl,?_⟩
      rw [r]
      have rr := roots_sub (T:=.one 2) (U:=.one 2) (x:=4) (y:=4) (.inr rfl) put_eq
      have fs := first_sub
      rcases hu with rfl|rfl
      · exact .inr (congrArg₂ State.mk (congrArg (fun c => [c]) fs) rr)
      · obtain ⟨f₁,f₂⟩ := Cut.mk.inj fs
        exact .inl (congrArg₂ State.mk (congrArg (fun c => [c]) (congrArg₂ Cut.mk f₂ f₁)) rr)

lemma last_result {N : State ℕ} {r : Rows} (h : Last N) (s : Steps N ⟨[],r⟩) : r = roots pair := by
  obtain ⟨x,y,e,o,rfl|rfl⟩ := h
  · exact (yank_result s).trans (roots_sub o e)
  · exact (yank_turned s).trans (roots_sub o e)

/-- Every complete run of McKinley's reductions, by any strategy, ends in the same net. -/
theorem result {r : Rows} (s : Steps net ⟨[],r⟩) : r = roots pair := by
  have key : ∀ N, Steps N ⟨[],r⟩ → Pending N → r = roots pair := by
    intro N s
    induction s using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro ⟨u,v,-,-,c|c,-⟩ <;> cases c
    | head a s ih =>
      intro h
      rcases pending_step h a with h|h
      · exact ih h
      · exact last_result h s
  exact key _ s ⟨_,_,.inl rfl,.inl rfl,.inl rfl,rfl⟩

/-! ## The net presents the tree -/

lemma toks_wide (c : ℕ) (T : Expansion ℕ) : Perm.Val.toks (wide c T) = T.terms.map fun x => (x,false) :=
  supp_lit (a:=c) (s:=false) T

lemma toks_thin (c x : ℕ) : Perm.Val.toks (thin c x) = {(x,true)} := Smaller.toks_atom c true x

lemma ends_node (l : List (Val ℕ)) : ends (l.map Cell.hit) = (l.map Perm.Val.toks).sum := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.map_cons,List.map_cons,List.sum_cons,← ih]; exact Compound.ends_cons ..

lemma soundL : Sound nodeL := by
  refine Compound.sound_of ?_ ?_
  · have h := (Smaller.ax true 0).build.mix (Smaller.ax true 1).build
    have h : Build [atom 0 true 0,atom 0 false 0,atom 0 true 1,atom 0 false 1] := h
    have p : [atom 0 true 0,atom 0 false 0,atom 0 true 1,atom 0 false 1].Perm
        [atom 0 false 0,atom 0 false 1,atom 0 true 0,atom 0 true 1] :=
      (List.Perm.swap ..).trans (.cons _ ((List.Perm.cons _ (.swap ..)).trans (.swap ..)))
    exact Build.ctr .atom _ _ (h.perm p)
  · have e : ends nodeL = {(0,false),(1,false)} + ({(0,true)} + ({(1,true)} + 0)) := by
      refine (ends_node [wide 0 pair,atom 0 true 0,atom 0 true 1]).trans ?_
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Smaller.toks_atom,toks_wide]
      rfl
    rw [e]; decide

lemma sound_two (c i j : ℕ) (h : i ≠ j) : Sound [.hit (thin 0 i),.hit (wide 0 (.one i)),
    .hit (atom c false j),.hit (atom c true j)] := by
  have a : Sound [.hit (thin 0 i),.hit (wide 0 (.one i))] := (Sound.ax 0 i).perm (.swap ..)
  refine Sound.mix (l:=[.hit (thin 0 i),.hit (wide 0 (.one i))]) a (Sound.ax c j) ?_
  have e (c : ℕ) (s : Bool) (i : ℕ) : ends [.hit (atom c s i),.hit (atom c (!s) i)] =
      {(i,s)} + ({(i,!s)} + 0) := by
    refine (ends_node [atom c s i,atom c (!s) i]).trans ?_
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Smaller.toks_atom]
  refine Multiset.disjoint_left.mpr fun {u} p q => ?_
  have p : u ∈ ends [.hit (atom 0 true i),.hit (atom 0 (!true) i)] := p
  have q : u ∈ ends [.hit (atom c false j),.hit (atom c (!false) j)] := q
  rw [e] at p q
  simp only [Multiset.mem_add,Multiset.mem_singleton,Multiset.notMem_zero,or_false] at p q
  rcases p with rfl|rfl <;> rcases q with q|q <;> exact h (congrArg Prod.fst q)

lemma soundM : Sound nodeM := sound_two 1 2 3 (by decide)
lemma soundR : Sound nodeR := sound_two 2 4 5 (by decide)

abbrev addrs : CutTree.Example.Place → List Addr
  | none => [[0],[1],[2]]
  | some _ => [[0],[1],[2],[3]]

lemma node_enum (v : CutTree.Example.Place) :
    Enumerates (initial.node v).Γ ((addrs v).map (tag v)) := by
  constructor
  · refine List.Nodup.map (fun _ _ h => (CutTree.tag_eq.mp h).2) ?_
    cases v
    · decide
    · change ([[0],[1],[2],[3]] : List Addr).Nodup
      decide
  · intro z
    change z ∈ _ ↔ tagged v (CutTree.Example.ctx v) z ≠ none
    constructor
    · intro m
      obtain ⟨x,m₁,rfl⟩ := List.mem_map.mp m
      rw [CutTree.tagged_at]
      cases v <;> simp only [addrs,List.mem_cons,List.not_mem_nil,or_false] at m₁
      · rcases m₁ with rfl|rfl|rfl <;> simp [CutTree.Example.ctx]
      · rcases m₁ with rfl|rfl|rfl|rfl <;> simp [CutTree.Example.ctx]
    · intro m
      obtain ⟨x,rfl,m₁⟩ := CutTree.tagged_live m
      refine List.mem_map_of_mem ?_
      have k := CutTree.Example.roots v x m₁
      cases v
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at k
        rcases k with rfl|rfl|rfl|rfl
        · simp
        · simp
        · simp
        · simp [CutTree.Example.ctx] at m₁
      · exact k

lemma node_target (v : CutTree.Example.Place) :
    LiteralTarget (initial.node v).Γ (fun a => v = none && a = 0) := by
  have src {z : Addr} {A : Formula} (h : (initial.node v).Γ z = some A) :
      ∃ x, tag v x = z ∧ CutTree.Example.ctx v x = some A := by
    have h : tagged v (CutTree.Example.ctx v) z = some A := h
    obtain ⟨x,rfl,-⟩ := CutTree.tagged_live (by rw [h]; simp)
    rw [CutTree.tagged_at] at h
    exact ⟨x,rfl,h⟩
  constructor
  · intro z A h
    obtain ⟨x,-,h⟩ := src h
    cases v <;> simp only [CutTree.Example.ctx] at h <;> split_ifs at h <;>
      cases h <;> exact ⟨_,_,rfl⟩
  · intro a z w h k
    obtain ⟨x,rfl,h₁⟩ := src h
    obtain ⟨y,rfl,k₁⟩ := src k
    refine congrArg _ ?_
    have mx := CutTree.Example.roots v x (by rw [h₁]; simp)
    have my := CutTree.Example.roots v y (by rw [k₁]; simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mx my
    clear h k src
    rcases v with _|_|_ <;> rcases mx with rfl|rfl|rfl|rfl <;> rcases my with rfl|rfl|rfl|rfl <;>
      first | rfl | (exfalso; simp [CutTree.Example.ctx,CutTree.Example.extra] at h₁ k₁; done) |
        (exfalso; simp [CutTree.Example.ctx,CutTree.Example.extra] at h₁ k₁; omega)

lemma node_view {v : CutTree.Example.Place} {l : Rows} (s : Sound l)
    (f : (addrs v).map (CutTree.Example.ctx v) = (Compound.ctx l).map some)
    (k : ∀ x a b, CutTree.Example.ctx v x = some (lit a b) → b = (v = none && a = 0 : Bool) →
      ∃ t : Expansion ℕ, (x,Cell.hit (⟨lit a b,t⟩ : Val ℕ)) ∈ (addrs v).zip l ∧
        t.terms.card = Nat.card {u : Bool × Bool // CutTree.Example.slot v u.1 u.2 = x}) :
    View (initial.node v).X ((addrs v).map (tag v)) l := by
  have f' : FitsAt (initial.node v).Γ ((addrs v).map (tag v)) l := by
    refine Eq.trans ?_ f
    rw [List.map_map]
    exact List.map_congr_left fun x _ => CutTree.tagged_at v _ x
  obtain ⟨X,V,-⟩ := Compound.realize (initial.node v).target.inc (node_enum v) f' s
  refine V.map ((node_target v).iso_iff.mpr fun z a h => ?_)
  have h' : tagged v (CutTree.Example.ctx v) z = some _ := h
  obtain ⟨x,rfl,-⟩ := CutTree.tagged_live (by rw [h']; simp)
  rw [CutTree.tagged_at] at h'
  obtain ⟨t,m,c⟩ := k x a _ h' rfl
  rw [CutTree.Example.initial_hits,← c]
  refine view_hits (initial.node v).target.inc (node_enum v) V s (c:=a) (s:=(v = none && a = 0 : Bool)) (t:=t) ?_
  rw [List.zip_map_left]
  exact List.mem_map.mpr ⟨_,m,rfl⟩

/-- The three rows are nets of the proofs at the three nodes. -/
theorem presents : View (initial.node L).X ((addrs L).map (tag L)) nodeL ∧
    View (initial.node M).X ((addrs M).map (tag M)) nodeM ∧
    View (initial.node R).X ((addrs R).map (tag R)) nodeR := by
  refine ⟨node_view soundL rfl ?_,node_view soundM rfl ?_,node_view soundR rfl ?_⟩ <;>
    intro x a b h e <;>
    have m := CutTree.Example.roots _ x (by rw [h]; simp) <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m <;>
    rcases m with rfl|rfl|rfl|rfl <;> cases h
  · cases e
  · exact ⟨.one 0,.tail _ (.head _),by rw [Nat.card_eq_fintype_card]; decide⟩
  · exact ⟨.one 1,.tail _ (.tail _ (.head _)),by rw [Nat.card_eq_fintype_card]; decide⟩
  · cases e
  · exact ⟨.one 2,.tail _ (.head _),by rw [Nat.card_eq_fintype_card]; decide⟩
  · exact ⟨.one 3,.tail _ (.tail _ (.head _)),by rw [Nat.card_eq_fintype_card]; decide⟩
  · cases e
  · cases e
  · exact ⟨.one 4,.tail _ (.head _),by rw [Nat.card_eq_fintype_card]; decide⟩
  · exact ⟨.one 5,.tail _ (.tail _ (.head _)),by rw [Nat.card_eq_fintype_card]; decide⟩
  · cases e

lemma node_ends : ends nodeL = {(0,false),(1,false)} + ({(0,true)} + ({(1,true)} + 0)) ∧
    ends nodeM = {(2,true)} + ({(2,false)} + ({(3,false)} + ({(3,true)} + 0))) ∧
    ends nodeR = {(4,true)} + ({(4,false)} + ({(5,false)} + ({(5,true)} + 0))) := by
  refine ⟨(ends_node [wide 0 pair,atom 0 true 0,atom 0 true 1]).trans ?_,
    (ends_node [thin 0 2,wide 0 (.one 2),atom 1 false 3,atom 1 true 3]).trans ?_,
    (ends_node [thin 0 4,wide 0 (.one 4),atom 2 false 5,atom 2 true 5]).trans ?_⟩ <;>
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Smaller.toks_atom,toks_wide]
    rfl

/-- The net joins the three presentations by the two cuts, and it is correct. -/
theorem net_good : net.Good := by
  obtain ⟨eL,eM,eR⟩ := node_ends
  have d₁ : Disjoint (ends nodeL) (ends nodeM) := by
    rw [eL,eM]
    refine Multiset.disjoint_left.mpr fun {u} a b => ?_
    simp only [Multiset.insert_eq_cons,Multiset.mem_add,Multiset.mem_cons,Multiset.mem_singleton,
      Multiset.notMem_zero,or_false] at a b
    grind
  have g₁ := (start_good (a:=wide 0 pair) (b:=thin 0 2) rfl soundL soundM d₁)
  have s₁ : Sound (Cell.hit (andVal (wide 0 pair) (thin 0 2)) :: (nodeL.tail ++ nodeM.tail)) := by
    obtain ⟨name,w⟩ := g₁.raw
    exact ⟨⟨name,w⟩,g₁.ne⟩
  have p₁ : Sound (Cell.hit (wide 0 (.one 2)) :: [Cell.hit (andVal (wide 0 pair) (thin 0 2)),
      .hit (atom 0 true 0),.hit (atom 0 true 1),.hit (atom 1 false 3),.hit (atom 1 true 3)]) := by
    refine s₁.perm ?_
    exact ((List.Perm.cons _ ((List.Perm.cons _ (.swap ..)).trans (.swap ..))).trans (.swap ..))
  have e₁ : ends (Cell.hit (wide 0 (.one 2)) :: [Cell.hit (andVal (wide 0 pair) (thin 0 2)),
      .hit (atom 0 true 0),.hit (atom 0 true 1),.hit (atom 1 false 3),.hit (atom 1 true 3)]) =
      {(2,false)} + (({(0,false),(1,false)} + {(2,true)}) + ({(0,true)} + ({(1,true)} +
        ({(3,false)} + ({(3,true)} + 0))))) := by
    refine (ends_node [wide 0 (.one 2),andVal (wide 0 pair) (thin 0 2),atom 0 true 0,atom 0 true 1,
      atom 1 false 3,atom 1 true 3]).trans ?_
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Smaller.toks_atom,toks_wide,toks_and]
    rfl
  have d₂ : Disjoint (ends (Cell.hit (wide 0 (.one 2)) :: [Cell.hit (andVal (wide 0 pair) (thin 0 2)),
      .hit (atom 0 true 0),.hit (atom 0 true 1),.hit (atom 1 false 3),.hit (atom 1 true 3)]))
      (ends nodeR) := by
    rw [e₁,eR]
    refine Multiset.disjoint_left.mpr fun {u} a b => ?_
    simp only [Multiset.insert_eq_cons,Multiset.mem_add,Multiset.mem_cons,Multiset.mem_singleton,
      Multiset.notMem_zero,or_false] at a b
    rcases b with rfl|rfl|rfl|rfl <;> simp at a
  have g₂ := start_good (a:=wide 0 (.one 2)) (b:=thin 0 4) rfl p₁ soundR d₂
  obtain ⟨name,w⟩ := g₂.raw
  refine ⟨?_,⟨name,w.perm ?_⟩,by simp [State.vals,net]⟩
  · intro c m
    rcases List.mem_pair.mp m with rfl|rfl <;> rfl
  · exact List.Perm.swap ..

/-! ## One class, in both orders -/

variable {Z : Annals diagram.Ω}

/-- The proofs of the cut-free nets that McKinley's reductions reach. -/
def Reached (Z : Annals diagram.Ω) : Prop := ∃ r, Steps net ⟨[],r⟩ ∧ View Z boundary r

def classes : Set (Set (Annals diagram.Ω)) :=
  {S | ∃ Z, Reached Z ∧ S = {Y | Z.toData.Iso Y.toData}}

lemma row_at (h : Reached Z) : Negatives Z ∧ hits Z aPos = 1 ∧ hits Z bPos = 1 := by
  obtain ⟨r,s,v⟩ := h
  have so := (s.good net_good).sound
  obtain rfl := result s
  have k {z : Addr} {c : ℕ} {s : Bool} {t : Expansion ℕ}
      (m : (z,Cell.hit (⟨lit c s,t⟩ : Val ℕ)) ∈ boundary.zip (roots pair)) :
      hits Z z = t.terms.card := view_hits diagram.external_target.inc CutTree.Example.external_list.1 v so m
  refine ⟨?_,k (t:=.one 3) (.tail _ (.tail _ (.head _))),
    k (t:=.one 5) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
  rintro x (rfl|rfl)
  · exact k (t:=.one 0) (.head _)
  · exact k (t:=.one 1) (.tail _ (.head _))

theorem exists_reached : ∃ Z, Reached Z := by
  obtain ⟨⟨cs,r⟩,rfl,s,g,-,-⟩ := theorem61 net_good
  have so := g.sound
  obtain rfl := result s
  obtain ⟨Z,v,-⟩ := Compound.realize (l:=roots pair) diagram.external_target.inc CutTree.Example.external_list.1
    (CutTree.Example.external_list.2.trans rfl) so
  exact ⟨Z,_,s,v⟩

/-- Every reached proof is a result of G8c in both orders. -/
theorem both_orders (h : Reached Z) :
    CutTree.Attains initial [CutTree.Example.e,CutTree.Example.f] Z ∧
    CutTree.Attains initial [CutTree.Example.f,CutTree.Example.e] Z := by
  obtain ⟨n,a,b⟩ := row_at h
  have p := CutTree.Example.ef_classes.mpr ⟨n,.inl a,.inl b⟩
  exact ⟨p,CutTree.Example.fe_classes.mpr ⟨p,a.trans b.symm⟩⟩

/-- McKinley's reductions give one class. It is one of the two classes of the order f, e and
one of the four classes of the order e, f. -/
theorem class_count : classes.ncard = 1 ∧
    classes ⊆ CutTree.Example.classes [CutTree.Example.e,CutTree.Example.f] ∧
    classes ⊆ CutTree.Example.classes [CutTree.Example.f,CutTree.Example.e] ∧
    (CutTree.Example.classes [CutTree.Example.e,CutTree.Example.f]).ncard = 4 ∧
    (CutTree.Example.classes [CutTree.Example.f,CutTree.Example.e]).ncard = 2 := by
  have move {l : List Bool} {Z : Annals diagram.Ω} (h : CutTree.Attains initial l Z) :
      {Y : Annals diagram.Ω | Z.toData.Iso Y.toData} ∈ CutTree.Example.classes l := by
    obtain ⟨X,o,i⟩ := h
    exact ⟨X,o,Set.ext fun _ => ⟨iso_trans i,iso_trans (iso_symm i)⟩⟩
  refine ⟨?_,?_,?_,CutTree.Example.class_counts⟩
  · obtain ⟨Z,h⟩ := exists_reached
    refine Set.ncard_eq_one.mpr ⟨{Y | Z.toData.Iso Y.toData},Set.ext fun S => ⟨?_,?_⟩⟩
    · rintro ⟨Y,k,rfl⟩
      obtain ⟨n,a,b⟩ := row_at h
      obtain ⟨m,c,d⟩ := row_at k
      have i := (CutTree.Example.same_row n m).mpr ⟨a.trans c.symm,b.trans d.symm⟩
      exact Set.ext fun _ => ⟨iso_trans i,iso_trans (iso_symm i)⟩
    · rintro rfl
      exact ⟨Z,h,rfl⟩
  · rintro _ ⟨Z,h,rfl⟩
    exact move (both_orders h).1
  · rintro _ ⟨Z,h,rfl⟩
    exact move (both_orders h).2

end ThreeNodes

end PWS.LKStar.McKinley
