import ProofsWithoutSyntax.LKStarG12Run
import ProofsWithoutSyntax.LKStarG6Match

/-!
# a8 · A closed set of nodes splits at a tensor

If every root of a closed part of a correct forest is a tensor or has no successor, then the removal
of one of these tensors separates its two successors (`divide`). This is `Ports.matching_split`
for the tensor roots, where two arms are linked if a wire joins them.
-/

namespace PWS.LKStar.McKinley.Shape

open Relation Ports

variable {V T : Type} {X : Shape V T} {G : Set V} {a b c r v : V}

/-- Every tensor with a successor has two. -/
def Full (X : Shape V T) : Prop := ∀ {n x}, X.tens n → X.arc n x → ∃ y, y ≠ x ∧ X.arc n y

lemma exists_root (X : Shape V T) (h : v ∈ G) : ∃ r, X.Root G r ∧ X.Below r v := by
  induction q : X.depth v using Nat.strong_induction_on generalizing v with
  | _ q ih =>
    by_cases e : ∃ m, X.arc m v ∧ m ∈ G
    · obtain ⟨m,a,g⟩ := e
      obtain ⟨r,hr,b⟩ := ih _ (q ▸ X.deep a) g rfl
      exact ⟨r,hr,b.tail a⟩
    · exact ⟨v,⟨h,fun m a g => e ⟨m,a,g⟩⟩,.refl⟩

/-- G without r falls into the two parts below c₁ and c₂. -/
structure Cut (X : Shape V T) (G : Set V) (r : V) (G₁ G₂ : Set V) (c₁ c₂ : V) : Prop where
  root : X.Root G r
  tens : X.tens r
  arc₁ : X.arc r c₁
  arc₂ : X.arc r c₂
  mem₁ : c₁ ∈ G₁
  mem₂ : c₂ ∈ G₂
  part₁ : X.Part G₁
  part₂ : X.Part G₂
  disj : ∀ z ∈ G₁, z ∉ G₂
  out₁ : r ∉ G₁
  out₂ : r ∉ G₂
  all : ∀ z, z ∈ G ↔ z = r ∨ z ∈ G₁ ∨ z ∈ G₂

lemma Cut.symm {G₁ G₂ : Set V} {c₁ c₂ : V} (h : X.Cut G r G₁ G₂ c₁ c₂) : X.Cut G r G₂ G₁ c₂ c₁ :=
  ⟨h.root,h.tens,h.arc₂,h.arc₁,h.mem₂,h.mem₁,h.part₂,h.part₁,fun z a b => h.disj z b a,h.out₂,
    h.out₁,fun z => (h.all z).trans (or_congr Iff.rfl or_comm)⟩

/-- One step in G that avoids r. -/
def Near (X : Shape V T) (G : Set V) (r a b : V) : Prop :=
  (X.arc a b ∨ X.arc b a ∨ ∃ u, a = X.leaf u ∧ b = X.leaf (X.w u)) ∧ b ∈ G ∧ b ≠ r

set_option maxHeartbeats 800000 in
theorem divide (ok : X.Correct) (full : X.Full) (P : X.Part G)
    (only : ∀ r c, X.Root G r → X.arc r c → X.tens r) (h : X.Root G a) (e : X.arc a b) :
    ∃ r G₁ G₂ c₁ c₂, X.Cut G r G₁ G₂ c₁ c₂ := by
  classical
  let A : Set V := {r | X.Root G r ∧ ∃ c, X.arc r c}
  have pair (r : V) : ∃ f : Bool → V, r ∈ A → f false ≠ f true ∧ ∀ i, X.arc r (f i) := by
    by_cases m : r ∈ A
    · obtain ⟨hr,c,k⟩ := m
      obtain ⟨d,n,k'⟩ := full (only r c hr k) k
      exact ⟨fun i => if i then d else c,fun _ => ⟨by simpa using n.symm,by rintro (_|_) <;> simpa⟩⟩
    · exact ⟨fun _ => r,fun k => (m k).elim⟩
  choose kid hk using pair
  let ch (x : Port V) : V := kid x.1 x.2
  have ch_arc {x : Port V} (m : x.1 ∈ A) : X.arc x.1 (ch x) := (hk x.1 m).2 x.2
  have ch_ne {x y : Port V} (m : x.1 ∈ A) (e : x.1 = y.1) (q : ch x = ch y) : x = y := by
    obtain ⟨r,i⟩ := x
    obtain ⟨r',j⟩ := y
    obtain rfl : r = r' := e
    have := (hk r m).1
    cases i <;> cases j
    · rfl
    · exact (this q).elim
    · exact (this q.symm).elim
    · rfl
  -- the port above a node
  have uniq {x y : Port V} {z : V} (m : x.1 ∈ A) (m' : y.1 ∈ A) (p : X.Below (ch x) z)
      (q : X.Below (ch y) z) : x = y := by
    have r₁ : x.1 = y.1 := root_eq P m.1 m'.1 (.head (ch_arc m) p) (.head (ch_arc m') q)
    exact ch_ne m r₁ (same (ch_arc m) (r₁ ▸ ch_arc m') p q)
  let R (x y : Port V) : Prop :=
    ∃ u, X.Below (ch x) (X.leaf u) ∧ X.Below (ch y) (X.leaf (X.w u))
  have rs : ∀ ⦃x y⦄, R x y → R y x := by
    rintro x y ⟨u,p,q⟩
    exact ⟨X.w u,q,by rwa [X.invol]⟩
  have fin : A.Finite := X.fin.subset fun r m => ⟨m.2.choose,.inr m.2.choose_spec⟩
  have free : Free A R := by
    rintro U d ne ⟨f,hf⟩
    have g₀ (x : Port V) : ∃ u, x ∈ ends U → X.Below (ch x) (X.leaf u) ∧
        X.Below (ch (f x)) (X.leaf (X.w u)) := by
      by_cases m : x ∈ ends U
      · obtain ⟨u,h⟩ := (hf x m).2.2.2
        exact ⟨u,fun _ => h⟩
      · obtain ⟨r,mr⟩ := ne
        obtain ⟨u,-⟩ := (hf (r,true) mr).2.2.2
        exact ⟨u,fun k => (m k).elim⟩
    choose g₁ h₁ using g₀
    let g (x : Port V) : T := if WellOrderingRel x (f x) then g₁ x else X.w (g₁ (f x))
    have below {x} (m : x ∈ ends U) : X.Below (ch x) (X.leaf (g x)) := by
      by_cases l : WellOrderingRel x (f x)
      · simp only [g,l,ite_true]; exact (h₁ x m).1
      · simp only [g,l,ite_false]
        have := (h₁ (f x) (hf x m).1).2
        rwa [(hf x m).2.1] at this
    have back {x} (m : x ∈ ends U) : g (f x) = X.w (g x) := by
      have n := (hf x m).2.2.1
      have i := (hf x m).2.1
      rcases trichotomous_of WellOrderingRel x (f x) with l|l|l
      · have l' : ¬ WellOrderingRel (f x) x := fun k => asymm_of WellOrderingRel l k
        simp only [g,l,ite_true,i,l',ite_false]
      · exact (n l.symm).elim
      · have l' : ¬ WellOrderingRel x (f x) := fun k => asymm_of WellOrderingRel l k
        simp only [g,l,ite_true,i,l',ite_false,X.invol]
    have mA {x} (m : x ∈ ends U) : x.1 ∈ A := d m
    -- a node of G over a chosen wire is a root or lies below the port of the wire
    have place {v x} (m : x ∈ ends U) (hv : v ∈ G) (q : X.Below v (X.leaf (g x))) :
        v = x.1 ∨ X.Below (ch x) v := by
      have ar := ch_arc (mA m)
      rcases total q (.head ar (below m)) with z|z
      · rcases z.cases_tail with e|⟨p,z,e⟩
        · exact .inl e.symm
        · exact ((mA m).1.2 p e (P.below z hv)).elim
      · rcases z.cases_head with e|⟨c,k,z⟩
        · exact .inl e.symm
        · exact .inr (same ar k (below m) (z.trans q) ▸ z)
    obtain ⟨σ₀,c₀⟩ := Run.exists_choice X
    let σ (v : V) : V := if h : ∃ z, X.arc v z ∧ ∃ x ∈ ends U, X.Below z (X.leaf (g x)) ∧
      X.Below (ch x) v then h.choose else σ₀ v
    have cσ : X.Choice σ := by
      intro m n t e
      by_cases h : ∃ z, X.arc m z ∧ ∃ x ∈ ends U, X.Below z (X.leaf (g x)) ∧ X.Below (ch x) m
      · simp only [σ,dite_eq_left h]; exact h.choose_spec.1
      · simp only [σ,dite_eq_right h]; exact c₀ t e
    have kept {v z x} (m : x ∈ ends U) (hv : v ∈ G) (e : X.arc v z)
        (q : X.Below z (X.leaf (g x))) : X.Kept σ v z := by
      refine ⟨e,or_iff_not_imp_left.mpr fun t => ?_⟩
      have pl := (place m hv (.head e q)).resolve_left
        fun k => t (k ▸ only _ _ (mA m).1 (ch_arc (mA m)))
      have h : ∃ z, X.arc v z ∧ ∃ x ∈ ends U, X.Below z (X.leaf (g x)) ∧ X.Below (ch x) v :=
        ⟨z,e,x,m,q,pl⟩
      simp only [σ,dite_eq_left h]
      obtain ⟨e',y,my,q',pl'⟩ := h.choose_spec
      obtain rfl := uniq (mA m) (mA my) pl pl'
      exact same e e' q q'
    let S : Set V := {v | v ∈ G ∧ ∃ x ∈ ends U, X.Below v (X.leaf (g x))}
    have fS : S.Finite := X.fin.subset fun v ⟨_,x,_,q⟩ => by
      rcases q.cases_head with rfl|⟨z,e,_⟩
      · exact (X.hung _).imp fun _ => .inl
      · exact ⟨z,.inr e⟩
    refine cyclic fS ?_ ?_ (ok σ cσ)
    · obtain ⟨r,mr⟩ := ne
      have m : (r,true) ∈ ends U := mr
      exact ⟨r,(mA m).1.1,_,m,.head (ch_arc (mA m)) (below m)⟩
    · rintro v ⟨hv,x,m,q⟩
      rcases place m hv q with rfl|pl
      · have m' : flip x ∈ ends U := m
        have a₁ := ch_arc (mA m)
        have a₂ : X.arc x.1 (ch (flip x)) := ch_arc (mA m')
        exact ⟨ch x,⟨P.down a₁ hv,x,m,below m⟩,ch (flip x),⟨P.down a₂ hv,_,m',below m'⟩,
          fun q => flip_ne x (ch_ne (y:=flip x) (mA m) rfl q).symm,.inl (kept m hv a₁ (below m)),
          .inl (kept m' hv a₂ (below m'))⟩
      obtain ⟨p,hp,e⟩ : ∃ p ∈ G, X.arc p v := by
        rcases pl.cases_tail with e|⟨p,z,e⟩
        · exact ⟨x.1,(mA m).1.1,e ▸ ch_arc (mA m)⟩
        · exact ⟨p,P.below z (P.down (ch_arc (mA m)) (mA m).1.1),e⟩
      have up : p ∈ S ∧ (X.graph σ).Adj v p := ⟨⟨hp,x,m,.head e q⟩,.inr (.inl (kept m hp e q))⟩
      rcases q.cases_head with rfl|⟨z,e',q'⟩
      · refine ⟨p,up.1,X.leaf (X.w (g x)),⟨P.wire hv,f x,(hf x m).1,?_⟩,?_,up.2,.inr (.inr ⟨_,rfl,rfl⟩)⟩
        · rw [back m]
        · rintro rfl; exact X.stop e
      · refine ⟨p,up.1,z,⟨P.down e' hv,x,m,q'⟩,?_,up.2,.inl (kept m hv e' q')⟩
        rintro rfl
        have := X.deep e; have := X.deep e'; omega
  obtain ⟨i,mi,col,di,dj,dr⟩ := matching_split fin ⟨a,h,b,e⟩ rs free
  -- what is connected to the first arm of i has its colour
  let c₁ := ch (i,false)
  let c₂ := ch (i,true)
  have a₁ : X.arc i c₁ := ch_arc (x:=(i,false)) mi
  have a₂ : X.arc i c₂ := ch_arc (x:=(i,true)) mi
  have ne_root {z} (e : X.arc i z) : z ≠ i := by
    rintro rfl; exact (X.deep e).false
  let Q (v : V) : Prop := (∃ x ∈ ends A, col x = col (i,false) ∧
      (v = x.1 ∧ x.1 ≠ i ∨ X.Below (ch x) v)) ∨
    ∃ u, v = X.leaf u ∧ X.Root G v ∧ ∃ x ∈ ends A, col x = col (i,false) ∧
      X.Below (ch x) (X.leaf (X.w u))
  have keep {v z} (hv : v ∈ G) (n : X.Near G i v z) (q : Q v) : Q z := by
    obtain ⟨n,hz,zi⟩ := n
    rcases q with ⟨x,m,cx,q|q⟩|⟨u,rfl,rt,x,m,cx,q⟩
    · obtain ⟨rfl,xi⟩ := q
      have root := (show x.1 ∈ A from m).1
      rcases n with e|e|⟨u,e,-⟩
      · obtain ⟨j,rfl⟩ : ∃ j, z = ch (x.1,j) := by
          have t := only _ _ root e
          have n₁ : ch (x.1,false) ≠ ch (x.1,true) := (hk x.1 m).1
          rcases X.two t (ch_arc (x:=(x.1,false)) m) (ch_arc (x:=(x.1,true)) m) e with q|q|q
          · exact (n₁ q).elim
          · exact ⟨_,q.symm⟩
          · exact ⟨_,q.symm⟩
        refine .inl ⟨(x.1,j),m,?_,.inr .refl⟩
        have := dj x.1 m xi
        rw [← cx]
        obtain ⟨r,b⟩ := x
        cases b <;> cases j
        · rfl
        · exact this.symm
        · exact this
        · rfl
      · exact (root.2 _ e hz).elim
      · obtain ⟨c,k⟩ := (show x.1 ∈ A from m).2
        exact (X.stop (e ▸ k)).elim
    · rcases n with e|e|⟨u,rfl,rfl⟩
      · exact .inl ⟨x,m,cx,.inr (q.tail e)⟩
      · refine .inl ⟨x,m,cx,?_⟩
        rcases q.cases_tail with e'|⟨p,q,e'⟩
        · have : z = x.1 := X.one e (e' ▸ ch_arc (show x.1 ∈ A from m))
          exact .inl ⟨this,this ▸ zi⟩
        · exact .inr (X.one e e' ▸ q)
      · obtain ⟨r,hr,b⟩ := exists_root X hz
        rcases b.cases_head with e|⟨c,k,b⟩
        · subst e
          exact .inr ⟨_,rfl,hr,x,m,cx,by rwa [X.invol]⟩
        · have mr : r ∈ A := ⟨hr,c,k⟩
          obtain ⟨j,hj⟩ : ∃ j, c = ch (r,j) := by
            have n₁ : ch (r,false) ≠ ch (r,true) := (hk r mr).1
            rcases X.two (only _ _ hr k) (ch_arc (x:=(r,false)) mr) (ch_arc (x:=(r,true)) mr) k
              with q|q|q
            · exact (n₁ q).elim
            · exact ⟨_,q.symm⟩
            · exact ⟨_,q.symm⟩
          subst hj
          exact .inl ⟨(r,j),mr,(dr x m _ mr ⟨u,q,b⟩).symm.trans cx,.inr b⟩
    · rcases n with e|e|⟨u',e,rfl⟩
      · exact (X.stop e).elim
      · exact (rt.2 _ e hz).elim
      · obtain rfl := X.inj e
        exact .inl ⟨x,m,cx,.inr q⟩
  let G₁ : Set V := {v | ReflTransGen (X.Near G i) c₁ v}
  let G₂ : Set V := {v | v ∈ G ∧ v ≠ i ∧ v ∉ G₁}
  have in₁ {v} (h : v ∈ G₁) : v ∈ G ∧ v ≠ i := by
    rcases h.cases_tail with e|⟨_,_,n⟩
    · rw [e]; exact ⟨P.down a₁ mi.1.1,ne_root a₁⟩
    · exact n.2
  have q₁ {v} (h : v ∈ G₁) : Q v := by
    have : v ∈ G ∧ Q v := by
      induction h with
      | refl => exact ⟨P.down a₁ mi.1.1,.inl ⟨(i,false),mi,rfl,.inr .refl⟩⟩
      | tail _ n ih => exact ⟨n.2.1,keep ih.1 n ih.2⟩
    exact this.2
  have no_i {m n} (e : X.arc m n) (hm : m ∈ G) : n ≠ i := by
    rintro rfl; exact mi.1.2 m e hm
  have leaf_i {u} : X.leaf u ≠ i := fun e => X.stop (e ▸ a₁)
  refine ⟨i,G₁,G₂,c₁,c₂,mi.1,only _ _ mi.1 a₁,a₁,a₂,.refl,⟨P.down a₂ mi.1.1,ne_root a₂,fun h => ?_⟩,
    ⟨fun e h => h.tail ⟨.inl e,P.down e (in₁ h).1,no_i e (in₁ h).1⟩,
      fun h => h.tail ⟨.inr (.inr ⟨_,rfl,rfl⟩),P.wire (in₁ h).1,leaf_i⟩⟩,
    ⟨fun e h => ⟨P.down e h.1,no_i e h.1,fun k => h.2.2 (k.tail ⟨.inr (.inl e),h.1,h.2.1⟩)⟩,
      fun {u} h => ⟨P.wire h.1,leaf_i,fun k => h.2.2 (k.tail
        ⟨.inr (.inr ⟨X.w u,rfl,by rw [X.invol]⟩),h.1,h.2.1⟩)⟩⟩,
    fun z h k => k.2.2 h,fun h => (in₁ h).2 rfl,fun h => h.2.1 rfl,fun z => ?_⟩
  · rcases q₁ h with ⟨x,m,cx,⟨e,_⟩|q⟩|⟨u,_,rt,_⟩
    · exact (show x.1 ∈ A from m).1.2 i (e ▸ a₂) mi.1.1
    · obtain rfl := uniq (y:=(i,true)) m mi q .refl
      exact di cx.symm
    · exact rt.2 i a₂ mi.1.1
  · constructor
    · intro h
      by_cases e : z = i
      · exact .inl e
      by_cases k : z ∈ G₁
      · exact .inr (.inl k)
      · exact .inr (.inr ⟨h,e,k⟩)
    · rintro (rfl|h|h)
      · exact mi.1.1
      · exact (in₁ h).1
      · exact h.1

end PWS.LKStar.McKinley.Shape
