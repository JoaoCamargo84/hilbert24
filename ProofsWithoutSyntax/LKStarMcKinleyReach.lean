import ProofsWithoutSyntax.LKStarMcKinleySteps
import ProofsWithoutSyntax.LKStarCompoundBoard
import ProofsWithoutSyntax.LKStarCutGrid

/-!
# McKinley's reductions between Annals proofs

Two cut-free proofs with used cut ports give a net with one cut. Its reducts without
cuts are compared with the results of G8b over the same roots. A reduct always lies in
the G6 image. In the contracted example of G8a one of the two G8b classes is not reached
by any sequence of basic reductions, with any choice of the copied subnets.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows
open PWS.LKStar.Compound (Cell Row Rows Sound live ends View FitsAt Layout Picture)
open Perm (Val andVal Addr ASeq NetAt)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A B : Formula}
  {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {zs ws : List Addr} {l m r : Rows} {a b : Val ℕ}

/-- The join of two nets by a cut is AC-correct. -/
theorem start_good (f : b.1 = a.1.dual) (h : Sound (.hit a :: l)) (k : Sound (.hit b :: m))
    (d : Disjoint (ends (.hit a :: l)) (ends (.hit b :: m))) : State.Good ⟨[⟨a,b⟩],l ++ m⟩ := by
  have B := Build.tensor (a:=a) (b:=b) h.build k.build
  have e : live (.hit (andVal a b) :: (l ++ m)) = andVal a b :: (live l ++ live m) := by simp
  have S : Sound (.hit (andVal a b) :: (l ++ m)) := by
    refine Compound.sound_of (by rw [e]; exact B) ?_
    have p : ends (.hit (andVal a b) :: (l ++ m)) = ends (.hit a :: l) + ends (.hit b :: m) := by
      simp only [ends,e,Compound.live_hit,bag_cons,bag_append,toks_and]
      exact add_add_add_comm _ _ _ _
    rw [p]
    exact Multiset.nodup_add.mpr ⟨h.nd,k.nd,d⟩
  refine ⟨?_,?_,by simp [State.vals]⟩
  · intro c m
    obtain rfl := List.mem_singleton.mp m
    exact f
  · obtain ⟨n,q⟩ := S.raw
    rw [e] at q
    refine ⟨n,?_⟩
    have : State.vals ⟨[⟨a,b⟩],l ++ m⟩ = andVal a b :: (live l ++ live m) := by
      simp [State.vals,Cut.val]
    rw [this]; exact q

/-- Z is a cut-free reduct of the cut of X against Y. The presentations by nets and the
order of the roots are arbitrary. -/
def Reaches (i j : Addr) (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) : Prop :=
  ∃ (zs ws : List Addr) (a b : Val ℕ) (l m r : Rows),
    Enumerates Γ (i :: zs) ∧ Enumerates Δ (j :: ws) ∧
    View X (i :: zs) (.hit a :: l) ∧ View Y (j :: ws) (.hit b :: m) ∧
    Sound (.hit a :: l) ∧ Sound (.hit b :: m) ∧
    Disjoint (ends (.hit a :: l)) (ends (.hit b :: m)) ∧ Steps ⟨[⟨a,b⟩],l ++ m⟩ ⟨[],r⟩ ∧ View Z (zs ++ ws) r

/-- Every reduct passes the test of G6. -/
theorem Reaches.joinOK (h : Reaches i j X Y Z) (f : Compound.Frame Γ Δ Ω i j A)
    (o : Perm.Incomp Ω) : JoinOK Z := by
  obtain ⟨zs,ws,a,b,l,m,r,e,d,p,q,h,k,n,s,v⟩ := h
  have ha : some A = some a.1 := f.first.symm.trans (List.cons.inj p.1).1
  have hb : some A.dual = some b.1 := f.second.symm.trans (List.cons.inj q.1).1
  have fit : b.1 = a.1.dual := by rw [← Option.some.inj ha,← Option.some.inj hb]
  exact v.join o (f.enumerates e d) (s.good (start_good fit h k n)).sound

/-! ## A class of G8b that the reductions miss -/

namespace Grid

open Atomic.Grid (side goal frame ok out w ctx tensor)

abbrev P : Formula := lit 0 false
abbrev N : Formula := lit 0 true

/-- One witness with the arms p and q over the conjunction of the positive port. -/
def cross (p q : Tree ℕ P) : Val ℕ := andVal ⟨P,p⟩ ⟨P,q⟩

/-- Both trees of a cut are literals, and the positive one has a single wire. -/
def Thin (c : Cut ℕ) : Prop := ∃ x T, c = ⟨⟨N,(Expansion.one x : Expansion ℕ)⟩,⟨P,T⟩⟩ ∨
  c = ⟨⟨P,T⟩,⟨N,(Expansion.one x : Expansion ℕ)⟩⟩

/-- The cut before the contraction. A wire of the witness is in the positive port. -/
def Wide (cs : List (Cut ℕ)) (p : Tree ℕ P) : Prop := ∃ T U : Expansion ℕ, T.terms.card = 2 ∧
  (∃ x ∈ Expansion.terms p, x ∈ T.terms) ∧ (cs = [⟨⟨N,T⟩,⟨P,U⟩⟩] ∨ cs = [⟨⟨P,U⟩,⟨N,T⟩⟩])

/-- The invariant: the second root keeps one witness. -/
def Keeps (M : State ℕ) : Prop := ∃ c p q, M.roots = [c,.hit (cross p q)] ∧
  (Wide M.cuts p ∨ ∀ c ∈ M.cuts, Thin c)

lemma cell_sub {κ : Type} (f : Token ℕ → Expansion κ) (p q : Tree ℕ P) :
    cell (some ∘ subV f) (.hit (cross p q)) =
      .hit (andVal ⟨P,sub f P p⟩ ⟨P,sub f P q⟩) := by
  change Cell.hit (subV f (andVal _ _)) = _
  rw [subV_and]; rfl

lemma sub_one {κ : Type} (f : Token ℕ → Expansion κ) (a : ℕ) (s : Bool) (x : ℕ) :
    sub f (lit a s) (Expansion.one x : Expansion ℕ) = f (x,s) := by
  change join _ _ = _
  simp [join,Expansion.one]

lemma terms_ext {α : Type} {s t : Expansion α} (h : s.terms = t.terms) : s = t := by
  cases s; cases t; cases h; rfl

lemma one_of_card {α : Type} {s : Expansion α} (h : s.terms.card = 1) : ∃ x, s = .one x := by
  obtain ⟨x,e⟩ := Multiset.card_eq_one.mp h
  exact ⟨x,terms_ext e⟩

lemma dup_cross {S : Set ℕ} {p q : Tree ℕ P} {x : ℕ} (h : x ∈ Expansion.terms p) (n : x ∉ S) :
    dupV S (cross p q) = andVal ⟨P,dup S P p⟩ ⟨P,dup S P q⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change join (Expansion.one _) _ = Expansion.one _
  have w : ¬ Within S (supp P p + supp P q) := fun k => n (k (x,false)
    (Multiset.mem_add.mpr (.inl (by rw [supp_lit]; exact Multiset.mem_map_of_mem _ h))))
  apply terms_ext
  simp only [join,Expansion.one,Multiset.singleton_bind]
  rw [pair,ite_eq_right w]
  rfl

theorem Keeps.step {M M' : State ℕ} (h : Keeps M) (s : Step M M') : Keeps M' := by
  obtain ⟨c,p,q,hr,h⟩ := h
  cases s with
  | @order cs ds r e =>
    refine ⟨c,p,q,hr,h.imp ?_ fun h c m => h c (e.mem_iff.mpr m)⟩
    rintro ⟨T,U,a,b,rfl|rfl⟩
    · exact ⟨T,U,a,b,.inl (List.singleton_perm.mp e).symm⟩
    · exact ⟨T,U,a,b,.inr (List.singleton_perm.mp e).symm⟩
  | @turn x y cs r =>
    refine ⟨c,p,q,hr,h.imp ?_ ?_⟩
    · rintro ⟨T,U,a,b,e|e⟩ <;> cases e
      · exact ⟨T,U,a,b,.inr rfl⟩
      · exact ⟨T,U,a,b,.inl rfl⟩
    · intro h d m
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨x,T,e|e⟩ := h _ List.mem_cons_self <;> cases e
        · exact ⟨x,T,.inr rfl⟩
        · exact ⟨x,T,.inl rfl⟩
      · exact h d (List.mem_cons_of_mem _ m)
  | logical =>
    rcases h with ⟨T,U,-,-,e|e⟩|h
    · cases congrArg (fun l : List (Cut ℕ) => l.head?.map fun c => c.left.1) e
    · cases congrArg (fun l : List (Cut ℕ) => l.head?.map fun c => c.left.1) e
    · obtain ⟨x,T,e|e⟩ := h _ List.mem_cons_self <;>
      cases congrArg (fun c : Cut ℕ => c.left.1) e
  | @yank a x T cs r =>
    obtain rfl : r = [c,.hit (cross p q)] := hr
    rcases h with ⟨T',U,k,-,e|e⟩|h
    · obtain ⟨e,-⟩ := List.cons.inj e
      have e := congrArg Cut.left e
      cases e
      simp [Expansion.one] at k
    · cases congrArg (fun l : List (Cut ℕ) => l.head?.map fun c => c.left.1) e
    refine ⟨_,_,_,congrArg (fun z => [_,z]) (cell_sub _ p q),.inr ?_⟩
    intro d' m
    obtain ⟨d,m',rfl⟩ := List.mem_map.mp m
    have one (y) : put x true T (y,true) = .one y := by simp [put]
    obtain ⟨y,U,rfl|rfl⟩ := h d (List.mem_cons_of_mem _ m')
    · exact ⟨y,_,.inl (by simp only [Cut.map,subV,sub_one,one]; rfl)⟩
    · exact ⟨y,_,.inr (by simp only [Cut.map,subV,sub_one,one]; rfl)⟩
  | @contraction C pos k s₁ s₂ t S cs r w n V =>
    obtain rfl : r = [c,.hit (cross p q)] := hr
    have two {s : Expansion ℕ} (e : (⟨C,contract k s₁ s₂⟩ : Val ℕ) = ⟨N,s⟩) :
        ∃ u v : Expansion ℕ, (⟨C,s₁⟩ : Val ℕ) = ⟨N,u⟩ ∧ (⟨C,s₂⟩ : Val ℕ) = ⟨N,v⟩ ∧
          s.terms = u.terms + v.terms := by
      cases congrArg Sigma.fst e
      cases k
      cases e
      exact ⟨s₁,s₂,rfl,rfl,rfl⟩
    have big (u : Expansion ℕ) : 0 < u.terms.card := Multiset.card_pos.mpr u.nonempty
    rcases h with ⟨T,U,card,⟨x,xp,xT⟩,e|e⟩|h
    · obtain ⟨e₀,rfl⟩ := List.cons.inj e
      obtain ⟨u,v,eu,ev,sum⟩ := two (s:=T) (congrArg (fun c : Cut ℕ => c.left) e₀)
      have et : t = ⟨P,U⟩ := congrArg (fun c : Cut ℕ => c.right) e₀
      rw [sum,Multiset.card_add] at card
      have := big u
      have := big v
      obtain ⟨y,rfl⟩ := one_of_card (s:=u) (by omega)
      obtain ⟨z,rfl⟩ := one_of_card (s:=v) (by omega)
      have xS : x ∉ S := by
        have e₁ : supp C s₁ = {(y,true)} := by
          have : supp C s₁ = Perm.Val.toks (⟨C,s₁⟩ : Val ℕ) := rfl
          rw [this,eu]
          exact supp_lit (a:=0) (s:=true) (Expansion.one y : Expansion ℕ)
        have e₂ : supp C s₂ = {(z,true)} := by
          have : supp C s₂ = Perm.Val.toks (⟨C,s₂⟩ : Val ℕ) := rfl
          rw [this,ev]
          exact supp_lit (a:=0) (s:=true) (Expansion.one z : Expansion ℕ)
        refine n (x,true) ?_
        rw [e₁,e₂]
        rw [sum] at xT
        rcases Multiset.mem_add.mp xT with m|m <;> cases Multiset.mem_singleton.mp m <;> simp
      refine ⟨cell (some ∘ subV number) (cell (some ∘ dupV S) c),
        sub number P (dup S P p),sub number P (dup S P q),?_,.inr ?_⟩
      · change [_,cell (some ∘ subV number) (.hit (dupV S (cross p q)))] = _
        rw [dup_cross xp xS]
        refine congrArg (fun z => [_,z]) ?_
        change Cell.hit (subV number (andVal _ _)) = _
        rw [subV_and]; rfl
      · intro d' m
        rw [eu,ev,et] at m
        obtain ⟨d,m₁,rfl⟩ := List.mem_map.mp m
        simp only [List.flatMap_nil,List.mem_cons,List.not_mem_nil,or_false] at m₁
        rcases m₁ with rfl|rfl
        · exact ⟨fresh (y,false),_,.inl (by simp only [Cut.map,subV,sub_one]; rfl)⟩
        · exact ⟨fresh (z,false),_,.inl (by simp only [Cut.map,subV,sub_one]; rfl)⟩
    · have e := congrArg (fun l : List (Cut ℕ) => l.head?.map fun c => c.left.1) e
      obtain rfl : C = P := Option.some.inj e
      cases pos
    · obtain ⟨x,T,e|e⟩ := h _ List.mem_cons_self
      · obtain ⟨u,v,-,-,sum⟩ := two (s:=.one x) (by exact congrArg (fun c : Cut ℕ => c.left) e)
        have := congrArg Multiset.card sum
        simp [Expansion.one] at this
        have := big u
        have := big v
        omega
      · obtain rfl : C = P := congrArg (fun c : Cut ℕ => c.left.1) e
        cases pos
  | weak₁ | weak₂ =>
    rcases h with ⟨T,U,-,-,e|e⟩|h
    · cases congrArg (fun l : List (Cut ℕ) => l.head?.map fun c => c.left.1) e
    · cases congrArg (fun l : List (Cut ℕ) => l.head?.map fun c => c.left.1) e
    · obtain ⟨x,T,e|e⟩ := h _ List.mem_cons_self <;>
      cases congrArg (fun c : Cut ℕ => c.left.1) e

theorem Keeps.steps {M M' : State ℕ} (h : Keeps M) (s : Steps M M') : Keeps M' := by
  induction s with
  | refl => exact h
  | tail _ s ih => exact ih.step s

/-! ### The two inputs in any presentation -/

lemma only_root {s : Bool} {ws : List Addr} (e : Enumerates (ctx s) ([2] :: ws)) : ws = [w s] := by
  have all {z} (m : z ∈ ws) : z = w s :=
    Atomic.Grid.residual s (fun k => (List.nodup_cons.mp e.1).1 (by have k : z = [2] := k; rwa [k] at m))
      ((e.2 z).mp (List.mem_cons_of_mem _ m))
  have there : w s ∈ ws := by
    have : w s ∈ [2] :: ws := (e.2 _).mpr (by cases s <;> simp [ctx,w,Perm.axOp])
    refine (List.mem_cons.mp this).resolve_left ?_
    cases s <;> simp [w]
  cases ws with
  | nil => cases there
  | cons y ws =>
    obtain rfl := all List.mem_cons_self
    cases ws with
    | nil => rfl
    | cons z ws =>
      obtain rfl := all (z:=z) (by simp)
      exact absurd e.1 (by simp)

lemma start_keeps {b : Val ℕ} {c c₁ : Cell ℕ} {U : Expansion ℕ}
    (v : View (side true).X [[2],w true] [.hit b,c₁]) (k : Sound [.hit b,c₁]) :
    Keeps ⟨[⟨⟨P,U⟩,b⟩],[c,c₁]⟩ := by
  have t := v.1
  have hb : N = b.1 := Option.some.inj (List.cons.inj t).1
  have hc : conj P P = c₁.ty := Option.some.inj (List.cons.inj (List.cons.inj t).2).1
  obtain ⟨B,T⟩ := b
  cases hb
  have en : Enumerates (side true).Γ [[2],w true] := by
    refine ⟨by simp [w],fun z => ?_⟩
    constructor
    · intro m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> simp [side,ctx,w,Perm.axOp]
    · intro m
      by_cases e : z = [2]
      · simp [e]
      · simp [Atomic.Grid.residual true e m]
  have J := v.joins (Atomic.Grid.ctx_incomp true) en k
  rw [Atomic.Grid.input_joins] at J
  cases c₁ with
  | gap A => simp [Compound.weight,Cell.val,mass,tensorCount] at J
  | hit u =>
    obtain ⟨C,t'⟩ := u
    cases hc
    have J : 1 = 0 + (((Expansion.terms t').map fun _ => 1 + (0 + 0)).sum + 0) := J
    have J : (Expansion.terms t').card = 1 := by simpa using J.symm
    obtain ⟨⟨p,q⟩,rfl⟩ := one_of_card (s:=(t' : Expansion (Tree ℕ P × Tree ℕ P))) J
    have C := v.card en.1 k
    have b₁ : ends [.hit ⟨N,T⟩,.hit (cross p q)] =
        (Expansion.terms T).map (·,true) + ((Expansion.terms p).map (·,false) +
          (Expansion.terms q).map (·,false)) := by
      simp only [ends,Compound.live_hit,bag_cons]
      have e₁ : Perm.Val.toks (⟨N,T⟩ : Val ℕ) = (Expansion.terms T).map (·,true) :=
        supp_lit (a:=0) (s:=true) T
      have e₂ : Perm.Val.toks (cross p q) = (Expansion.terms p).map (·,false) +
          (Expansion.terms q).map (·,false) := by
        rw [cross,toks_and]
        exact congrArg₂ _ (supp_lit (a:=0) (s:=false) p) (supp_lit (a:=0) (s:=false) q)
      rw [e₁,e₂]
      exact congrArg₂ _ rfl (add_zero _)
    have four : Nat.card (side true).X.W = 4 := by
      rw [Nat.card_congr (side true).d.e.symm]
      change Nat.card (Bool × Bool) = 4
      simp
    change _ = (ends [.hit ⟨N,T⟩,.hit (cross p q)]).card at C
    have nd : (ends [.hit ⟨N,T⟩,.hit (cross p q)]).Nodup := k.nd
    have pa : Paired (live [.hit ⟨N,T⟩,.hit (cross p q)]) := k.raw.choose_spec.paired
    have sub {x} (h : x ∈ Expansion.terms p + Expansion.terms q) : x ∈ Expansion.terms T := by
      have m : ((x,false) : Token ℕ) ∈ ends [.hit ⟨N,T⟩,.hit (cross p q)] := by
        rw [b₁]
        simp only [Multiset.mem_add] at h ⊢
        exact .inr (h.imp (Multiset.mem_map_of_mem _) (Multiset.mem_map_of_mem _))
      have m : ((x,true) : Token ℕ) ∈ ends [.hit ⟨N,T⟩,.hit (cross p q)] := pa _ m
      rw [b₁] at m
      simpa using m
    rw [b₁] at nd C
    have nd₂ := (Multiset.nodup_add.mp nd).2.1
    rw [← Multiset.map_add] at nd₂
    have le := Multiset.card_le_card ((Multiset.le_iff_subset (Multiset.Nodup.of_map _ nd₂)).mpr
      fun x h => sub h)
    have hp := Multiset.card_pos.mpr (Expansion.nonempty p)
    have hq := Multiset.card_pos.mpr (Expansion.nonempty q)
    simp only [Multiset.card_add,Multiset.card_map] at C le
    rw [four] at C
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty p)
    exact ⟨c,p,q,rfl,.inl ⟨T,U,by omega,⟨x,hx,sub (Multiset.mem_add.mpr (.inl hx))⟩,.inr rfl⟩⟩

/-- A root with one witness has one component. -/
lemma one_block {Z : Annals goal} {c : Cell ℕ} {p q : Tree ℕ P}
    (v : View Z [w false,w true] [c,.hit (cross p q)]) :
    localJoins Z.C (tensor true) (row Z.h (w true)) = 1 := by
  obtain ⟨_,M,d,e,adj,-,rec⟩ := v
  have hM : M (w true) = some (cross p q) :=
    (List.cons.inj (List.cons.inj d.slots).2).1
  change (blocks Z.C (hit (row Z.h (w true)))).ncard + (0 + 0) = 1
  have tok (u : Token ℕ) (h : u ∈ supp P p ∨ u ∈ supp P q) : Used M u :=
    used_iff.mpr ⟨_,_,hM,by
      rw [cross,toks_and]; exact Multiset.mem_add.mpr h⟩
  have hits (x) : x ∈ hit (row Z.h (w true)) ↔
      (e.symm x).val ∈ supp P p ∨ (e.symm x).val ∈ supp P q := by
    obtain ⟨u,rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    have : (u.val ∈ supp P p ∨ u.val ∈ supp P q) ↔ u.val ∈ Perm.Val.toks (cross p q) := by
      rw [cross,toks_and,Multiset.mem_add]; rfl
    rw [this]
    constructor
    · rintro ⟨s,k⟩
      obtain ⟨g,a,b⟩ := (rec u _ _).mpr k
      rw [Perm.E,hM] at a
      cases a
      exact mem_support.mpr ⟨s,b⟩
    · intro k
      obtain ⟨s,b⟩ := mem_support.mp k
      exact ⟨s,(rec u _ _).mp ⟨_,by rw [Perm.E,hM]; rfl,b⟩⟩
  have link {x y} (hx : (e.symm x).val ∈ supp P p) (hy : (e.symm y).val ∈ supp P q) :
      Z.C.Adj x y := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [e.symm_apply_apply] at hx hy
    exact (adj x y).mp ⟨w true,_,by rw [Perm.E,hM]; rfl,.inl (edges_iff.mpr
      ⟨(supp P p,supp P q),arms_and.mpr (.inl rfl),hx,hy⟩)⟩
  have single (u : Token ℕ) (h) : e.symm (e ⟨u,h⟩) = ⟨u,h⟩ := e.symm_apply_apply _
  obtain ⟨a,ha⟩ := supp_nonempty p
  obtain ⟨b,hb⟩ := supp_nonempty q
  let a' := e ⟨a,tok a (.inl ha)⟩
  let b' := e ⟨b,tok b (.inr hb)⟩
  have ka : (e.symm a').val ∈ supp P p := by rw [single]; exact ha
  have kb : (e.symm b').val ∈ supp P q := by rw [single]; exact hb
  have ma := (hits a').mpr (.inl ka)
  have mb := (hits b').mpr (.inr kb)
  have toA (x) (h : x ∈ hit (row Z.h (w true))) :
      Together Z.C (hit (row Z.h (w true))) x a' := by
    rcases (hits x).mp h with k|k
    · intro S c m
      exact c mb ma (link ka kb).symm (c h mb (link k kb) m)
    · intro S c m
      exact c h ma (link ka k).symm m
  rw [blocks_one ⟨a',ma⟩ fun x hx y hy => (toA x hx).trans (toA y hy).symm]

theorem not_reached : ¬ Reaches [2] [2] (side false).X (side true).X (out false) := by
  rintro ⟨zs,ws,a,b,l,m,r,e,d,p,q,h,k,-,s,v⟩
  obtain rfl := only_root e
  obtain rfl := only_root d
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj p.1.length).symm
  obtain ⟨c₁,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj q.1.length).symm
  have ha : P = a.1 := Option.some.inj (List.cons.inj p.1).1
  obtain ⟨A,U⟩ := a
  cases ha
  obtain ⟨c',p',q',hr,-⟩ := (start_keeps (c:=c) (U:=U) q k).steps s
  obtain rfl : r = [c',.hit (cross p' q')] := hr
  have := one_block v
  rw [show row (out false).h (w true) = row (out false).h (w true) from rfl] at this
  have two := Atomic.Grid.local_count false true
  exact absurd (this.symm.trans two) (by decide)

/-- For two Mix-free proofs of G8a, one of the two G8b classes is not a result of any
sequence of basic reductions, whatever subnets are copied. -/
theorem g8b_not_mckinley : Atomic.StrongAt (side false).X 0 ∧ Atomic.StrongAt (side true).X 0 ∧
    Atomic.StrongAt (out false) 0 ∧
    Compound.Reduce (Compound.ofPorts (frame false)) (side false).X (side true).X (out false) ∧
    ¬ Reaches [2] [2] (side false).X (side true).X (out false) :=
  ⟨Atomic.Grid.free false,Atomic.Grid.free true,(Atomic.Grid.counts false).2.2 0 |>.mpr rfl,
    (Compound.arbitrary_ports (frame false)).mpr (.inl ⟨ok false,iso_refl _⟩),not_reached⟩

end Grid

end PWS.LKStar.McKinley
