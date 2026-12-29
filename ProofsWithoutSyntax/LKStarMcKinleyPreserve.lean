import ProofsWithoutSyntax.LKStarMcKinleyTight
import ProofsWithoutSyntax.LKStarHughesEncode
import ProofsWithoutSyntax.LKStarHughesTiming
import ProofsWithoutSyntax.LKStarG6Listed

/-!
# Hughes's cut elimination stays in the image of the sequent calculus

McKinley (2012, §4.3.2) says that Hughes's procedure leaves the
combinatorial proofs that come from sequent proofs. For the calculi with Mix
this is refuted here. Every step keeps the local test, and a coupling that
lifts and passes it satisfies `JoinOK`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals JoinOK Covers)
open Perm (Addr ASeq)

variable {Γ Γ' Δ Ω : ASeq} {A B A₀ A₁ B₀ B₁ : Formula} {i j c : Addr} {x : ℕ} {s b : Bool}
  {l m n : Loc} {a a' a'' : Atom ℕ}

namespace Linking

variable {X : Linking Γ} {Y : Linking Γ'} {S : Set Loc} {φ : Loc → Loc}

theorem Tight.keep (t : X.Tight) (K : Set X.ι) : (X.keep K).Tight :=
  fun _ _ _ a b i r => t a b i r

/-- The map creates no new position inside a connective. -/
def Reflects (Γ : ASeq) (S : Set Loc) (φ : Loc → Loc) : Prop := ∀ ⦃l m n a a' a''⦄, l ∈ S →
  m ∈ S → n ∈ S → Leaf Γ l a → Leaf Γ m a' → Leaf Γ n a'' → (φ l).1 = (φ m).1 →
    (φ l).1 = (φ n).1 → Inside (φ l).2 (φ m).2 (φ n).2 → Inside l.2 m.2 n.2

theorem Tight.carry {K : Set X.ι} {h : Carry Γ Δ S φ} {k : ∀ u, u.1 ∈ K → X.loc u ∈ S}
    (t : X.Tight) (g : Reflects Γ S φ) : (X.carry K h k).Tight := by
  intro x y w c d i r
  have mem (u : Token K) := k (u.1.val,u.2) u.1.property
  have lf (u : Token K) := X.leaf (u.1.val,u.2)
  exact t c d (g (mem x) (mem y) (mem w) (lf x) (lf y) (lf w) r.1
    ((X.carry K h k).hom c).1 i) ((h.adj (mem x) (mem y) (lf x) (lf y)).mp r)

lemma strip_reflects (h : Γ c = some (conj A B)) (b : Bool) :
    Reflects Γ {l | ¬ Under c (!b) l} (strip c) := by
  intro l m n a a' a'' hl hm hn kl km kn e f i
  rcases strip_cases h kl hl with ⟨u,v⟩|⟨p,rfl,v,_⟩ <;>
    rcases strip_cases h km hm with ⟨u',v'⟩|⟨q,rfl,v',_⟩ <;>
    rcases strip_cases h kn hn with ⟨u'',v''⟩|⟨r,rfl,v'',_⟩ <;> rw [v,v',v''] at i <;>
    rw [v,v'] at e <;> rw [v,v''] at f
  · exact i
  · exact (u f).elim
  · exact (u e).elim
  · exact (u e).elim
  · exact (u' e.symm).elim
  · exact (u' e.symm).elim
  · exact (u'' f.symm).elim
  · exact inside_same.mpr ⟨rfl,i⟩

theorem Tight.project (t : X.Tight) (h : Γ c = some (conj A B)) (b : Bool) :
    (X.project h b).Tight := Tight.carry t (strip_reflects h b)

lemma unpar_reflects (f : Fresh Γ c) (F : Formula) (e : F = disj A B) :
    Reflects (Function.update Γ c (some F)) Set.univ (unpar c) := by
  subst e
  have root : Function.update Γ c (some (disj A B)) c = some (disj A B) := by simp
  have cases {l a} (k : Leaf (Function.update Γ c (some (disj A B))) l a) :
      (l.1 ≠ c ∧ unpar c l = l ∧ l.1 ≠ 0 :: c ∧ l.1 ≠ 1 :: c) ∨
        ∃ b p, l = (c,b :: p) ∧ unpar c l = ((if b then 1 else 0) :: c,p) := by
    by_cases e : l.1 = c
    · obtain ⟨b,p,rfl,_⟩ := k.at_disj root e
      exact .inr ⟨b,p,rfl,unpar_at c b p⟩
    · have := k.live
      rw [Function.update_of_ne e] at this
      exact .inl ⟨e,unpar_off e,f.off this⟩
  have child (b : Bool) (z : Addr) (h : z ≠ 0 :: c ∧ z ≠ 1 :: c) :
      z ≠ (if b then 1 else 0) :: c := by
    cases b
    · exact h.1
    · exact h.2
  have bit {b b' : Bool} (h : (if b then 1 else 0) :: c = (if b' then 1 else 0) :: c) :
      b = b' := by cases b <;> cases b' <;> simp_all
  intro l m n a a' a'' _ _ _ kl km kn e f i
  rcases cases kl with ⟨_,v,u⟩|⟨b,p,rfl,v⟩ <;> rcases cases km with ⟨_,v',u'⟩|⟨b',q,rfl,v'⟩ <;>
    rcases cases kn with ⟨_,v'',u''⟩|⟨b'',r,rfl,v''⟩ <;> rw [v,v',v''] at i <;>
    rw [v,v'] at e <;> rw [v,v''] at f
  · exact i
  · exact (child _ _ u f).elim
  · exact (child _ _ u e).elim
  · exact (child _ _ u e).elim
  · exact (child _ _ u' e.symm).elim
  · exact (child _ _ u' e.symm).elim
  · exact (child _ _ u'' f.symm).elim
  · obtain rfl := bit e
    obtain rfl := bit f
    exact inside_same.mpr ⟨rfl,i⟩

theorem Tight.opened (t : X.Tight) (f : Fresh Γ c) (h : Γ c = some (conj A B)) (b : Bool)
    (e : cond b B A = disj A₀ A₁) : (X.opened f h b e).Tight :=
  Tight.carry (Tight.project t h b) (unpar_reflects f _ e)

lemma plant_cases {b : Bool} (h : Plant Γ Δ i c b A B) (k : Leaf Γ l a) :
    (l.1 ≠ i ∧ plant i c b l = l ∧ l.1 ≠ c) ∨
      ∃ p, l = (i,p) ∧ plant i c b l = (c,b :: p) := by
  by_cases e : l.1 = i
  · obtain ⟨p,rfl,_⟩ := k.at_root h.root e
    exact .inr ⟨p,rfl,plant_at _ _ _ _⟩
  · exact .inl ⟨e,plant_off e,h.off e k.live⟩

lemma plant_reflects {b : Bool} (h : Plant Γ Δ i c b A B) :
    Reflects Γ Set.univ (plant i c b) := by
  intro l m n a a' a'' _ _ _ kl km kn e f i
  rcases plant_cases h kl with ⟨_,v,u⟩|⟨p,rfl,v⟩ <;>
    rcases plant_cases h km with ⟨_,v',u'⟩|⟨q,rfl,v'⟩ <;>
    rcases plant_cases h kn with ⟨_,v'',u''⟩|⟨r,rfl,v''⟩ <;> rw [v,v',v''] at i <;>
    rw [v,v'] at e <;> rw [v,v''] at f
  · exact i
  · exact (u f).elim
  · exact (u e).elim
  · exact (u e).elim
  · exact (u' e.symm).elim
  · exact (u' e.symm).elim
  · exact (u'' f.symm).elim
  · exact (inside_same.mp i).2

lemma planted {b : Bool} (h : Plant Γ Δ i c b A B) {u : Token X.ι} (m : u ∈ X.port i) :
    ∃ p, plant i c b (X.loc u) = (c,b :: p) := by
  rcases plant_cases h (X.leaf u) with ⟨e,_⟩|⟨p,_,v⟩
  · exact (e m).elim
  · exact ⟨p,v⟩

/-- A conjunction over a shared context joins two ports and nothing else. -/
theorem Tight.conjoin (t : X.Tight) (t' : Y.Tight) (f : Plant Γ Δ i c false A B)
    (g : Plant Γ' Δ j c true A B) : (X.conjoin Y f g).Tight := by
  have shut {b : Bool} {p q r : Path} : ¬ Inside (b :: p) (b :: q) ((!b) :: r) := fun h => by
    have := (inside_same.mp h).1
    cases b <;> cases this
  rintro ⟨x|x,s⟩ ⟨y|y,s'⟩ ⟨w|w,s''⟩ d e k r
  · exact t d e (plant_reflects f trivial trivial trivial (X.leaf _) (X.leaf _) (X.leaf _)
      r.1 ((X.conjoin Y f g).hom d).1 k) ((f.adj (X.leaf _) (X.leaf _)).mp r)
  · obtain ⟨p,u⟩ := planted f (show ((x,s) : Token X.ι) ∈ X.port i from d.1)
    obtain ⟨q,v⟩ := planted f (show ((y,s') : Token X.ι) ∈ X.port i from e.1)
    obtain ⟨o,z⟩ := planted g (show ((w,s'') : Token Y.ι) ∈ Y.port j from d.2)
    change Inside (plant i c false (X.loc (x,s))).2 (plant i c false (X.loc (y,s'))).2
      (plant j c true (Y.loc (w,s''))).2 at k
    rw [u,v,z] at k
    exact (shut (b:=false) k).elim
  · exact ⟨X.port_portion i e.1 (show X.C.Adj (x,s) (w,s'') from d).symm,e.2⟩
  · exact ⟨d.1,Y.port_portion j d.2 e⟩
  · exact ⟨X.port_portion i d.1 e,d.2⟩
  · exact ⟨e.1,Y.port_portion j e.2 (show Y.C.Adj (x,s) (w,s'') from d).symm⟩
  · obtain ⟨p,u⟩ := planted g (show ((x,s) : Token Y.ι) ∈ Y.port j from d.2)
    obtain ⟨q,v⟩ := planted g (show ((y,s') : Token Y.ι) ∈ Y.port j from e.2)
    obtain ⟨o,z⟩ := planted f (show ((w,s'') : Token X.ι) ∈ X.port i from d.1)
    change Inside (plant j c true (Y.loc (x,s))).2 (plant j c true (Y.loc (y,s'))).2
      (plant i c false (X.loc (w,s''))).2 at k
    rw [u,v,z] at k
    exact (shut (b:=true) k).elim
  · exact t' d e (plant_reflects g trivial trivial trivial (Y.leaf _) (Y.leaf _) (Y.leaf _)
      r.1 ((X.conjoin Y f g).hom d).1 k) ((g.adj (Y.leaf _) (Y.leaf _)).mp r)

/-- Inserted tokens are twins of one token, or lie in a copy of the other coupling. -/
theorem Tight.graft {Y : Linking Δ} {K : Set X.ι} (t : X.Tight) (t' : Y.Tight)
    (h : Graft X Δ Ω K i j x s) : (X.graft Y h).Tight := by
  intro u v w d e k r
  cases hw : origin Y K j w with
  | inl w' =>
    cases hu : origin Y K j u with
    | inr u' => exact (graft_adj_cross hw hu d.symm).elim
    | inl u' =>
    cases hv : origin Y K j v with
    | inr v' => exact (graft_adj_cross hw hv e).elim
    | inl v' =>
    rw [graft_loc_left hu,graft_loc_left hv] at r
    rw [graft_loc_left hu,graft_loc_left hv,graft_loc_left hw] at k
    exact (graft_adj_left hu hv).mpr (t ((graft_adj_left hu hw).mp d)
      ((graft_adj_left hw hv).mp e) k ((raw_congr (h.left u' (h.origin_left hu))).mp r))
  | inr w' =>
    obtain ⟨q,w'⟩ := w'
    cases hu : origin Y K j u with
    | inl u' => exact (graft_adj_cross hu hw d).elim
    | inr u' =>
    cases hv : origin Y K j v with
    | inl v' => exact (graft_adj_cross hv hw e.symm).elim
    | inr v' =>
    obtain ⟨q',u'⟩ := u'
    obtain ⟨q'',v'⟩ := v'
    rw [graft_loc_right hu,graft_loc_right hv] at r
    rw [graft_loc_right hu,graft_loc_right hv,graft_loc_right hw] at k
    obtain ⟨rfl,d⟩ := (graft_adj_right hu hw).mp d
    obtain ⟨rfl,e⟩ := (graft_adj_right hw hv).mp e
    exact (graft_adj_right hu hv).mpr ⟨rfl,t' d e k
      ((raw_congr (h.right (origin_right hu).1 (Y.leaf u').live)).mp r)⟩

theorem Tight.literal (t : X.Tight) (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (side : Bool) : (X.literal h side).Tight := by
  cases side
  · exact Tight.graft (Tight.project t h false) (Tight.project t h true) (facing_first.graft _)
  · exact Tight.graft (Tight.project t h true) (Tight.project t h false) (facing_second.graft _)

theorem Tight.reduceOr (t : X.Tight) (f : Fresh Γ c)
    (h : Γ c = some (conj (disj A₀ A₁) (conj B₀ B₁))) : (X.reduceOr f h).Tight :=
  Tight.conjoin (Tight.conjoin (Tight.opened t f h _ _)
    (Tight.project (Tight.project t h _) _ _) _ _)
    (Tight.project (Tight.project t h _) _ _) _ _

theorem Tight.reduceAnd (t : X.Tight) (f : Fresh Γ c)
    (h : Γ c = some (conj (conj A₀ A₁) (disj B₀ B₁))) : (X.reduceAnd f h).Tight :=
  Tight.conjoin (Tight.project (Tight.project t h _) _ _)
    (Tight.conjoin (Tight.project (Tight.project t h _) _ _) (Tight.opened t f h _ _) _ _) _ _

end Linking

open Linking

/-! ## Steps and results -/

theorem Cut.tight {s t : State} (h : Cut s c t) (l : s.X.Tight) : t.X.Tight := by
  obtain ⟨Θ,K,Y⟩ := t
  cases h with
  | orAnd A B f h out _ iso => cases out; exact iso.tight rfl (l.reduceOr f h)
  | andOr A B f h out _ iso => cases out; exact iso.tight rfl (l.reduceAnd f h)
  | literal x b side h out _ iso => cases out; exact iso.tight rfl (l.literal h side)

/-- Reductions and garbage collection keep the local test. -/
theorem Step.tight {s t : State} (h : Step s t) (l : s.X.Tight) : t.X.Tight := by
  rcases h with ⟨_,_,h⟩|⟨out,_,i,_,iso⟩
  · exact h.tight l
  · obtain ⟨Θ,K,Y⟩ := t
    cases out
    exact iso.tight rfl (l.keep _)

theorem Run.tight {s t : State} (r : Run s t) (l : s.X.Tight) : t.X.Tight := by
  induction r with
  | refl => exact l
  | tail _ h ih => exact h.tight ih

theorem Outcome.joinOK {s : State} {Z : Annals Ω} (h : Outcome s Z) (e : s.rest = Ω) (o : s.Ok)
    (x : s.X.Lax) (l : s.X.Tight) : JoinOK Z := by
  obtain ⟨t,r,f,i⟩ := h
  obtain ⟨_,b,_⟩ := r.sound o x
  have w : t.Γ = Ω := (State.rest_empty f.1).symm.trans (b.trans e)
  exact (joinOK_iff_tight Z).mpr (i.tight w.symm (r.tight l))

variable {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω} {f : Compound.Frame Γ Δ Ω i j A}

/-- Hughes's cut elimination preserves the image of the sequent calculus, for
every order of the steps, both insertions and garbage collection at any time. -/
theorem eliminate_joinOK (h : Eliminate f P Q Z) (p : JoinOK P) (q : JoinOK Q) : JoinOK Z := by
  obtain ⟨c,k,o⟩ := h
  exact o.joinOK (start_rest k) (start_ok k) (start_lax k P Q)
    (((joinOK_iff_tight P).mp p).conjoin ((joinOK_iff_tight Q).mp q) (plant_first f k) (plant_second f k))

end PWS.LKStar.Hughes
