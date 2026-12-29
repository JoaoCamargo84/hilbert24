import ProofsWithoutSyntax.LKStarAgreementTrace
import ProofsWithoutSyntax.LKStarAgreementCriterion

/-!
# Bridges

Let a and b be ends outside the cut whose links lead to the two halves of a conjunction in the
cut formula. The step at this conjunction puts them into different projections. If a path of
edges and links outside the cut joins them, no later state has a copy of the path. In G8b the
path is kept. So a bridge excludes a common result, if every leaf outside the cut has at most
one end.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Atomic (StrongAt)
open Linking State

variable {S T U : State} {c d : Addr} {s : Bool} {w : Path}

/-- The connective of the formula at the path is a conjunction. -/
def Forks : Formula → Path → Prop
  | conj _ _, [] => True
  | conj A B, b :: w => Forks (cond b B A) w
  | disj A B, b :: w => Forks (cond b B A) w
  | _, _ => False

lemma forks_lit {x : ℕ} {b : Bool} {w : Path} : ¬ Forks (lit x b) w := by
  cases w <;> simp [Forks]

/-- One step of a path outside the cuts of T, along an edge or along a link that lies outside
the cuts of S already. -/
def Hop (S T : State) (g : Token T.X.ι → Token S.X.ι) (u v : Token T.X.ι) : Prop :=
  T.Out u ∧ (T.X.C.Adj u v ∨ v = mate u ∧ S.Out (mate (g u)))

/-- The link of u leads from outside the cuts to the half x of the connective w of the cut c on
the side s. -/
def Leads (S : State) (c : Addr) (s : Bool) (w : Path) (x : Bool) (u : Token S.X.ι) : Prop :=
  ∃ p, S.X.loc (mate u) = (c,s :: (w ++ x :: p))

/-- No path joins copies of ends that lead to the two halves. -/
def Parted (S T : State) (c : Addr) (s : Bool) (w : Path) (g : Token T.X.ι → Token S.X.ι) : Prop :=
  ∀ u v, Relation.EqvGen (Hop S T g) u v → T.Out u → T.Out v → Leads S c s w false (g u) →
    ¬ Leads S c s w true (g v)

/-- The conjunction w of c has not been reached. It lies in the cut d at the path w'. -/
def Waits (S T : State) (c : Addr) (s : Bool) (w : Path) (g : Token T.X.ι → Token S.X.ι) : Prop :=
  ∃ d ∈ T.cuts, ∃ w' A, T.Γ d = some (conj A A.dual) ∧ Forks (conj A A.dual) (s :: w') ∧
    ∀ u x p, T.Out u → S.X.loc (mate (g u)) = (c,s :: (w ++ x :: p)) →
      T.X.loc (mate u) = (d,s :: (w' ++ x :: p))

variable {f : Token T.X.ι → Token S.X.ι} {g : Token U.X.ι → Token T.X.ι}

lemma Parted.step (h : Parted S T c s w f) (t : Trace S T f) (k : Trace T U g) :
    Parted S U c s w (f ∘ g) := by
  intro u v r a b
  refine h (g u) (g v) ?_ (k.out a) (k.out b)
  clear a b
  induction r with
  | rel u v h =>
    obtain ⟨o,h⟩ := h
    refine .rel _ _ ⟨k.out o,h.imp (k.adj o) ?_⟩
    rintro ⟨rfl,m⟩
    exact ⟨(k.mate o (t.mate (k.out o) m).1).2,m⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k

/-- The other end of a link at the waiting cut stays there while another cut is reduced. -/
lemma Waits.stay {S T U : State} {f : Token T.X.ι → Token S.X.ι} {g : Token U.X.ι → Token T.X.ι}
    {e : Addr} (m : e ∈ T.cuts) {w' A} (k : T.Γ e = some (conj A A.dual))
    (a : Forks (conj A A.dual) (s :: w'))
    (l : ∀ u x p, T.Out u → S.X.loc (mate (f u)) = (c,s :: (w ++ x :: p)) →
      T.X.loc (mate u) = (e,s :: (w' ++ x :: p))) (M : Move T U d g) (n : e ≠ d) :
    Waits S U c s w (f ∘ g) := by
  obtain ⟨p,q⟩ := M.cuts n (by rw [k]; simp)
  refine ⟨e,p.mpr m,w',A,q.trans k,a,fun u x r o h => ?_⟩
  have := l (g u) x r (M.out o) h
  exact (M.mate (by rw [this]; exact n)).2.trans this

/-- One step before the conjunction is reached. -/
lemma Waits.step {T U : State} {f : Token T.X.ι → Token S.X.ι} (ok : T.Ok)
    (h : Waits S T c s w f) (r : Step T U) :
    ∃ g, Trace T U g ∧ (Waits S U c s w (f ∘ g) ∨ Parted S U c s w (f ∘ g)) := by
  obtain ⟨e,m,w',A,k,a,l⟩ := h
  rcases r with ⟨d,md,r⟩|r
  swap
  · obtain ⟨g,M,b,x,y⟩ := collect_move (c:=[]) r
    refine ⟨g,⟨M.loc,M.out,M.adj,fun {u} o h => ⟨fun z => h ?_,(b u).1⟩⟩,
      .inl ⟨e,y ▸ m,w',A,(congrFun x _).trans k,a,fun u x p o h => (b u).2.trans (l _ x p (M.out o) h)⟩⟩
    rw [(b u).2,y] at z; exact z
  by_cases lit_ : ∃ x b, T.Γ d = some (conj (lit x b) (lit x (!b)))
  · obtain ⟨x,b,k'⟩ := lit_
    obtain ⟨out,cuts,side,sh⟩ := r.shows_literal T.X.table_shows k'
    obtain ⟨g,M⟩ := literal_move (Subtype.property) out cuts
      (sh (ψ:=(Subtype.val : {q // T.X.table.Slot d (cond side (!b) b) q} → _))
        Subtype.val_injective fun q => ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩)
    refine ⟨g,M.trace md,.inl (Waits.stay m k a l M fun n => ?_)⟩
    subst n
    cases Option.some.inj (k.symm.trans k')
    cases s <;> exact forks_lit a
  -- a compound step
  obtain ⟨B,kd⟩ := ok.cut d md
  have go {A₀ A₁ : Formula} {o : Bool} (out : U.Γ = split T.Γ d (conj A₀ A₀.dual) (conj A₁ A₁.dual))
      (cuts : U.cuts = insert (0 :: d) (insert (1 :: d) (T.cuts.erase d)))
      (sh : U.X.Shows ((T.X.table.compound d).pick
        (Subtype.val : {q // T.X.table.Part d o q} → T.X.ι × Option Bool)))
      (dn : ∀ y v, Forks (conj B B.dual) (s :: y :: v) →
        Forks (conj (cond y A₁ A₀) (cond y A₁ A₀).dual) (s :: v))
      (top : Forks (conj B B.dual) [s] → s = !o) :
      ∃ g, Trace T U g ∧ (Waits S U c s w (f ∘ g) ∨ Parted S U c s w (f ∘ g)) := by
    obtain ⟨i,M,place,same⟩ := compound_move ok md out cuts sh
    refine ⟨_,M.trace md,?_⟩
    by_cases n : e = d
    swap
    · exact .inl (Waits.stay m k a l M n)
    subst n
    cases Option.some.inj (k.symm.trans kd)
    cases w' with
    | cons y v =>
      left
      refine ⟨child e y,by rw [cuts]; cases y <;> simp [child],v,cond y A₁ A₀,?_,dn y v a,
        fun u x p q h => ?_⟩
      · rw [out]; cases y
        · exact split_low
        · exact split_high
      · have := l _ x p (M.out q) h
        rw [place]
        change Hughes.move e (T.X.loc (mate ((i u.1).val.1,u.2))) = _
        rw [this]
        cases y <;> exact move_at ..
    | nil =>
      right
      obtain rfl := top a
      intro u v r p q ⟨x,hu⟩ ⟨y,hv⟩
      have hu := l _ false x (M.out p) hu
      have hv := l _ true y (M.out q) hv
      -- a path stays in one projection
      have go {u v} (r : Relation.EqvGen (Hop S U (f ∘ fun u => ((i u.1).val.1,u.2))) u v) :
          (i u.1).val.2 = (i v.1).val.2 := by
        induction r with
        | rel u v h =>
          obtain ⟨o,h|⟨rfl,_⟩⟩ := h
          · exact same o h
          · rfl
        | refl => rfl
        | symm _ _ _ h => exact h.symm
        | trans _ _ _ _ _ h k => exact h.trans k
      have z := go r
      have pu := (i u.1).property
      have pv := (i v.1).property
      clear go r
      revert z pu pv hu hv
      generalize (i u.1).val = j
      generalize (i v.1).val = j'
      obtain ⟨j,z⟩ := j
      obtain ⟨j',z'⟩ := j'
      rintro hu hv e₀ pu pv
      obtain rfl : z = z' := e₀
      have hu : T.X.table.loc (j,!u.2) = _ := hu
      have hv : T.X.table.loc (j',!v.2) = _ := hv
      have bu : Below e [!o,false] (T.X.table.loc (j,!u.2)) := by rw [hu]; exact ⟨rfl,x,rfl⟩
      have bv : Below e [!o,true] (T.X.table.loc (j',!v.2)) := by rw [hv]; exact ⟨rfl,y,rfl⟩
      rcases z with _|_|_
      · exact pu _ (below_head bu)
      · exact (pv _).2 bv
      · exact (pu _).2 bu
  have all (o : Bool) (q) : T.X.table.Part d o q ↔
      ∃ m : {q // T.X.table.Part d o q}, m.val = q := ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
  cases B with
  | lit x b => exact (lit_ ⟨x,b,kd⟩).elim
  | disj A₀ A₁ =>
    obtain ⟨out,cuts,sh⟩ := r.shows_or T.X.table_shows kd Subtype.val_injective (all false)
    refine go out cuts sh (fun y v h => ?_) fun h => ?_
    · cases s <;> cases y <;> exact h
    · cases s
      · exact h.elim
      · rfl
  | conj A₀ A₁ =>
    obtain ⟨out,cuts,sh⟩ := r.shows_and T.X.table_shows kd Subtype.val_injective (all true)
    refine go out cuts sh (fun y v h => ?_) fun h => ?_
    · cases s <;> cases y <;> exact h
    · cases s
      · rfl
      · exact h.elim

/-- Every step can be traced. -/
lemma Step.trace (ok : S.Ok) (r : Step S T) : ∃ g, Trace S T g := by
  rcases r with ⟨d,md,r⟩|r
  · obtain ⟨B,kd⟩ := ok.cut d md
    have all (o : Bool) (q) : S.X.table.Part d o q ↔
        ∃ m : {q // S.X.table.Part d o q}, m.val = q :=
      ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩
    cases B with
    | lit x b =>
      obtain ⟨out,cuts,side,sh⟩ := r.shows_literal S.X.table_shows kd
      obtain ⟨g,M⟩ := literal_move (Subtype.property) out cuts
        (sh (ψ:=(Subtype.val : {q // S.X.table.Slot d (cond side (!b) b) q} → _))
          Subtype.val_injective fun q => ⟨fun h => ⟨⟨q,h⟩,rfl⟩,fun ⟨m,e⟩ => e ▸ m.property⟩)
      exact ⟨g,M.trace md⟩
    | disj A₀ A₁ =>
      obtain ⟨out,cuts,sh⟩ := r.shows_or S.X.table_shows kd Subtype.val_injective (all false)
      obtain ⟨_,M,_⟩ := compound_move ok md out cuts sh
      exact ⟨_,M.trace md⟩
    | conj A₀ A₁ =>
      obtain ⟨out,cuts,sh⟩ := r.shows_and S.X.table_shows kd Subtype.val_injective (all true)
      obtain ⟨_,M,_⟩ := compound_move ok md out cuts sh
      exact ⟨_,M.trace md⟩
  · obtain ⟨g,M,b,x,y⟩ := collect_move (c:=[]) r
    refine ⟨g,⟨M.loc,M.out,M.adj,fun {u} o h => ⟨fun z => h ?_,(b u).1⟩⟩⟩
    rw [(b u).2,y] at z; exact z

/-- In every cut-free state the two halves are parted. -/
theorem run_parts (ok : S.Ok) (m : c ∈ S.cuts) {A : Formula} (k : S.Γ c = some (conj A A.dual))
    (a : Forks (conj A A.dual) (s :: w)) (r : Run S T) (n : T.cuts = ∅) :
    ∃ g, Trace S T g ∧ Parted S T c s w g := by
  have go : T.Ok ∧ ∃ g, Trace S T g ∧ (Waits S T c s w g ∨ Parted S T c s w g) := by
    clear n
    induction r with
    | refl => exact ⟨ok,id,⟨fun _ => rfl,id,fun _ => id,fun _ h => ⟨h,rfl⟩⟩,
        .inl ⟨c,m,w,A,k,a,fun _ _ _ _ h => h⟩⟩
    | tail _ r ih =>
      obtain ⟨ok,f,t,h|h⟩ := ih
      · obtain ⟨g,t',h⟩ := h.step ok r
        exact ⟨(r.ok ok).1,_,t.trans t',h⟩
      · obtain ⟨g,t'⟩ := r.trace ok
        exact ⟨(r.ok ok).1,_,t.trans t',.inr (h.step t t')⟩
  obtain ⟨_,g,t,⟨d,m,_⟩|h⟩ := go
  · rw [n] at m; cases m
  · exact ⟨g,t,h⟩

/-! ## The condition on the inputs -/

/-- Edges and links outside the cuts join two ends whose links lead to the two halves of a
conjunction in the cut formula. -/
def Bridged (S : State) (c : Addr) : Prop := ∃ s w a b, (∃ F, S.Γ c = some F ∧ Forks F (s :: w)) ∧
  Relation.EqvGen (Hop S S id) a b ∧ S.Out a ∧ S.Out b ∧ Leads S c s w false a ∧ Leads S c s w true b

/-- Every leaf outside the cuts has at most one end. -/
def Sparse (S : State) : Prop := ∀ u v, S.Out u → S.Out v → S.X.loc u = S.X.loc v → u = v

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {P : Annals Γ} {Q : Annals Δ}

/-- A bridge excludes a common result with G8b, whenever garbage is collected. -/
theorem contact_unbridged {f : Compound.Frame Γ Δ Ω i j A} (h : Clear Ω c)
    (o : OnceEach P Q i j A) (sp : Sparse (start f h (ofAnnals P) (ofAnnals Q))) {Z : Annals Ω}
    (e : Eliminate f P Q Z) (r : Compound.Reduce f P Q Z) :
    ¬ Bridged (start f h (ofAnnals P) (ofAnnals Q)) c := by
  rintro ⟨s,w,a,b,⟨F,k,fk⟩,path,oa,ob,la,lb⟩
  let S := start f h (ofAnnals P) (ofAnnals Q)
  have root : S.Γ c = some (conj A A.dual) := cut_at
  cases Option.some.inj (k.symm.trans root)
  have large : Compound.Large Compound.graphs i j P Q Z := by
    cases A with
    | lit x b => cases s <;> exact (forks_lit fk).elim
    | conj | disj => exact r
  obtain ⟨ν,g',J⟩ := large_joined f h (single_of_lone f.first o.1) (single_of_lone f.second o.2) large
  obtain ⟨T,run,⟨stop,_⟩,iso⟩ := (eliminate_iff h).mp e
  obtain ⟨g,t,parted⟩ := run_parts (start_ok h) (Finset.mem_singleton_self c) root fk run stop
  obtain ⟨φ,adj,loc⟩ := iso.symm
  have every (u : Token T.X.ι) : T.Out u := by unfold State.Out; rw [stop]; exact Finset.notMem_empty _
  have out {u : Token S.X.ι} : S.Out u ↔ (S.X.loc u).1 ≠ c := not_congr Finset.mem_singleton
  -- an end of S and its copy in T
  let q (u : Token S.X.ι) : Token T.X.ι := (φ (g' u).1,(g' u).2)
  have back {u} (n : S.Out u) : g (q u) = u := by
    refine sp _ _ (t.out (every _)) n ((t.loc (every _)).trans ?_)
    exact (loc (g' u)).trans (J.loc u (out.mp n))
  refine parted (q a) (q b) ?_ (every _) (every _) (by rw [back oa]; exact la) (by rw [back ob]; exact lb)
  clear la lb oa ob
  induction path with
  | rel u v h =>
    obtain ⟨n,h⟩ := h
    refine .rel _ _ ⟨every _,?_⟩
    rcases h with h|⟨rfl,m⟩
    · have n' : S.Out v := fun x => n ((S.X.hom h).1 ▸ x)
      exact .inl ((adj (g' u) (g' v)).mp ((J.adj u v (out.mp n) (out.mp n')).mpr h))
    · refine .inr ⟨?_,by rw [back n]; exact m⟩
      have x : (g' u).1 = (g' (mate u)).1 := (J.link u _ (out.mp n) (out.mp m)).mpr rfl
      have y : (g' u).2 ≠ (g' (mate u)).2 := fun y => by
        have := congrArg Prod.snd (J.inj u _ (out.mp n) (out.mp m) (Prod.ext x y))
        change u.2 = !u.2 at this
        cases z : u.2 <;> simp [z] at this
      exact Prod.ext (congrArg φ x.symm) (other y).symm
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k

end PWS.LKStar.Hughes
