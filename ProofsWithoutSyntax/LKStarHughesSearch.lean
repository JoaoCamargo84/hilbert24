import ProofsWithoutSyntax.LKStarHughesMoves

/-!
# All runs by evaluation

`runs` computes the tables at the end of all runs of the cut elimination, with garbage
collection before every step or only at the end. Every result has one of these tables,
and every table belongs to a result. The empty table stands for a run that needs more
steps than allowed.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Linking

variable {F : ℕ → Formula} {K : List ℕ} {T T' R : Tab} {S S' : State} {c n : ℕ} {A B : Formula}
  {Γ Δ Ω : ASeq}

/-! ## One step -/

/-- The pending cuts other than c. -/
def others (c : ℕ) (K : List ℕ) : List ℕ := sift (fun d => cond (Nat.beq d c) false true) K

lemma mem_others {d : ℕ} : d ∈ others c K ↔ d ∈ K ∧ d ≠ c := by
  unfold others
  rw [sift_eq,List.mem_filter,← beq_false]
  cases Nat.beq d c <;> simp

/-- The results of the steps at the cut c with the given formula. -/
def nextAt (K : List ℕ) (T : Tab) (c : ℕ) : Formula → List (List ℕ × Tab)
  | .conj (.lit _ s) _ => [(others c K,literal c s T),(others c K,literal c (!s) T)]
  | .conj (.disj _ _) _ => [(low c :: high c :: others c K,compound c false T)]
  | .conj (.conj _ _) _ => [(low c :: high c :: others c K,compound c true T)]
  | _ => []

/-- The results of all reductions. F gives the formulas at the roots. -/
def next (F : ℕ → Formula) (K : List ℕ) (T : Tab) : List (List ℕ × Tab) :=
  spread K fun c => nextAt K T c (F c)

lemma mem_next {p : List ℕ × Tab} : p ∈ next F K T ↔ ∃ c ∈ K, p ∈ nextAt K T c (F c) := by
  unfold next
  rw [spread_eq,List.mem_flatMap]

/-- At c there is a cut on A, and F also names the cuts that arise from it. -/
def Cuts (F : ℕ → Formula) : Formula → ℕ → Prop
  | .lit x s, c => F c = conj (lit x s) (lit x !s)
  | .conj A B, c =>
    F c = conj (conj A B) (disj A.dual B.dual) ∧ Cuts F A (low c) ∧ Cuts F B (high c)
  | .disj A B, c =>
    F c = conj (disj A B) (conj A.dual B.dual) ∧ Cuts F A (low c) ∧ Cuts F B (high c)

lemma Cuts.form (h : Cuts F A c) : F c = conj A A.dual := by
  cases A with
  | lit => exact h
  | conj => exact h.1
  | disj => exact h.1

/-- The pending cuts and the table of a state. -/
structure On (F : ℕ → Formula) (K : List ℕ) (T : Tab) (S : State) : Prop where
  cuts : ∀ z, z ∈ S.cuts ↔ ∃ c ∈ K, dec c = z
  roots : ∀ c ∈ K, ∃ A, Cuts F A c ∧ S.Γ (dec c) = some (conj A A.dual)
  forms : Forms S.Γ (spell F)
  ok : S.Ok
  table : S.X.Shows T.table

namespace On

lemma none (h : On F [] T S) : S.cuts = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun z m => ?_
  obtain ⟨_,m,_⟩ := (h.cuts z).mp m
  cases m

lemma nil (h : On F K T S) (e : S.cuts = ∅) : K = [] := by
  cases K with
  | nil => rfl
  | cons c K =>
    have := (h.cuts _).mpr ⟨c,List.mem_cons_self ..,rfl⟩
    rw [e] at this
    cases this

lemma others_erase (h : On F K T S) (z : Addr) :
    z ∈ S.cuts.erase (dec c) ↔ ∃ d ∈ others c K, dec d = z := by
  rw [Finset.mem_erase,h.cuts]
  constructor
  · rintro ⟨n,d,m,rfl⟩
    exact ⟨d,mem_others.mpr ⟨m,fun e => n (e ▸ rfl)⟩,rfl⟩
  · rintro ⟨d,m,rfl⟩
    obtain ⟨m,n⟩ := mem_others.mp m
    exact ⟨fun e => n (dec_inj.mp e),d,m,rfl⟩

lemma after_literal (h : On F K T S) (ok : S'.Ok)
    (a : S'.Γ = Function.update S.Γ (dec c) Option.none) (b : S'.cuts = S.cuts.erase (dec c))
    (d : S'.X.Shows T'.table) : On F (others c K) T' S' := by
  refine ⟨fun z => by rw [b]; exact h.others_erase z,fun e m => ?_,fun z C k => ?_,ok,d⟩
  · obtain ⟨m,n⟩ := mem_others.mp m
    rw [a,Function.update_of_ne fun q => n (dec_inj.mp q)]
    exact h.roots e m
  · rw [a] at k
    by_cases e : z = dec c
    · subst e; simp at k
    · rw [Function.update_of_ne e] at k; exact h.forms z C k

lemma after_compound (h : On F K T S) (m : c ∈ K) (p : Cuts F A (low c)) (q : Cuts F B (high c))
    (ok : S'.Ok) (a : S'.Γ = split S.Γ (dec c) (conj A A.dual) (conj B B.dual))
    (b : S'.cuts = insert (0 :: dec c) (insert (1 :: dec c) (S.cuts.erase (dec c))))
    (d : S'.X.Shows T'.table) : On F (low c :: high c :: others c K) T' S' := by
  have fresh := h.ok.fresh ((h.cuts _).mpr ⟨c,m,rfl⟩)
  refine ⟨fun z => ?_,fun e m => ?_,fun z C k => ?_,ok,d⟩
  · rw [b,Finset.mem_insert,Finset.mem_insert,h.others_erase,← dec_low,← dec_high]
    simp only [List.exists_mem_cons_iff,eq_comm]
  · rw [a]
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨A,p,by rw [dec_low]; exact split_low⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨B,q,by rw [dec_high]; exact split_high⟩
    · obtain ⟨m,n⟩ := mem_others.mp m
      obtain ⟨C,r,l⟩ := h.roots e m
      exact ⟨C,r,(split_off (fun q => n (dec_inj.mp q)) (fresh.off (by rw [l]; simp))).trans l⟩
  · rw [a] at k
    by_cases n : z = dec c
    · subst n; simp at k
    by_cases n₀ : z = 0 :: dec c
    · subst n₀
      rw [split_low] at k
      rw [← dec_low,spell_dec,p.form]
      exact (Option.some.inj k).symm
    by_cases n₁ : z = 1 :: dec c
    · subst n₁
      rw [split_high] at k
      rw [← dec_high,spell_dec,q.form]
      exact (Option.some.inj k).symm
    rw [split_off n ⟨n₀,n₁⟩] at k
    exact h.forms z C k

/-- The hub of a state in a run with early collection. -/
lemma hub (h : On F K T S) {Y : Linking S.Γ} (i : S.X.core.Iso Y) :
    On F K (hub F T) ⟨S.Γ,S.cuts,Y⟩ :=
  ⟨h.cuts,h.roots,h.forms,⟨h.ok.cut,h.ok.clear⟩,(shows_hub h.table h.forms).iso i⟩

/-- Every step is computed. -/
theorem step (h : On F K T S) (r : Reduce S S') : ∃ p ∈ next F K T, On F p.1 p.2 S' := by
  obtain ⟨z,m,r⟩ := r
  obtain ⟨c,k,rfl⟩ := (h.cuts z).mp m
  obtain ⟨A,a,e⟩ := h.roots c k
  have ok := (Step.ok (.inl ⟨_,m,r⟩) h.ok).1
  have form := a.form
  cases A with
  | lit x s =>
    obtain ⟨out,cuts,side,d⟩ := r.shows_literal h.table e
    refine ⟨(others c K,literal c (cond side (!s) s) T),mem_next.mpr ⟨c,k,?_⟩,
      h.after_literal ok out cuts
        ((d (select_injective slotList_nodup) (select_all mem_slotList)).like same_literal)⟩
    rw [form]
    cases side
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  | disj A B =>
    obtain ⟨out,cuts,d⟩ := r.shows_or h.table e (select_injective partList_nodup)
      (select_all mem_partList)
    refine ⟨(low c :: high c :: others c K,compound c false T),mem_next.mpr ⟨c,k,?_⟩,
      h.after_compound k a.2.1 a.2.2 ok out cuts (d.like same_compound)⟩
    rw [form]
    exact List.mem_cons_self ..
  | conj A B =>
    obtain ⟨out,cuts,d⟩ := r.shows_and h.table e (select_injective partList_nodup)
      (select_all mem_partList)
    refine ⟨(low c :: high c :: others c K,compound c true T),mem_next.mpr ⟨c,k,?_⟩,
      h.after_compound k a.2.1 a.2.2 ok out cuts (d.like same_compound)⟩
    rw [form]
    exact List.mem_cons_self ..

/-- Every computed step exists. -/
theorem back (h : On F K T S) {p : List ℕ × Tab} (m : p ∈ next F K T) :
    ∃ S', Reduce S S' ∧ On F p.1 p.2 S' := by
  obtain ⟨c,k,m⟩ := mem_next.mp m
  obtain ⟨A,a,e⟩ := h.roots c k
  have k' := (h.cuts _).mpr ⟨c,k,rfl⟩
  rw [a.form] at m
  cases A with
  | lit x s =>
    obtain ⟨side,rfl⟩ : ∃ side, p = (others c K,literal c (cond side (!s) s) T) := by
      rcases List.mem_cons.mp m with m|m
      · exact ⟨false,m⟩
      · exact ⟨true,List.mem_singleton.mp m⟩
    let t : State := ⟨_,S.cuts.erase (dec c),S.X.literal e side⟩
    have r : Reduce S t := ⟨_,k',.literal x s side e rfl rfl (.refl _)⟩
    exact ⟨t,r,h.after_literal (Step.ok (.inl r) h.ok).1 rfl rfl
      ((h.table.literal e side (select_injective slotList_nodup)
        (select_all mem_slotList)).like same_literal)⟩
  | disj A B =>
    obtain rfl := List.mem_singleton.mp m
    let t : State := ⟨_,insert (0 :: dec c) (insert (1 :: dec c) (S.cuts.erase (dec c))),
      S.X.reduceOr (h.ok.fresh k') e⟩
    have r : Reduce S t := ⟨_,k',.orAnd A B (h.ok.fresh k') e rfl rfl (.refl _)⟩
    exact ⟨t,r,h.after_compound k a.2.1 a.2.2 (Step.ok (.inl r) h.ok).1 rfl rfl
      ((h.table.reduceOr (h.ok.fresh k') e (select_injective partList_nodup)
        (select_all mem_partList)).like same_compound)⟩
  | conj A B =>
    obtain rfl := List.mem_singleton.mp m
    let t : State := ⟨_,insert (0 :: dec c) (insert (1 :: dec c) (S.cuts.erase (dec c))),
      S.X.reduceAnd (h.ok.fresh k') e⟩
    have r : Reduce S t := ⟨_,k',.andOr A B (h.ok.fresh k') e rfl rfl (.refl _)⟩
    exact ⟨t,r,h.after_compound k a.2.1 a.2.2 (Step.ok (.inl r) h.ok).1 rfl rfl
      ((h.table.reduceAnd (h.ok.fresh k') e (select_injective partList_nodup)
        (select_all mem_partList)).like same_compound)⟩

end On

/-! ## All runs -/

/-- The hubs at the end of all runs with at most n - 1 steps. Before each step the table is
changed by g. The empty table marks the runs that are longer. -/
def runs (F : ℕ → Formula) (g : Tab → Tab) (n : ℕ) : List ℕ → Tab → List Tab :=
  Nat.rec (fun _ _ => [[]]) (fun _ r K T => List.casesOn K [hub F T] fun _ _ =>
    spread (next F K (g T)) fun p => r p.1 p.2) n

lemma runs_complete {g : Tab → Tab} {Rel : State → State → Prop}
    (step : ∀ {S S' K T}, On F K T S → Rel S S' → ∃ p ∈ next F K (g T), On F p.1 p.2 S')
    {Z : Annals Ω} {t : State} (r : Relation.ReflTransGen Rel S t) (e : t.cuts = ∅)
    (i : t.X.core.Iso (ofAnnals Z)) (h : On F K T S) (n : ℕ) :
    ∃ R ∈ runs F g n K T, R = [] ∨ (ofAnnals Z).Shows R.table := by
  induction r using Relation.ReflTransGen.head_induction_on generalizing K T n with
  | refl =>
    cases n with
    | zero => exact ⟨[],List.mem_singleton_self _,.inl rfl⟩
    | succ n =>
      obtain rfl := h.nil e
      exact ⟨_,List.mem_singleton_self _,.inr ((shows_hub h.table h.forms).iso i)⟩
  | head st _ ih =>
    cases n with
    | zero => exact ⟨[],List.mem_singleton_self _,.inl rfl⟩
    | succ n =>
      obtain ⟨p,m,o⟩ := step h st
      obtain ⟨R,k,q⟩ := ih o n
      refine ⟨R,?_,q⟩
      cases K with
      | nil => cases m
      | cons c K =>
        change R ∈ spread (next F (c :: K) (g T)) fun p => runs F g n p.1 p.2
        rw [spread_eq]
        exact List.mem_flatMap.mpr ⟨p,m,k⟩

lemma runs_sound {g : Tab → Tab} {Rel : State → State → Prop}
    (back : ∀ {S K T p}, On F K T S → p ∈ next F K (g T) →
      ∃ S', Relation.ReflTransGen Rel S S' ∧ On F p.1 p.2 S')
    (h : On F K T S) (m : R ∈ runs F g n K T) : R = [] ∨
      ∃ t T', Relation.ReflTransGen Rel S t ∧ On F [] T' t ∧ R = hub F T' := by
  induction n generalizing K T S with
  | zero => exact .inl (List.mem_singleton.mp m)
  | succ n ih =>
    cases K with
    | nil => exact .inr ⟨S,T,.refl,h,List.mem_singleton.mp m⟩
    | cons c K =>
      change R ∈ spread (next F (c :: K) (g T)) fun p => runs F g n p.1 p.2 at m
      rw [spread_eq] at m
      obtain ⟨p,k,m⟩ := List.mem_flatMap.mp m
      obtain ⟨S',r,o⟩ := back h k
      exact (ih o m).imp_right fun ⟨t,T',q,l⟩ => ⟨t,T',r.trans q,l⟩

/-- With early collection every result has one of the computed tables. -/
theorem early_complete {Z : Annals Ω} (h : On F K T S) (e : Early S Z) (n : ℕ) :
    ∃ R ∈ runs F (hub F) n K T, R = [] ∨ (ofAnnals Z).Shows R.table := by
  obtain ⟨t,r,m,i⟩ := e.rounds
  exact runs_complete (fun h ⟨_,j,r⟩ => (h.hub j).step r) r m i h n

/-- The same for late collection. -/
theorem late_complete {Z : Annals Ω} (h : On F K T S) (e : Late S Z) (n : ℕ) :
    ∃ R ∈ runs F (fun T => T) n K T, R = [] ∨ (ofAnnals Z).Shows R.table := by
  obtain ⟨t,r,m,i⟩ := e
  exact runs_complete (fun h r => h.step r) r m i h n

/-- Every computed table belongs to a result with early collection. -/
theorem early_sound (h : On F K T S) (lax : S.X.Lax) (e : S.rest = Ω)
    (m : R ∈ runs F (hub F) n K T) :
    R = [] ∨ ∃ Z : Annals Ω, Early S Z ∧ (ofAnnals Z).Shows R.table := by
  refine (runs_sound (Rel:=Eager) (fun {S K T p} h m => ?_) h m).imp_right ?_
  · obtain ⟨Y,i,r⟩ := Hub.collects S
    obtain ⟨S',q,o⟩ := (h.hub i).back m
    exact ⟨S',r.tail (.inr ⟨i.lifts.mp S.X.core_lifts,q⟩),o⟩
  · rintro ⟨t,T',r,o,rfl⟩
    have k : Hub (spell F) ∅ (hub F T').table t :=
      ⟨o.none,fun _ m => by simp at m,o.forms,shows_hub o.table o.forms⟩
    exact k.result r h.ok lax e

/-- The same for late collection. -/
theorem late_sound (h : On F K T S) (lax : S.X.Lax) (e : S.rest = Ω)
    (m : R ∈ runs F (fun T => T) n K T) :
    R = [] ∨ ∃ Z : Annals Ω, Late S Z ∧ (ofAnnals Z).Shows R.table := by
  refine (runs_sound (Rel:=Reduce) (fun h m => ?_) h m).imp_right ?_
  · obtain ⟨S',q,o⟩ := h.back m
    exact ⟨S',.single q,o⟩
  · rintro ⟨t,T',r,o,rfl⟩
    obtain ⟨_,rest,l⟩ := Run.sound
      (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r) h.ok lax
    obtain rfl : t.Γ = Ω := (State.rest_empty o.none).symm.trans (rest.trans e)
    have k := (ofAnnals_result t.X l).symm
    exact ⟨t.X.result l,⟨t,r,o.none,k⟩,(shows_hub o.table o.forms).iso k⟩

/-! ## Two proofs with a cut -/

section Cut

variable {P : Annals Γ} {Q : Annals Δ} {i j : ℕ} {U V : Tab}

/-- The computed table of ⟨P ⩓ Q⟩. -/
theorem start_on (f : Compound.Frame Γ Δ Ω (dec i) (dec j) A) (h : Clear Ω (dec c))
    (p : (ofAnnals P).Shows U.table) (q : (ofAnnals Q).Shows V.table) (cuts : Cuts F A c)
    (forms : Forms Ω (spell F)) :
    On F [c] (join c i j U V) (start f h (ofAnnals P) (ofAnnals Q)) := by
  have at_ : cutTarget Ω (dec c) A (dec c) = some (conj A A.dual) := cut_at
  refine ⟨fun z => ?_,fun d m => ?_,fun z B b => ?_,start_ok h,(p.encode q f h).like same_join⟩
  · refine Finset.mem_singleton.trans ?_
    simp [eq_comm]
  · obtain rfl := List.mem_singleton.mp m
    exact ⟨A,cuts,at_⟩
  · by_cases e : z = dec c
    · subst e
      rw [spell_dec,cuts.form]
      exact Option.some.inj (b.symm.trans at_)
    · exact forms z B ((cut_off e).symm.trans b)

/-- All results with early collection. -/
theorem all_early (f : Compound.Frame Γ Δ Ω (dec i) (dec j) A) (h : Clear Ω (dec c))
    (p : (ofAnnals P).Shows U.table) (q : (ofAnnals Q).Shows V.table) (cuts : Cuts F A c)
    (forms : Forms Ω (spell F)) (n : ℕ) :
    (∀ Z, EliminateEarly f P Q Z →
      ∃ R ∈ runs F (hub F) n [c] (join c i j U V), R = [] ∨ (ofAnnals Z).Shows R.table) ∧
    ∀ R ∈ runs F (hub F) n [c] (join c i j U V), R = [] ∨
      ∃ Z, EliminateEarly f P Q Z ∧ (ofAnnals Z).Shows R.table := by
  have o := start_on f h p q cuts forms
  refine ⟨fun Z z => early_complete o ((eliminateEarly_iff h).mp z) n,fun R m => ?_⟩
  exact (early_sound o (start_lax h P Q) (start_rest h) m).imp_right
    fun ⟨Z,z,s⟩ => ⟨Z,(eliminateEarly_iff h).mpr z,s⟩

/-- All results with late collection. -/
theorem all_late (f : Compound.Frame Γ Δ Ω (dec i) (dec j) A) (h : Clear Ω (dec c))
    (p : (ofAnnals P).Shows U.table) (q : (ofAnnals Q).Shows V.table) (cuts : Cuts F A c)
    (forms : Forms Ω (spell F)) (n : ℕ) :
    (∀ Z, EliminateLate f P Q Z →
      ∃ R ∈ runs F (fun T => T) n [c] (join c i j U V), R = [] ∨ (ofAnnals Z).Shows R.table) ∧
    ∀ R ∈ runs F (fun T => T) n [c] (join c i j U V), R = [] ∨
      ∃ Z, EliminateLate f P Q Z ∧ (ofAnnals Z).Shows R.table := by
  have o := start_on f h p q cuts forms
  refine ⟨fun Z z => late_complete o ((eliminateLate_iff h).mp z) n,fun R m => ?_⟩
  exact (late_sound o (start_lax h P Q) (start_rest h) m).imp_right
    fun ⟨Z,z,s⟩ => ⟨Z,(eliminateLate_iff h).mpr z,s⟩

end Cut

end PWS.LKStar.Hughes.Eval
