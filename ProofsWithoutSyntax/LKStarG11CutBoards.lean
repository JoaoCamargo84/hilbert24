import ProofsWithoutSyntax.LKStarG11CutSketch
import ProofsWithoutSyntax.LKStarCompoundLinked

/-!
# Hughes's procedure on the examples of G8b

The inputs of `coverage_example`, `mixfree_obstruction` and `linked_example` are evaluated.
-/

noncomputable section

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Compound Compound.Examples
open Image (Annals)
open Perm (Addr ASeq)
open Compound.Cell
open Eval Linking

lemma board_seq (zs : List Addr) (l : Seq) : board zs l = seqOf ((zs.map Eval.code).zip l) := by
  induction zs generalizing l with
  | nil => rfl
  | cons z zs ih =>
    cases l with
    | nil => rfl
    | cons A l =>
      funext w
      change (if w = z then some A else board zs l w) = find (Eval.code w) ((Eval.code z,A) :: _)
      rw [find_cons,ih]
      by_cases e : w = z
      · rw [ite_eq_left e,ite_eq_left (e ▸ rfl)]
      · rw [ite_eq_right e,ite_eq_right fun k => e (code_iff.mp k).symm]; rfl

/-- What has to be computed about the cut formula and the target. -/
def suited (A : Formula) (K : Ctx) : Bool :=
  cond (cond (flat K) (find 128 K).isNone false)
    (cond (cuts (scheme A K) A 128) (forms (scheme A K) K) false) false

section

variable {Γ Δ Ω : ASeq} {A : Formula} {K : Ctx} {i j : Addr} {c d : ℕ} {X : Annals Γ}
  {Y : Annals Δ} {T U : Tab} {l : List (ℕ × ℕ)}

/-- The tables of all results. If g is the hub, garbage is collected before every step, and if
g does nothing, it is collected at the end. -/
def outcomes (g : (ℕ → Formula) → Tab → Tab) (A : Formula) (K : Ctx) (c d : ℕ) (T U : Tab) :
    List Tab := runs (scheme A K) (g (scheme A K)) 8 [128] (join 128 c d T U)

/-- Rel has exactly the tables of L, where [] stands for a run that is too long. -/
def Tables (Rel : Annals Ω → Prop) (L : List Tab) : Prop :=
  (∀ Z, Rel Z → ∃ R ∈ L, R = [] ∨ (ofAnnals Z).Shows R.table) ∧
    ∀ R ∈ L, R = [] ∨ ∃ Z, Rel Z ∧ (ofAnnals Z).Shows R.table

theorem early_board (f : Compound.Frame Γ Δ Ω i j A) (o : Ω = seqOf K) (hi : i = dec c)
    (hj : j = dec d) (s : suited A K = true) (x : (ofAnnals X).Shows T.table)
    (y : (ofAnnals Y).Shows U.table) :
    Tables (EliminateEarly f X Y) (outcomes hub A K c d T U) := by
  subst o hi hj
  obtain ⟨a,b⟩ := both_of s
  obtain ⟨a,a'⟩ := both_of a
  obtain ⟨b,b'⟩ := both_of b
  exact all_early f (flat_clear (n:=7) a (Option.isNone_iff_eq_none.mp a')) x y
    (cuts_spec b) (forms_spec b') 8

theorem late_board (f : Compound.Frame Γ Δ Ω i j A) (o : Ω = seqOf K) (hi : i = dec c)
    (hj : j = dec d) (s : suited A K = true) (x : (ofAnnals X).Shows T.table)
    (y : (ofAnnals Y).Shows U.table) :
    Tables (EliminateLate f X Y) (outcomes (fun _ T => T) A K c d T U) := by
  subst o hi hj
  obtain ⟨a,b⟩ := both_of s
  obtain ⟨a,a'⟩ := both_of a
  obtain ⟨b,b'⟩ := both_of b
  exact all_late f (flat_clear (n:=7) a (Option.isNone_iff_eq_none.mp a')) x y
    (cuts_spec b) (forms_spec b') 8

/-- A property of every table of L, if no run was too long. -/
lemma Tables.all {Rel : Annals Ω → Prop} {L : List Tab} (h : Tables Rel L) {p : Tab → Bool}
    (e : every (fun R : Tab => cond (Nat.beq (Eval.size R) 0) false (p R)) L = true) {Z : Annals Ω}
    (z : Rel Z) : ∃ R ∈ L, p R = true ∧ (ofAnnals Z).Shows R.table := by
  obtain ⟨R,m,s⟩ := h.1 Z z
  have e := (every_eq _ _).mp e R m
  cases b : Nat.beq (Eval.size R) 0 <;> rw [b] at e
  · exact ⟨R,m,e,s.resolve_left (by rintro rfl; cases b)⟩
  · cases e

/-- A proof with one of the tables is a result. -/
lemma Tables.mem {Rel : Annals Ω → Prop} {L : List Tab} (h : Tables Rel L)
    (congr : ∀ {Y Z : Annals Ω}, Y.toData.Iso Z.toData → Rel Y → Rel Z) {Z : Annals Ω} {C : Tab}
    (z : (ofAnnals Z).Shows C.table)
    (e : someOf (fun R : Tab => cond (Nat.beq (Eval.size R) 0) false (twin R C)) L = true) :
    Rel Z := by
  obtain ⟨R,m,e⟩ := (someOf_eq _ _).mp e
  obtain ⟨W,w,k⟩ := (h.2 R m).resolve_left (by rintro rfl; cases e)
  have t : twin R C = true := by
    cases b : Nat.beq (Eval.size R) 0 <;> rw [b] at e
    · exact e
    · cases e
  exact congr (ofAnnals_iso.mp (shows_iso (k.like (twin_iff.mp t)) z)) w

/-- The list of all results with their links and Mix rules. -/
lemma Tables.lists {Rel : Annals Ω → Prop} {L : List Tab} (h : Tables Rel L) (o : Ω = seqOf K)
    (inc : Perm.Incomp (seqOf K))
    (congr : ∀ {Y Z : Annals Ω}, Y.toData.Iso Z.toData → Rel Y → Rel Z)
    (e : survey K L = some l) : Lists Rel l := by
  subst o
  exact survey_spec inc e congr h.1 h.2

end

/-! ## Counting links -/

/-- The number of links from the leaf a to the leaf b. -/
def between (a b : ℕ × Path) (T : Tab) : ℕ :=
  T.countP fun r => cond (cond (Nat.beq r.1.root a.1) (Nat.beq r.2.root b.1) false)
    (decide (r.1.path = a.2) && decide (r.2.path = b.2)) false

lemma same_countP {R C : Tab} (h : Same R.table C.table) (p : Loc × Loc → Bool) :
    R.countP (fun r => p (r.1.loc,r.2.loc)) = C.countP (fun r => p (r.1.loc,r.2.loc)) := by
  obtain ⟨e,_,l⟩ := h
  have multi (T : Tab) : ((T.map fun r => (r.1.loc,r.2.loc) : List (Loc × Loc)) : Multiset (Loc × Loc)) =
      Finset.univ.val.map fun k : Fin T.length => (T.table.loc (k,false),T.table.loc (k,true)) := by
    rw [Fin.univ_val_map]
    refine congrArg _ (List.ext_getElem (by simp) fun n a b => ?_)
    simp [Tab.table,pick]
  have eq : ((R.map fun r => (r.1.loc,r.2.loc) : List (Loc × Loc)) : Multiset (Loc × Loc)) =
      ((C.map fun r => (r.1.loc,r.2.loc) : List (Loc × Loc)) : Multiset (Loc × Loc)) := by
    rw [multi,multi,← Multiset.map_univ_val_equiv e,Multiset.map_map]
    refine Multiset.map_congr rfl fun k _ => ?_
    exact Prod.ext (l (k,false)) (l (k,true))
  have := (Multiset.coe_eq_coe.mp eq).countP_eq p
  rw [List.countP_map,List.countP_map] at this
  exact this

lemma same_between {R C : Tab} (h : Same R.table C.table) (a b : ℕ × Path) :
    between a b R = between a b C := by
  have at_ (T : Tab) : between a b T = T.countP (fun r => (fun q : Loc × Loc =>
      decide (q.1 = (dec a.1,a.2) ∧ q.2 = (dec b.1,b.2))) (r.1.loc,r.2.loc)) := by
    refine List.countP_congr fun r _ => ?_
    have root (m n : ℕ) : dec m = dec n ↔ m = n := dec_inj
    simp only [End.loc,Prod.mk.injEq,decide_eq_true_iff,root]
    cases x : Nat.beq r.1.root a.1 <;> cases y : Nat.beq r.2.root b.1
    all_goals
      first | rw [beq_iff] at x | rw [Eval.beq_false] at x
      first | rw [beq_iff] at y | rw [Eval.beq_false] at y
      simp [x,y]
  rw [at_,at_]
  exact same_countP h fun q => decide (q.1 = (dec a.1,a.2) ∧ q.2 = (dec b.1,b.2))

/-- Rel has exactly n proofs up to isomorphism. -/
def Exactly {Ω : ASeq} (Rel : Annals Ω → Prop) (n : ℕ) : Prop :=
  ∃ Zs : List (Annals Ω), Zs.length = n ∧ Zs.Pairwise (fun X Y => ¬ X.toData.Iso Y.toData) ∧
    ∀ Z, Rel Z ↔ ∃ W ∈ Zs, Z.toData.Iso W.toData

/-- Tables that are told apart by counts. -/
theorem Tables.exactly {Ω : ASeq} {Rel : Annals Ω → Prop} {L : List Tab} (h : Tables Rel L)
    (congr : ∀ {Y Z : Annals Ω}, Y.toData.Iso Z.toData → Rel Y → Rel Z)
    {ps : List ((ℕ × Path) × ℕ × Path)} {m : List (List ℕ)}
    (e : L.map (fun R : Tab => (Nat.beq (Eval.size R) 0,ps.map fun p => between p.1 p.2 R)) =
      m.map fun k => (false,k)) (nd : m.Nodup) : Exactly Rel m.length := by
  obtain ⟨all,back⟩ := h
  have full : ∀ R ∈ L, R ≠ [] := by
    rintro R r rfl
    have := e ▸ List.mem_map_of_mem r
    obtain ⟨k,_,k'⟩ := List.mem_map.mp this
    cases congrArg Prod.fst k'
  have back (R) (r : R ∈ L) : ∃ Z, Rel Z ∧ (ofAnnals Z).Shows R.table :=
    (back R r).resolve_left (full R r)
  have p : L.Pairwise fun R C => ¬ Same R.table C.table := by
    have a : (L.map fun R : Tab => (Nat.beq (Eval.size R) 0,ps.map fun p => between p.1 p.2 R)).Nodup := by
      rw [e]; exact nd.map fun _ _ h => congrArg Prod.snd h
    refine (List.pairwise_map.mp a).imp_of_mem fun {R C} r c n s => n ?_
    have z (T : Tab) (t : T ∈ L) : Nat.beq (Eval.size T) 0 = false := by
      cases b : Nat.beq (Eval.size T) 0
      · rfl
      · exact (full T t (List.length_eq_zero_iff.mp ((Eval.size_eq T).symm.trans (beq_iff.mp b)))).elim
    rw [z R r,z C c]
    exact congrArg _ (List.map_congr_left fun p _ => same_between s _ _)
  have len : L.length = m.length := by simpa using congrArg List.length e
  clear e nd
  let Z (R : {R // R ∈ L}) := (back R.1 R.2).choose
  have hZ (R : {R // R ∈ L}) := (back R.1 R.2).choose_spec
  refine ⟨L.attach.map Z,by simp [len],?_,fun W => ⟨fun w => ?_,?_⟩⟩
  · refine List.pairwise_map.mpr ?_
    have q : L.attach.Pairwise fun R C => ¬ Same R.1.table C.1.table := by
      have : (L.attach.map Subtype.val).Pairwise fun R C => ¬ Same R.table C.table := by
        rwa [List.attach_map_subtype_val]
      exact List.pairwise_map.mp this
    exact q.imp fun {R C} n i => n
      (shows_same (hZ R).2 ((hZ C).2.iso (ofAnnals_iso.mpr i).symm))
  · obtain ⟨R,r,s⟩ := all W w
    refine ⟨_,List.mem_map_of_mem (List.mem_attach L ⟨R,r⟩),?_⟩
    exact ofAnnals_iso.mp (shows_iso (s.resolve_left (full R r)) (hZ ⟨R,r⟩).2)
  · rintro ⟨_,v,i⟩
    obtain ⟨R,_,rfl⟩ := List.mem_map.mp v
    exact congr (Image.iso_symm i) (hZ R).1

end PWS.LKStar.Hughes
