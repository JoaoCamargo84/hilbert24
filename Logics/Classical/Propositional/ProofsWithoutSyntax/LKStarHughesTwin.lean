import ProofsWithoutSyntax.LKStarHughesRigid

/-!
# Equal tables

The kernel decides whether two tables are the same up to the order of the links, and
picks one table from every class.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open Perm (ASeq)

variable {α β : Type} {R C : Tab}

/-! ## Permutations -/

def inserts (a : α) (l : List α) : List (List α) :=
  List.rec [[a]] (fun b l r => (a :: b :: l) :: each (b :: ·) r) l

def perms (l : List α) : List (List α) := List.rec [[]] (fun a _ r => spread r (inserts a)) l

lemma inserts_perm {a : α} {l m : List α} (h : m ∈ inserts a l) : m.Perm (a :: l) := by
  induction l generalizing m with
  | nil => rw [List.mem_singleton.mp h]
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .refl _
    · rw [each_eq] at h
      obtain ⟨n,k,rfl⟩ := List.mem_map.mp h
      exact ((ih k).cons b).trans (.swap ..)

lemma perms_perm {l m : List α} (h : m ∈ perms l) : m.Perm l := by
  induction l generalizing m with
  | nil => rw [List.mem_singleton.mp h]
  | cons a l ih =>
    change m ∈ spread (perms l) (inserts a) at h
    rw [spread_eq] at h
    obtain ⟨n,k,h⟩ := List.mem_flatMap.mp h
    exact (inserts_perm h).trans ((ih k).cons a)

lemma inserts_map (f : α → β) (a : α) (l : List α) :
    inserts (f a) (l.map f) = (inserts a l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change (f a :: f b :: l.map f) :: each (f b :: ·) (inserts (f a) (l.map f)) =
      (f a :: f b :: l.map f) :: (each (b :: ·) (inserts a l)).map (List.map f)
    rw [ih,each_eq,each_eq,List.map_map,List.map_map]; rfl

lemma perms_map (f : α → β) (l : List α) : perms (l.map f) = (perms l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change spread (perms (l.map f)) (inserts (f a)) = (spread (perms l) (inserts a)).map _
    rw [ih,spread_eq,spread_eq,List.flatMap_map,List.map_flatMap]
    exact congrArg (fun g => List.flatMap g (perms l)) (funext fun m => inserts_map f a m)

lemma inserts_mem (a : α) (l m : List α) : l ++ a :: m ∈ inserts a (l ++ m) := by
  induction l with
  | nil => cases m <;> exact List.mem_cons_self ..
  | cons b l ih =>
    change b :: (l ++ a :: m) ∈ (a :: b :: (l ++ m)) :: each (b :: ·) (inserts a (l ++ m))
    rw [each_eq]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)

lemma perms_mem {l m : List α} (h : l.Perm m) : l ∈ perms m := by
  induction m generalizing l with
  | nil => rw [h.eq_nil]; exact List.mem_singleton_self _
  | cons a m ih =>
    obtain ⟨s,t,rfl⟩ := List.append_of_mem (h.symm.subset (List.mem_cons_self ..))
    have k : (s ++ t).Perm m := (List.perm_middle.symm.trans h).cons_inv
    change s ++ a :: t ∈ spread (perms m) (inserts a)
    rw [spread_eq]
    exact List.mem_flatMap.mpr ⟨_,ih k,inserts_mem a s t⟩

/-! ## The test -/

/-- Two lists of the same length, side by side. -/
def beside : List α → List β → Option (List (α × β)) :=
  List.rec (fun m => List.casesOn m (some []) fun _ _ => none) fun a _ k m =>
    List.casesOn m none fun b m =>
      Option.rec (motive:=fun _ => Option (List (α × β))) none (fun r => some ((a,b) :: r)) (k m)

lemma beside_eq (l : List α) (m : List β) :
    beside l m = if l.length = m.length then some (l.zip m) else none := by
  induction l generalizing m with
  | nil => cases m <;> simp [beside]
  | cons a l ih =>
    cases m with
    | nil => simp [beside]
    | cons b m =>
      change Option.rec (motive:=fun _ => Option (List (α × β))) none
        (fun r => some ((a,b) :: r)) (beside l m) = _
      rw [ih]
      by_cases e : l.length = m.length <;> simp [e]

/-- The two rows have the same places. -/
def level (q : Row × Row) : Bool :=
  cond (equal q.1.2.1.place q.2.2.1.place) (equal q.1.2.2.place q.2.2.2.place) false

def tie (q r : Row × Row) (s t : Bool) : Bool :=
  alike (bit (pick q.1.2 s).near (pos r.1.1 t)) (bit (pick q.2.2 s).near (pos r.2.1 t))

/-- The same ends of q and r are adjacent on both sides. -/
def tied (q r : Row × Row) : Bool :=
  cond (cond (tie q r false false) (tie q r false true) false)
    (cond (tie q r true false) (tie q r true true) false) false

def agree (l : List Row) (C : Tab) : Bool :=
  Option.rec false (fun z => cond (every level z) (every (fun q => every (tied q) z) z) false)
    (beside l (rows C 0))

/-- R and C are the same table up to the order of the links. -/
def twin (R C : Tab) : Bool :=
  cond (Nat.beq (size R) (size C)) (someOf (fun l => agree l C) (perms (rows R 0))) false

lemma cond_true_iff {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by
  cases a <;> simp

lemma level_iff {k : Fin R.length} {l : Fin C.length} : level (row R k,row C l) = true ↔
    ∀ s, R.table.loc (k,s) = C.table.loc (l,s) := by
  unfold level
  rw [cond_true_iff,equal_iff,equal_iff]
  exact ⟨fun h s => by cases s; exacts [h.1,h.2],fun h => ⟨h false,h true⟩⟩

lemma tied_iff {k k' : Fin R.length} {l l' : Fin C.length} :
    tied (row R k,row C l) (row R k',row C l') = true ↔
      ∀ s t, R.table.adj (k,s) (k',t) = C.table.adj (l,s) (l',t) := by
  unfold tied tie
  rw [cond_true_iff,cond_true_iff,cond_true_iff,alike_iff,alike_iff,alike_iff,alike_iff]
  exact ⟨fun h s t => by cases s <;> cases t; exacts [h.1.1,h.1.2,h.2.1,h.2.2],
    fun h => ⟨⟨h false false,h false true⟩,h true false,h true true⟩⟩

lemma agree_iff {n : List (Fin R.length)} : agree (n.map (row R)) C = true ↔
    ∃ e : n.length = C.length, (∀ (k : Fin n.length) s,
      R.table.loc (n[k],s) = C.table.loc (k.cast e,s)) ∧ ∀ (k l : Fin n.length) s t,
        R.table.adj (n[k],s) (n[l],t) = C.table.adj (k.cast e,s) (l.cast e,t) := by
  unfold agree
  rw [beside_eq,rows_eq]
  by_cases e : n.length = C.length
  · have z : (n.map (row R)).zip ((List.finRange C.length).map fun k => (k.val,C[k])) =
        (List.finRange n.length).map fun k => (row R n[k],row C (k.cast e)) := by
      refine List.ext_getElem (by simp [e]) fun i h k => ?_
      simp only [List.getElem_zip,List.getElem_map,List.getElem_finRange]
      rfl
    rw [ite_eq_left (by simp [e]),z]
    change cond (every level _) (every _ _) false = true ↔ _
    rw [cond_true_iff,every_eq,every_eq]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨e,fun k => level_iff.mp (a _ (List.mem_map_of_mem (List.mem_finRange k))),
        fun k l => tied_iff.mp ?_⟩
      exact (every_eq _ _).mp (b _ (List.mem_map_of_mem (List.mem_finRange k))) _
        (List.mem_map_of_mem (List.mem_finRange l))
    · rintro ⟨_,a,b⟩
      constructor
      · intro q m
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
        exact level_iff.mpr (a k)
      · intro q m
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
        refine (every_eq _ _).mpr fun r m => ?_
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
        exact tied_iff.mpr (b k l)
  · rw [ite_eq_right (by simpa using e)]
    exact ⟨fun h => (Bool.false_ne_true h).elim,fun h => (e h.1).elim⟩

theorem twin_iff : twin R C = true ↔ Same R.table C.table := by
  have size_ (h : Same R.table C.table) : R.length = C.length := by
    obtain ⟨e,_⟩ := h
    simpa using Fintype.card_congr e
  unfold twin
  rw [cond_true_iff,beq_iff,size_eq,size_eq,someOf_eq]
  change (_ ∧ ∃ l ∈ perms (rows R 0),_) ↔ _
  rw [rows_eq]
  change (_ ∧ ∃ l ∈ perms ((List.finRange R.length).map (row R)),_) ↔ _
  rw [perms_map]
  refine ⟨?_,fun h => ⟨size_ h,?_⟩⟩
  · rintro ⟨_,l,m,a⟩
    obtain ⟨n,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨e,a,b⟩ := agree_iff.mp a
    have p := perms_perm k
    exact (same_select (U:=R.table) (p.nodup_iff.mpr (List.nodup_finRange _)) fun q =>
      p.mem_iff.mpr (List.mem_finRange q)).trans
        ⟨finCongr e,fun u v => b u.1 v.1 u.2 v.2,fun u => a u.1 u.2⟩
  · obtain ⟨e,a,b⟩ := h
    refine ⟨_,List.mem_map_of_mem (perms_mem (l:=(List.finRange C.length).map e.symm) ?_),
      agree_iff.mpr ⟨by simp,fun k s => ?_,fun k l s t => ?_⟩⟩
    · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.symm.injective)
        (List.nodup_finRange _)).mpr fun k => iff_of_true ?_ (List.mem_finRange k)
      exact List.mem_map.mpr ⟨e k,List.mem_finRange _,e.symm_apply_apply k⟩
    · refine (b _).trans (congrArg C.table.loc (Prod.ext ?_ rfl))
      simp; rfl
    · refine (a _ _).trans (congrArg₂ C.table.adj (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) <;>
        (simp; rfl)

lemma shows_same {Ω : ASeq} {X : Linking Ω} (a : X.Shows R.table) (b : X.Shows C.table) :
    Same R.table C.table := by
  obtain ⟨e,p,q⟩ := a
  obtain ⟨f,r,s⟩ := b
  have back (u : Token (Fin R.length)) : ((f (f.symm (e u.1)),u.2) : Token X.ι) = (e u.1,u.2) := by
    rw [f.apply_symm_apply]
  refine ⟨e.trans f.symm,fun u v => ?_,fun u => ?_⟩
  · refine Bool.eq_iff_iff.mpr ((p u v).symm.trans ?_)
    rw [← back u,← back v]
    exact r (f.symm (e u.1),u.2) (f.symm (e v.1),v.2)
  · refine (q u).symm.trans ?_
    rw [← back u]
    exact s (f.symm (e u.1),u.2)

/-! ## Representatives -/

/-- One table from every class. -/
def classes (L : List Tab) : List Tab :=
  List.rec [] (fun R _ r => cond (someOf (twin R) r) r (R :: r)) L

lemma Same.refl {κ : Type} (U : Table κ) : Same U U := ⟨Equiv.refl _,fun _ _ => rfl,fun _ => rfl⟩

lemma classes_spec (L : List Tab) : (∀ D ∈ classes L, D ∈ L) ∧
    (∀ S ∈ L, ∃ D ∈ classes L, Same S.table D.table) ∧
      (classes L).Pairwise fun S D => ¬ Same S.table D.table := by
  induction L with
  | nil => exact ⟨fun _ h => h,fun _ h => (List.not_mem_nil h).elim,List.Pairwise.nil⟩
  | cons S L ih =>
    obtain ⟨a,b,c⟩ := ih
    have e : classes (S :: L) = cond (someOf (twin S) (classes L)) (classes L)
      (S :: classes L) := rfl
    rw [e]
    cases t : someOf (twin S) (classes L) with
    | true =>
      obtain ⟨D,m,k⟩ := (someOf_eq _ _).mp t
      refine ⟨fun D m => List.mem_cons_of_mem _ (a D m),fun S' n => ?_,c⟩
      rcases List.mem_cons.mp n with rfl|n
      · exact ⟨D,m,twin_iff.mp k⟩
      · exact b S' n
    | false =>
      refine ⟨fun D m => ?_,fun S' n => ?_,.cons (fun D m k => ?_) c⟩
      · exact (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self ..)
          fun m => List.mem_cons_of_mem _ (a D m)
      · rcases List.mem_cons.mp n with rfl|n
        · exact ⟨S',List.mem_cons_self ..,Same.refl _⟩
        · obtain ⟨D,m,k⟩ := b S' n
          exact ⟨D,List.mem_cons_of_mem _ m,k⟩
      · exact Bool.false_ne_true (t.symm.trans ((someOf_eq _ _).mpr ⟨D,m,twin_iff.mpr k⟩))

end PWS.LKStar.Hughes.Eval
