import ProofsWithoutSyntax.LKStarHughesPrune

/-!
# Steps on coded tables

The steps of Hughes's cut elimination and the encoding of two proofs, computed on
coded tables. Each of them assembles a table that agrees with the corresponding
abstract one.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Linking

variable {T S : Tab} {c : ℕ} {o t : Bool}

/-! ## Compound cuts -/

/-- Equality of signs. -/
def alike (a b : Bool) : Bool := cond a b (cond b false true)

lemma alike_iff {a b : Bool} : alike a b = true ↔ a = b := by cases a <;> cases b <;> simp [alike]

/-- The end e does not lie below a part that the mark m leaves out. -/
def part (c : ℕ) (o : Bool) (m : Option Bool) (e : End) : Bool :=
  cond (Nat.beq e.root c) (match m, e.path with
    | none, a :: _ => alike a o
    | some b, a :: d :: _ => cond (alike a o) false (alike d b)
    | some _, a :: [] => cond (alike a o) false true
    | _, [] => true) true

/-- The new root and path of an end. -/
def shift (c : ℕ) (e : End) : ℕ × Path :=
  cond (Nat.beq e.root c) (match e.path with
    | u :: v :: p => (cond v (high c) (low c),u :: p)
    | _ => (e.root,e.path)) (e.root,e.path)

/-- 1 and 2 for the two new cuts, 0 for the other roots. -/
def kind (c r : ℕ) : ℕ := cond (Nat.beq r (low c)) 1 (cond (Nat.beq r (high c)) 2 0)

def moved (c tag : ℕ) (r : ℕ × End × End) (b : Bool) : Desc :=
  ⟨(shift c (pick r.2 b)).1,(shift c (pick r.2 b)).2,tag,pos r.1 b,(pick r.2 b).near,
    kind c (shift c (pick r.2 b)).1⟩

def mark (m : Option Bool) : ℕ := Option.rec 0 (fun b => cond b 2 1) m

/-- The step at a compound cut, whose disjunction is the conjunct o. -/
def compound (c : ℕ) (o : Bool) (T : Tab) : Tab :=
  assemble (spread [none,some false,some true] fun m => each (fun r => both (moved c (mark m) r))
    (sift (fun r => cond (part c o m r.2.1) (part c o m r.2.2) false) (rows T 0)))

lemma root_iff {e : End} : e.loc.1 = dec c ↔ e.root = c := dec_inj

lemma part_none {e : End} : part c o none e = true ↔ ¬ Below (dec c) [!o] e.loc := by
  obtain ⟨r,p,n⟩ := e
  unfold part Below
  rw [root_iff]
  by_cases h : r = c
  · subst h
    rw [beq_iff.mpr rfl]
    cases p with
    | nil => simp [End.loc]
    | cons a p =>
      change alike a o = true ↔ ¬ (_ ∧ [!o] <+: a :: p)
      rw [alike_iff,List.cons_prefix_cons]
      cases a <;> cases o <;> simp
  · rw [beq_false.mpr h]
    exact iff_of_true rfl fun k => h k.1

lemma part_some {e : End} {b : Bool} : part c o (some b) e = true ↔
    ¬ Below (dec c) [o] e.loc ∧ ¬ Below (dec c) [!o,!b] e.loc := by
  obtain ⟨r,p,n⟩ := e
  unfold part Below
  rw [root_iff]
  by_cases h : r = c
  · subst h
    rw [beq_iff.mpr rfl]
    rcases p with _|⟨a,_|⟨d,p⟩⟩
    · simp [End.loc]
    · change cond (alike a o) false true = true ↔ ¬ (_ ∧ [o] <+: [a]) ∧ ¬ (_ ∧ [!o,!b] <+: [a])
      rw [List.cons_prefix_cons,List.cons_prefix_cons]
      cases a <;> cases o <;> simp [alike]
    · change cond (alike a o) false (alike d b) = true ↔
        ¬ (_ ∧ [o] <+: a :: d :: p) ∧ ¬ (_ ∧ [!o,!b] <+: a :: d :: p)
      rw [List.cons_prefix_cons,List.cons_prefix_cons,List.cons_prefix_cons]
      cases a <;> cases o <;> cases b <;> cases d <;> simp [alike]
  · rw [beq_false.mpr h]
    exact iff_of_true rfl ⟨fun k => h k.1,fun k => h k.1⟩

lemma shift_loc (e : End) : (dec (shift c e).1,(shift c e).2) = move (dec c) e.loc := by
  obtain ⟨r,p,n⟩ := e
  unfold shift move
  by_cases h : r = c
  · subst h
    rw [ite_eq_left (root_iff.mpr rfl),beq_iff.mpr rfl]
    rcases p with _|⟨u,_|⟨v,p⟩⟩
    · rfl
    · rfl
    · cases v
      · exact Prod.ext (dec_low r) rfl
      · exact Prod.ext (dec_high r) rfl
  · rw [ite_eq_right (mt root_iff.mp h),beq_false.mpr h]
    rfl

lemma kind_iff {r s : ℕ} : cond (Nat.beq (kind c r) 0) false (Nat.beq (kind c r) (kind c s)) =
    true ↔ r = s ∧ (r = low c ∨ r = high c) := by
  have ne : low c ≠ high c := by change 2 * c + 1 ≠ 2 * (2 * c + 1); omega
  have key (n : ℕ) : (n = low c ∧ kind c n = 1) ∨ (n = high c ∧ kind c n = 2) ∨
      (n ≠ low c ∧ n ≠ high c ∧ kind c n = 0) := by
    unfold kind
    by_cases h : n = low c
    · exact .inl ⟨h,by rw [beq_iff.mpr h]; rfl⟩
    · by_cases k : n = high c
      · exact .inr (.inl ⟨k,by rw [beq_false.mpr h,beq_iff.mpr k]; rfl⟩)
      · exact .inr (.inr ⟨h,k,by rw [beq_false.mpr h,beq_false.mpr k]; rfl⟩)
  rcases key r with ⟨h,a⟩|⟨h,a⟩|⟨h,h',a⟩ <;> rcases key s with ⟨k,b⟩|⟨k,b⟩|⟨k,k',b⟩ <;>
    rw [a,b] <;> simp only [Nat.beq] <;> simp <;> omega

lemma mark_iff {m n : Option Bool} : Nat.beq (mark m) (mark n) = true ↔ m = n := by
  rcases m with _|_|_ <;> rcases n with _|_|_ <;> simp [mark]

/-- The links of the compound step, each with its mark. -/
def partList (c : ℕ) (o : Bool) (T : Tab) : List (Fin T.length × Option Bool) :=
  [none,some false,some true].flatMap fun m => ((List.finRange T.length).filter fun k =>
    cond (part c o m T[k].1) (part c o m T[k].2) false).map (·,m)

lemma mem_partList (q : Fin T.length × Option Bool) :
    q ∈ partList c o T ↔ T.table.Part (dec c) o q := by
  obtain ⟨k,m⟩ := q
  have mem : (k,m) ∈ partList c o T ↔ part c o m T[k].1 = true ∧ part c o m T[k].2 = true := by
    simp only [partList,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
    constructor
    · rintro ⟨m',_,k',⟨_,h⟩,rfl,rfl⟩
      revert h
      cases part c o m' T[k'].1 <;> simp
    · rintro ⟨h,h'⟩
      refine ⟨m,?_,k,⟨List.mem_finRange k,?_⟩,rfl,rfl⟩
      · rcases m with _|_|_ <;> simp
      · rw [h,h']; rfl
  rw [mem]
  cases m with
  | none =>
    rw [part_none,part_none]
    change _ ↔ ∀ r, ¬ Below (dec c) [!o] (T.table.loc (k,r))
    rw [Bool.forall_bool]; rfl
  | some b =>
    rw [part_some,part_some]
    change _ ↔ ∀ r, ¬ Below (dec c) [o] (T.table.loc (k,r)) ∧
      ¬ Below (dec c) [!o,!b] (T.table.loc (k,r))
    rw [Bool.forall_bool]; rfl

lemma partList_nodup : (partList c o T).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun m _ => ?_,?_⟩
  · exact ((List.nodup_finRange _).filter _).map fun a b h => congrArg Prod.fst h
  · refine List.Pairwise.imp (R:=(· ≠ ·)) (fun {m n} h => ?_) (by simp)
    intro q a b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,e⟩ := List.mem_map.mp b
    exact h (congrArg Prod.snd e).symm

/-- The computed table of a compound step. -/
theorem same_compound :
    Same (select (T.table.compound (dec c)) (partList c o T)) (compound c o T).table := by
  have e : compound c o T = assemble ((partList c o T).map fun q =>
      both (moved c (mark q.2) (q.1.val,T[q.1]))) := by
    unfold compound partList
    rw [spread_eq,List.map_flatMap]
    refine congrArg (fun f => assemble (List.flatMap f _)) (funext fun m => ?_)
    rw [each_eq,sift_eq,rows_eq,List.filter_map,List.map_map,List.map_map]
    rfl
  rw [e]
  refine same_assemble (fun q _ b => ?_) fun p _ q _ b d => ?_
  · rw [pick_both]
    exact (shift_loc _).symm
  · rw [pick_both,pick_both]
    change (if p.2 = q.2 then _ else decide _) =
      cond (Nat.beq (mark p.2) (mark q.2)) (bit _ _) (cond _ false _)
    by_cases h : p.2 = q.2
    · rw [ite_eq_left h,mark_iff.mpr h]; rfl
    · rw [ite_eq_right h,Bool.eq_false_iff.mpr (mt mark_iff.mp h),Bool.cond_false,Bool.eq_iff_iff,
        decide_eq_true_iff]
      refine Iff.trans ?_ kind_iff.symm
      have at_ (r : ℕ × End × End) (b : Bool) : (move (dec c) (pick r.2 b).loc).1 =
        dec (shift c (pick r.2 b)).1 := congrArg Prod.fst (shift_loc _).symm
      change (move (dec c) (pick T[p.1] b).loc).1 = (move (dec c) (pick T[q.1] d).loc).1 ∧
        ((move (dec c) (pick T[p.1] b).loc).1 = _ ∨ (move (dec c) (pick T[p.1] b).loc).1 = _) ↔ _
      rw [at_ (p.1.val,T[p.1]),at_ (q.1.val,T[q.1]),← dec_low,← dec_high,dec_inj,dec_inj,dec_inj]

/-! ## Literal cuts -/

def there (c : ℕ) (r : ℕ × End × End) (b : Bool) : Bool := Nat.beq (pick r.2 b).root c

/-- An end of the copy of g for h. An end at c is replaced by the one of h. -/
def guest (c : ℕ) (h g : ℕ × End × End) (b : Bool) : Desc :=
  cond (there c g b) (desc 0 0 h b) (desc (Nat.succ h.1) 0 g b)

/-- The step at a literal cut, whose hosts have an end of sign t there. -/
def literal (c : ℕ) (t : Bool) (T : Tab) : Tab :=
  assemble (app
    (each (fun r => both (desc 0 0 r))
      (sift (fun r => cond (there c r t) false (cond (there c r !t) false true)) (rows T 0)))
    (spread (sift (fun r => cond (there c r t) (cond (there c r !t) false true) false) (rows T 0))
      fun h => each (fun g => both (guest c h g))
        (sift (fun r => cond (there c r t) false true) (rows T 0))))

lemma there_iff {r : ℕ × End × End} {b : Bool} :
    there c r b = true ↔ (pick r.2 b).loc.1 = dec c := beq_iff.trans root_iff.symm

/-- The links of the literal step. -/
def slotList (c : ℕ) (t : Bool) (T : Tab) :
    List (Fin T.length ⊕ Fin T.length × Fin T.length) :=
  ((List.finRange T.length).filter fun k => cond (there c (k.val,T[k]) t) false
    (cond (there c (k.val,T[k]) !t) false true)).map Sum.inl ++
  ((List.finRange T.length).filter fun k => cond (there c (k.val,T[k]) t)
    (cond (there c (k.val,T[k]) !t) false true) false).flatMap fun k =>
      ((List.finRange T.length).filter fun k => cond (there c (k.val,T[k]) t) false true).map
        fun l => Sum.inr (k,l)

lemma mem_slotList (q : Fin T.length ⊕ Fin T.length × Fin T.length) :
    q ∈ slotList c t T ↔ T.table.Slot (dec c) t q := by
  have at_ (k : Fin T.length) (b : Bool) :
      there c (k.val,T[k]) b = false ↔ (T.table.loc (k,b)).1 ≠ dec c := by
    rw [← Bool.not_eq_true,there_iff]; rfl
  have on (k : Fin T.length) (b : Bool) :
      there c (k.val,T[k]) b = true ↔ (T.table.loc (k,b)).1 = dec c := there_iff
  rcases q with k|⟨k,l⟩
  · change _ ↔ (T.table.loc (k,t)).1 ≠ dec c ∧ (T.table.loc (k,!t)).1 ≠ dec c
    rw [← at_,← at_]
    simp only [slotList,List.mem_append,List.mem_map,List.mem_filter,List.mem_flatMap,
      List.mem_finRange,true_and,Sum.inl.injEq,exists_eq_right,reduceCtorEq,and_false,
      exists_false,or_false]
    cases there c (k.val,T[k]) t <;> cases there c (k.val,T[k]) !t <;> simp
  · change _ ↔ (T.table.loc (k,t)).1 = dec c ∧ (T.table.loc (k,!t)).1 ≠ dec c ∧
      (T.table.loc (l,t)).1 ≠ dec c
    rw [← at_,← at_,← on]
    simp only [slotList,List.mem_append,List.mem_map,List.mem_filter,List.mem_flatMap,
      List.mem_finRange,true_and,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq,and_false,
      exists_false,false_or]
    constructor
    · rintro ⟨k₀,h,l₀,k',rfl,rfl⟩
      revert h k'
      cases there c (k₀.val,T[k₀]) t <;> cases there c (k₀.val,T[k₀]) !t <;>
        cases there c (l₀.val,T[l₀]) t <;> simp
    · rintro ⟨h,h',k'⟩
      exact ⟨k,by rw [h,h']; rfl,l,by rw [k']; rfl,rfl,rfl⟩

lemma slotList_nodup : (slotList c t T).Nodup := by
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · exact ((List.nodup_finRange _).filter _).map Sum.inl_injective
  · refine List.nodup_flatMap.mpr ⟨fun k _ => ?_,?_⟩
    · exact ((List.nodup_finRange _).filter _).map fun a b h =>
        congrArg Prod.snd (Sum.inr.inj h)
    · refine List.Pairwise.imp (R:=(· ≠ ·)) (fun {m n} h => ?_)
        ((List.nodup_finRange _).filter _)
      intro q a b
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨_,_,e⟩ := List.mem_map.mp b
      exact h (congrArg Prod.fst (Sum.inr.inj e)).symm
  · intro a h b k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,k⟩ := List.mem_flatMap.mp k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    exact Sum.inl_ne_inr

/-- The end that a new end stands for, with the tag of its copy. -/
def origin (T : Tab) : Token (Fin T.length) ⊕ Fin T.length × Token (Fin T.length) → Desc :=
  Sum.elim (fun u => desc 0 0 (u.1.val,T[u.1]) u.2)
    fun q => desc (Nat.succ q.1.val) 0 (q.2.1.val,T[q.2.1]) q.2.2

/-- The computed table of a literal step. -/
theorem same_literal : Same (select (T.table.literal (dec c)) (slotList c t T))
    (literal c t T).table := by
  let D : Fin T.length ⊕ Fin T.length × Fin T.length → Desc × Desc :=
    Sum.elim (fun k => both (desc 0 0 (k.val,T[k])))
      fun q => both (guest c (q.1.val,T[q.1]) (q.2.val,T[q.2]))
  have e : literal c t T = assemble ((slotList c t T).map D) := by
    unfold literal slotList
    rw [app_eq,spread_eq,each_eq,sift_eq,sift_eq,sift_eq,rows_eq,List.map_append,List.map_flatMap]
    refine congrArg assemble (congrArg₂ _ ?_ ?_)
    · rw [List.filter_map,List.map_map,List.map_map]; rfl
    · rw [List.filter_map,List.filter_map,List.flatMap_map]
      refine congrArg₂ _ ?_ rfl
      funext k
      rw [each_eq,List.map_map,List.map_map]; rfl
  have src (q : Fin T.length ⊕ Fin T.length × Fin T.length) (b : Bool) :
      pick (D q) b = origin T (T.table.source (dec c) (q,b)) := by
    rcases q with k|⟨k,l⟩
    · exact pick_both _ _
    · refine (pick_both _ _).trans ?_
      change cond (there c (l.val,T[l]) b) _ _ = origin T (if _ then _ else _)
      by_cases h : (T.table.loc (l,b)).1 = dec c
      · rw [ite_eq_left h,(there_iff (r:=(l.val,T[l]))).mpr h]; rfl
      · rw [ite_eq_right h,Bool.eq_false_iff.mpr (mt (there_iff (r:=(l.val,T[l]))).mp h)]; rfl
  rw [e]
  refine same_assemble (fun q _ b => ?_) fun p _ q _ b d => ?_
  · rw [src]
    change Sum.elim _ _ (T.table.source (dec c) (q,b)) = _
    rcases T.table.source (dec c) (q,b) with u|⟨k,u⟩ <;> rfl
  · rw [src,src]
    change T.table.sheet (T.table.source (dec c) (p,b)) (T.table.source (dec c) (q,d)) = _
    generalize T.table.source (dec c) (p,b) = u
    generalize T.table.source (dec c) (q,d) = v
    rcases u with u|⟨k,u⟩ <;> rcases v with v|⟨l,v⟩
    · rfl
    · rfl
    · rfl
    · change (decide (k = l) && T.table.adj u v) =
        cond (Nat.beq (Nat.succ k.val) (Nat.succ l.val)) (bit _ _) false
      by_cases h : k = l
      · rw [decide_eq_true h,beq_iff.mpr (congrArg (fun k => Nat.succ (Fin.val k)) h)]; rfl
      · rw [decide_eq_false h,beq_false.mpr fun n => h (Fin.ext (Nat.succ.inj n))]; rfl

/-! ## The encoding of two proofs -/

/-- An end of one of the two proofs. The ends at i move below the conjunct s of c. -/
def port (c i tag : ℕ) (s : Bool) (r : ℕ × End × End) (b : Bool) : Desc :=
  cond (there i r b) ⟨c,s :: (pick r.2 b).path,tag,pos r.1 b,(pick r.2 b).near,1⟩ (desc tag 0 r b)

def join (c i j : ℕ) (T S : Tab) : Tab :=
  assemble (app (each (fun r => both (port c i 0 false r)) (rows T 0))
    (each (fun r => both (port c j 1 true r)) (rows S 0)))

/-- The computed table of ⟨X ⩓ Y⟩. -/
theorem same_join {i j : ℕ} : Same (T.table.encode S.table (dec i) (dec j) (dec c))
    (join c i j T S).table := by
  let l : List (Fin T.length ⊕ Fin S.length) :=
    (List.finRange T.length).map Sum.inl ++ (List.finRange S.length).map Sum.inr
  let D : Fin T.length ⊕ Fin S.length → Desc × Desc :=
    Sum.elim (fun k => both (port c i 0 false (k.val,T[k])))
      fun k => both (port c j 1 true (k.val,S[k]))
  have e : join c i j T S = assemble (l.map D) := by
    unfold join
    rw [app_eq,each_eq,each_eq,rows_eq,rows_eq,List.map_append,List.map_map,List.map_map,
      List.map_map,List.map_map]
    rfl
  have nd : l.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective,fun a h b k => ?_⟩
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    exact Sum.inl_ne_inr
  have all (q : Fin T.length ⊕ Fin S.length) : q ∈ l := by
    refine List.mem_append.mpr ?_
    rcases q with k|k
    · exact .inl (List.mem_map_of_mem (List.mem_finRange k))
    · exact .inr (List.mem_map_of_mem (List.mem_finRange k))
  have cls (i tag : ℕ) (s : Bool) (r : ℕ × End × End) (b : Bool) :
      (port c i tag s r b).cls = cond (there i r b) 1 0 := by
    unfold port; cases there i r b <;> rfl
  have tags (i tag : ℕ) (s : Bool) (r : ℕ × End × End) (b : Bool) :
      (port c i tag s r b).tag = tag := by unfold port; cases there i r b <;> rfl
  have srcs (i tag : ℕ) (s : Bool) (r : ℕ × End × End) (b : Bool) :
      (port c i tag s r b).src = pos r.1 b := by unfold port; cases there i r b <;> rfl
  have nears (i tag : ℕ) (s : Bool) (r : ℕ × End × End) (b : Bool) :
      (port c i tag s r b).near = (pick r.2 b).near := by unfold port; cases there i r b <;> rfl
  have locs (i tag : ℕ) (s : Bool) (r : ℕ × End × End) (b : Bool) :
      (if (pick r.2 b).loc.1 = dec i then (dec c,s :: (pick r.2 b).loc.2) else (pick r.2 b).loc) =
        (port c i tag s r b).loc := by
    unfold port
    by_cases h : (pick r.2 b).loc.1 = dec i
    · rw [ite_eq_left h,there_iff.mpr h]; rfl
    · rw [ite_eq_right h,Bool.eq_false_iff.mpr (mt there_iff.mp h)]; rfl
  have inside (i tag : ℕ) (s : Bool) (r r' : ℕ × End × End) (b d : Bool) :
      meets (port c i tag s r b) (port c i tag s r' d) = bit (pick r.2 b).near (pos r'.1 d) := by
    unfold meets
    rw [tags,tags,beq_iff.mpr rfl,nears,srcs]; rfl
  have between (i i' tag tag' : ℕ) (n : tag ≠ tag') (s s' : Bool) (r r' : ℕ × End × End)
      (b d : Bool) : meets (port c i tag s r b) (port c i' tag' s' r' d) =
        decide ((pick r.2 b).loc.1 = dec i ∧ (pick r'.2 d).loc.1 = dec i') := by
    unfold meets
    rw [tags,tags,beq_false.mpr n,cls,cls,Bool.eq_iff_iff,decide_eq_true_iff,← there_iff,
      ← there_iff]
    cases there i r b <;> cases there i' r' d <;> simp
  rw [e]
  refine (same_select nd all).trans (same_assemble (fun q _ b => ?_) fun p _ q _ b d => ?_)
  · rcases q with k|k
    · refine Eq.trans ?_ (congrArg Desc.loc (pick_both _ _).symm)
      exact locs i 0 false (k.val,T[k]) b
    · refine Eq.trans ?_ (congrArg Desc.loc (pick_both _ _).symm)
      exact locs j 1 true (k.val,S[k]) b
  · rcases p with k|k <;> rcases q with l|l <;>
      refine Eq.trans ?_ (congrArg₂ meets (pick_both _ _).symm (pick_both _ _).symm)
    · exact (inside i 0 false (k.val,T[k]) (l.val,T[l]) b d).symm
    · exact (between i j 0 1 (by decide) false true (k.val,T[k]) (l.val,S[l]) b d).symm
    · refine Eq.trans ?_ (between j i 1 0 (by decide) true false (k.val,S[k]) (l.val,T[l]) b d).symm
      exact decide_eq_decide.mpr and_comm
    · exact (inside j 1 true (k.val,S[k]) (l.val,S[l]) b d).symm

end PWS.LKStar.Hughes.Eval
