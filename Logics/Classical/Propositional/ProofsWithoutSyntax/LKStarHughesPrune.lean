import ProofsWithoutSyntax.LKStarHughesCoded

/-!
# The hub of a coded table

Failing links are deleted until none is left. The leaves of a formula are numbered,
so the leaves that cross a given leaf are the bits of a number, and one bitwise
conjunction decides whether a link fails.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Linking

variable {α : Type} {Γ : ASeq} {X : Linking Γ} {T : Tab} {F : ℕ → Formula}

/-! ## Leaves -/

/-- `spots` for the kernel. -/
def leaves (A : Formula) : List Path :=
  Formula.rec (fun _ _ => [[]]) (fun _ _ a b => app (each (false :: ·) a) (each (true :: ·) b))
    (fun _ _ a b => app (each (false :: ·) a) (each (true :: ·) b)) A

/-- `meet` for the kernel. -/
def cross (A : Formula) : Path → Path → Bool :=
  Formula.rec (fun _ _ _ _ => false)
    (fun _ _ a b p q => List.rec false (fun s p _ => List.rec false (fun t q _ =>
      cond s (cond t (b p q) true) (cond t true (a p q))) q) p)
    (fun _ _ a b p q => List.rec false (fun s p _ => List.rec false (fun t q _ =>
      cond s (cond t (b p q) false) (cond t false (a p q))) q) p) A

lemma leaves_eq (A : Formula) : leaves A = spots A := by
  induction A with
  | lit => rfl
  | conj A B i j | disj A B i j =>
    change app (each _ (leaves A)) (each _ (leaves B)) = _
    rw [i,j,app_eq,each_eq,each_eq]; rfl

lemma cross_eq (A : Formula) (p q : Path) : cross A p q = meet A p q := by
  induction A generalizing p q with
  | lit => cases p <;> cases q <;> rfl
  | conj A B i j | disj A B i j =>
    rcases p with _|⟨_|_,p⟩ <;> rcases q with _|⟨_|_,q⟩ <;>
      first | rfl | exact i p q | exact j p q

/-- The leaves that cross the leaf of e. -/
def across (F : ℕ → Formula) (e : End) : ℕ :=
  marks (cross (F e.root) e.path) (leaves (F e.root))

lemma bit_across {e : End} {q : ℕ} : bit (across F e) q = true ↔
    ∃ p, (spots (F e.root))[q]? = some p ∧ meet (F e.root) e.path p = true := by
  unfold across
  rw [bit_marks,leaves_eq]
  simp only [cross_eq]

/-! ## Failing links -/

/-- A numbered link with the leaves that cross its ends. -/
abbrev Item := (ℕ × End × End) × ℕ × ℕ

def item (F : ℕ → Formula) (r : ℕ × End × End) : Item := (r,across F r.2.1,across F r.2.2)

/-- Keep the leaves that also cross the ends of i in N. -/
def narrow (N : ℕ) (i : Item) (m : ℕ) : ℕ :=
  cond (bit N (pos i.1.1 true))
    (Nat.land (cond (bit N (pos i.1.1 false)) (Nat.land m i.2.1) m) i.2.2)
    (cond (bit N (pos i.1.1 false)) (Nat.land m i.2.1) m)

def common (N : ℕ) (l : List Item) : ℕ → ℕ :=
  List.rec (fun m => m) (fun i _ r m => r (narrow N i m)) l

/-- Skew lifting fails at i among the given links. -/
def fails (alive : List Item) (i : Item) : Bool :=
  cond (Nat.beq (common i.1.2.1.near alive i.2.1) 0)
    (cond (Nat.beq (common i.1.2.2.near alive i.2.2) 0) false true) true

lemma bit_narrow {N m q : ℕ} {i : Item} : bit (narrow N i m) q = true ↔
    bit m q = true ∧ ∀ c, bit N (pos i.1.1 c) = true → bit (pick i.2 c) q = true := by
  rw [Bool.forall_bool]
  change _ ↔ _ ∧ (_ → bit i.2.1 q = true) ∧ (_ → bit i.2.2 q = true)
  unfold narrow
  have land (m n : ℕ) : bit (Nat.land m n) q = true ↔ bit m q = true ∧ bit n q = true := by
    rw [bit_land,Bool.and_eq_true]
  cases bit N (pos i.1.1 true) <;> cases bit N (pos i.1.1 false) <;>
    simp only [Bool.cond_true,Bool.cond_false,land,Bool.false_eq_true,false_imp_iff,true_imp_iff,
      and_true,true_and,and_assoc]

lemma bit_common {N q : ℕ} {l : List Item} {m : ℕ} : bit (common N l m) q = true ↔
    bit m q = true ∧ ∀ i ∈ l, ∀ c, bit N (pos i.1.1 c) = true → bit (pick i.2 c) q = true := by
  induction l generalizing m with
  | nil => simp [common]
  | cons i l ih =>
    change bit (common N l (narrow N i m)) q = true ↔ _
    rw [ih,bit_narrow,List.forall_mem_cons,and_assoc]

lemma fails_iff {l : List Item} {i : Item} : fails l i = true ↔
    ∃ b q, bit (pick i.2 b) q = true ∧ ∀ j ∈ l, ∀ c,
      bit (pick i.1.2 b).near (pos j.1.1 c) = true → bit (pick j.2 c) q = true := by
  have key (b : Bool) : Nat.beq (common (pick i.1.2 b).near l (pick i.2 b)) 0 = false ↔
      ∃ q, bit (pick i.2 b) q = true ∧ ∀ j ∈ l, ∀ c,
        bit (pick i.1.2 b).near (pos j.1.1 c) = true → bit (pick j.2 c) q = true := by
    rw [beq_false,bits_exist]
    exact exists_congr fun q => bit_common
  rw [Bool.exists_bool,← key false,← key true]
  change cond (Nat.beq (common i.1.2.1.near l i.2.1) 0) (cond (Nat.beq (common i.1.2.2.near l i.2.2) 0)
    false true) true = true ↔ Nat.beq (common i.1.2.1.near l i.2.1) 0 = false ∨
      Nat.beq (common i.1.2.2.near l i.2.2) 0 = false
  cases Nat.beq (common i.1.2.1.near l i.2.1) 0 <;>
    cases Nat.beq (common i.1.2.2.near l i.2.2) 0 <;> simp

/-! ## Deleting until nothing fails -/

/-- One pass through the list. -/
def pass (bad : List α → α → Bool) (l : List α) : List α → List α :=
  List.rec (fun kept => kept) (fun i todo r kept =>
    cond (bad (app kept (i :: todo)) i) (r kept) (r (app kept [i]))) l

def prune (bad : List α → α → Bool) (n : ℕ) : List α → List α :=
  Nat.rec (fun l => l)
    (fun _ r l => cond (Nat.beq (size (pass bad l [])) (size l)) l (r (pass bad l []))) n

variable {bad : List α → α → Bool} {I : List α → Prop}

lemma pass_spec (step : ∀ l a m, I (l ++ a :: m) → bad (l ++ a :: m) a = true → I (l ++ m))
    (l kept : List α) (h : I (kept ++ l)) : I (pass bad l kept) ∧
      (pass bad l kept).length ≤ kept.length + l.length ∧
      ((pass bad l kept).length = kept.length + l.length → ∀ a ∈ l, bad (kept ++ l) a = false) := by
  induction l generalizing kept with
  | nil => exact ⟨by rwa [List.append_nil] at h,le_rfl,fun _ _ m => by cases m⟩
  | cons i l ih =>
    change I (cond (bad (app kept (i :: l)) i) (pass bad l kept) (pass bad l (app kept [i]))) ∧ _
    have e : pass bad (i :: l) kept =
      cond (bad (app kept (i :: l)) i) (pass bad l kept) (pass bad l (app kept [i])) := rfl
    rw [e,app_eq,app_eq]
    cases b : bad (kept ++ i :: l) i with
    | true =>
      obtain ⟨p,q,_⟩ := ih kept (step _ _ _ h b)
      refine ⟨p,q.trans (by simp),fun k => ?_⟩
      rw [List.length_cons] at k
      change (pass bad l kept).length = _ at k
      omega
    | false =>
      have a : (kept ++ [i]) ++ l = kept ++ i :: l := by simp
      obtain ⟨p,q,r⟩ := ih (kept ++ [i]) (a ▸ h)
      rw [a] at r
      have n : (kept ++ [i]).length + l.length = kept.length + (i :: l).length := by
        simp; omega
      rw [n] at q r
      exact ⟨p,q,fun k => List.forall_mem_cons.mpr ⟨b,r k⟩⟩

theorem prune_spec (step : ∀ l a m, I (l ++ a :: m) → bad (l ++ a :: m) a = true → I (l ++ m))
    (n : ℕ) (l : List α) (h : I l) (len : l.length ≤ n) :
    I (prune bad n l) ∧ ∀ a ∈ prune bad n l, bad (prune bad n l) a = false := by
  induction n generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
    exact ⟨h,fun _ m => by cases m⟩
  | succ n ih =>
    have e : prune bad (n + 1) l =
      cond (Nat.beq (size (pass bad l [])) (size l)) l (prune bad n (pass bad l [])) := rfl
    obtain ⟨p,q,r⟩ := pass_spec step l [] h
    rw [List.length_nil,Nat.zero_add] at q r
    rw [e]
    cases b : Nat.beq (size (pass bad l [])) (size l) with
    | true =>
      rw [beq_iff,size_eq,size_eq] at b
      exact ⟨h,r b⟩
    | false =>
      rw [beq_false,size_eq,size_eq] at b
      exact ih _ p (by omega)

/-! ## The hub -/

/-- The ends of the links of a table with their numbers. -/
def plain (r : ℕ × End × End) : Desc × Desc := both (desc 0 0 r)

def hub (F : ℕ → Formula) (T : Tab) : Tab :=
  assemble (each (fun i => plain i.1) (prune fails (size T) (each (item F) (rows T 0))))

lemma plain_loc (k : Fin T.length) (b : Bool) :
    T.table.loc (k,b) = (pick (plain (k.val,T[k])) b).loc := by
  rw [plain,pick_both]; rfl

lemma plain_adj (k l : Fin T.length) (b c : Bool) : T.table.adj (k,b) (l,c) =
    meets (pick (plain (k.val,T[k])) b) (pick (plain (l.val,T[l])) c) := by
  rw [plain,pick_both,plain,pick_both]; rfl

/-- Selected links of a table. -/
lemma same_selection (l : List (Fin T.length)) :
    Same (select T.table l) (assemble (l.map fun k => plain (k.val,T[k]))).table :=
  same_assemble (fun k _ => plain_loc k) fun k _ l _ => plain_adj k l

/-- The abstract formulas for the coded ones. -/
def spell (F : ℕ → Formula) (z : Addr) : Formula := F (code z)

lemma spell_dec (n : ℕ) : spell F (dec n) = F n := congrArg F (code_dec n)

lemma spell_loc (e : End) : spell F e.loc.1 = F e.root := spell_dec _

/-- The bits decide whether a link fails. -/
lemma fails_bad (hom : ∀ u v, T.table.adj u v = true → (T.table.loc u).1 = (T.table.loc v).1)
    (alive : List (Fin T.length)) (k : Fin T.length) :
    fails (alive.map fun k => item F (k.val,T[k])) (item F (k.val,T[k])) = true ↔
      T.table.Bad (spell F) (fun j => True ∧ j ∈ alive) k := by
  have at_ (j : Fin T.length) (c : Bool) :
      pick (item F (j.val,T[j])).2 c = across F (pick T[j] c) := by cases c <;> rfl
  have root (j : Fin T.length) (c : Bool) :
      spell F (T.table.loc (j,c)).1 = F (pick T[j] c).root := spell_loc _
  have same {b : Bool} {v : Token (Fin T.length)} (a : T.table.adj (k,b) v = true) :
      F (pick T[v.1] v.2).root = F (pick T[k] b).root := by
    rw [← root v.1 v.2,← root k b,hom _ _ a]
  rw [fails_iff]
  refine exists_congr fun b => ?_
  rw [root]
  constructor
  · rintro ⟨q,h,f⟩
    rw [at_,bit_across] at h
    obtain ⟨p,e,m⟩ := h
    refine ⟨p,List.mem_of_getElem? e,m,fun v n a => ?_⟩
    have := f _ (List.mem_map_of_mem n.2) v.2 a
    rw [at_,bit_across,same a] at this
    obtain ⟨p',e',m'⟩ := this
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact m'
  · rintro ⟨p,e,m,f⟩
    obtain ⟨q,e⟩ := List.mem_iff_getElem?.mp e
    refine ⟨q,by rw [at_,bit_across]; exact ⟨p,e,m⟩,fun i n c a => ?_⟩
    obtain ⟨j,n',rfl⟩ := List.mem_map.mp n
    rw [at_,bit_across,same (v:=(j,c)) a]
    exact ⟨p,e,f (j,c) ⟨trivial,n'⟩ a⟩

lemma shows_hom (h : X.Shows T.table) (u v : Token (Fin T.length))
    (a : T.table.adj u v = true) : (T.table.loc u).1 = (T.table.loc v).1 := by
  obtain ⟨e,p,q⟩ := h
  rw [← q u,← q v]
  exact (X.hom ((p u v).mpr a)).1

/-- The computed table shows the hub. -/
theorem shows_hub (h : X.Shows T.table) (f : Forms Γ (spell F)) :
    X.core.Shows (hub F T).table := by
  have h' := h
  obtain ⟨e,adj,loc⟩ := h
  let e₁ : {k : Fin T.length // True} ≃ X.ι := (Equiv.subtypeUnivEquiv fun _ => trivial).trans e
  obtain ⟨adj₁,loc₁⟩ := numbered (T:=T.table) (e:=e₁) (fun u v => adj (u.1.val,u.2) (v.1.val,v.2))
    fun u => loc (u.1.val,u.2)
  let g (i : X.ι) : Fin T.length := (e₁.symm i).val
  have bad (alive : List (Fin T.length)) (i : X.ι) : X.Fails {j | g j ∈ alive} i ↔
      fails (alive.map fun k => item F (k.val,T[k])) (item F ((g i).val,T[g i])) = true :=
    (fails_table adj₁ loc₁ f (· ∈ alive) i).trans (fails_bad (shows_hom h') alive (g i)).symm
  let I (l : List Item) : Prop := ∃ alive : List (Fin T.length),
    l = alive.map (fun k => item F (k.val,T[k])) ∧ alive.Nodup ∧ X.hub ⊆ {j | g j ∈ alive}
  have step (l : List Item) (a : Item) (m : List Item) (i : I (l ++ a :: m))
      (b : fails (l ++ a :: m) a = true) : I (l ++ m) := by
    obtain ⟨alive,s,nd,sub⟩ := i
    obtain ⟨l',r,rfl,rfl,s'⟩ := List.append_eq_map_iff.mp s
    obtain ⟨k,m',rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp s'
    refine ⟨l' ++ m',(List.map_append ..).symm,?_,fun j n => ?_⟩
    · exact nd.sublist (List.Sublist.append_left (List.sublist_cons_self k m') l')
    · have n' := sub n
      change g j ∈ l' ++ k :: m' at n'
      by_cases c : g j = k
      · subst c
        exact (lifts_iff.mp X.lifts_hub j n (((bad _ j).mpr (s ▸ b)).mono sub)).elim
      · change g j ∈ l' ++ m'
        rw [List.mem_append,List.mem_cons] at n'
        rw [List.mem_append]
        tauto
  have start : I (each (item F) (rows T 0)) :=
    ⟨List.finRange T.length,by rw [each_eq,rows_eq,List.map_map]; rfl,List.nodup_finRange _,
      fun _ _ => List.mem_finRange _⟩
  obtain ⟨⟨alive,s,nd,sub⟩,none⟩ := prune_spec step (size T) _ start (by simp [rows_eq])
  have eq : X.hub = {j | g j ∈ alive} := by
    refine Set.Subset.antisymm sub (Lifts.sub_hub (lifts_iff.mpr fun j m n => ?_))
    have := none (item F ((g j).val,T[g j])) (by
      rw [s]; exact List.mem_map_of_mem (f:=fun k : Fin T.length => item F (k.val,T[k])) m)
    rw [s,(bad alive j).mp n] at this
    cases this
  have shows : X.core.Shows (select T.table alive) := by
    have bij : Function.Bijective fun k : Fin alive.length =>
        (⟨e alive[k],by rw [eq]; change (e₁.symm (e _)).val ∈ alive
                        simp [e₁]⟩ : X.hub) := by
      constructor
      · intro k l n
        exact select_injective nd (e.injective (congrArg Subtype.val n))
      · rintro ⟨i,m⟩
        rw [eq] at m
        obtain ⟨k,n⟩ := List.mem_iff_get.mp m
        refine ⟨k,Subtype.ext ?_⟩
        change e (alive.get k) = i
        rw [n]
        change e (e₁.symm i).val = i
        simp [e₁]
    exact ⟨Equiv.ofBijective _ bij,fun u v => adj (alive[u.1],u.2) (alive[v.1],v.2),
      fun u => loc (alive[u.1],u.2)⟩
  have := shows.like (same_selection alive)
  unfold hub
  rw [each_eq,s,List.map_map]
  exact this

end PWS.LKStar.Hughes.Eval
