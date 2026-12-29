import ProofsWithoutSyntax.LKStarG12Statements
import ProofsWithoutSyntax.LKStarG12Confluent

/-!
# c1 · No move except M3 can be omitted

For each of the other eight moves there is an invariant of all rules of the remaining moves, also
in contexts and in both directions, that separates an ordinary proof u of LK*W from `gc u`.

* O2, O3, O4, M4, M5: the number of contractions, of ∨-rules, of ∧-rules, of axioms, and of leaves.
* O1, M1: `ev s e t K`. The roots in K are marked. A root gets the number of copies that
  are not weakened. If s holds then a live rule for ∨ makes the weakened roots of its context
  count as well. If e holds then an ∧ with one weakened input marks the other input.
* M2: `val t`. A mark acts only on proofs with one axiom and no live rule.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12

open Perm Weak Weak.Full

variable {p q t u : FPT} {x y z : Addr} {K S T : Set Addr} {s e : Prop} {r : URule} {m : Move}

lemma Ruled.rule {n} (h : Ruled n p q) : LRule p q := by
  cases h <;> constructor <;> assumption

lemma StepWithout.good {a b : FPT} (h : StepWithout m a b) (g : FGood a) :
    FGood b := by
  have key : LStep a b := by
    clear g
    induction h with
    | rule _ r g => exact .rule r.rule g
    | ctx C _ ih => exact .ctx C ih
  exact key.good g

/-- An invariant of the rules that is compatible with contexts is one of the equality. -/
lemma invariant {α : Type*} (I : FPT → α) (R : ∀ {n a b}, n ≠ m → Ruled n a b → FGood a → I a = I b)
    (C : ∀ {a b} (C : Full.Context), a.concl = b.concl → I a = I b → I (C.plug a) = I (C.plug b))
    (h : Relation.EqvGen (StepWithout m) t u) : I t = I u := by
  have c {a b} (h : StepWithout m a b) : a.concl = b.concl := by
    induction h with
    | rule _ r g => exact ((LRed.single r.rule g).structural.2)
    | ctx C _ ih => exact plug_concl C ih
  induction h with
  | rel a b h =>
    induction h with
    | rule n r g => exact R n r g
    | ctx D h ih => exact C D (c h) ih
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

/-! ## Counts -/

structure Weights where
  ctr : ℕ
  or : ℕ
  and : ℕ
  ax : ℕ
  star : ℕ

def count (w : Weights) : FPT → ℕ
  | .ax .. | .ident .. => w.ax
  | .star => w.star
  | .un .ctr _ t => w.ctr + count w t
  | .un _ _ t => w.or + count w t
  | .and _ p q => w.and + (count w p + count w q)
  | .mix p q => count w p + count w q
  | .wk _ _ t | .mark _ t => count w t

@[simp] lemma count_readdress (w : Weights) (σ : Addr → Addr) (t : FPT) :
    count w (t.readdress σ) = count w t := by
  induction t with
  | un r x t ih => cases r <;> simp_all [count,FPT.readdress]
  | _ => simp_all [count,FPT.readdress]

@[simp] lemma count_marks (w : Weights) (l : List Addr) (t : FPT) : count w (marks l t) = count w t := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [marks,count] using ih

@[simp] lemma count_restore (w : Weights) (Γ : ASeq) (l : List Addr) (t : FPT) :
    count w (Full.restore Γ l t) = count w t := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => rw [Full.restore,ih]; rfl

lemma count_plug (w : Weights) (C : Full.Context) (h : count w p = count w q) :
    count w (C.plug p) = count w (C.plug q) := by
  induction C with
  | hole => exact h
  | un r x C ih => cases r <;> simp [Full.Context.plug,count,ih]
  | _ => simp_all [Full.Context.plug,count]

/-- What a move does to the weights. -/
def Fits (w : Weights) : Move → Prop
  | .O2 => w.ctr = 0
  | .O3 => w.or = 0
  | .O4 => w.and = 0
  | .M4 => w.ax = w.star
  | .M5 => w.star = 0
  | _ => True

lemma count_rule (w : Weights) (f : ∀ n, n ≠ m → Fits w n) {n} (h : Ruled n p q) (o : n ≠ m) :
    count w p = count w q := by
  have g := f n o
  cases h with
  | @m2un x r p => cases r <;> simp [count]
  | @wun x y A r p | @m2side x y r p => cases r <;> simp [count]
  | _ => simp_all [count,Fits,axPad,idPad] <;> omega

lemma count_gc (w : Weights) (t : FPT) : count w (Full.gc t) = count w (excCore t) := count_restore ..

/-! ## The evaluator for O1 and M1 -/

/-- The labels of an ∨ or a contraction. -/
def unL (s : Prop) (r : URule) (x : Addr) (Γ : ASeq) (v : Addr → ℕ) : Addr → ℕ := fun z =>
  if z = x then (r.digits.map fun d => v (d::x)).sum else
  if z ∈ Inputs r x then 0 else
  if s ∧ r ≠ .ctr ∧ (r.digits.map fun d => v (d::x)).sum ≠ 0 ∧ Γ z ≠ none then max 1 (v z) else v z

/-- The labels of an ∧. -/
def andL (x : Addr) (v w : Addr → ℕ) : Addr → ℕ := fun z =>
  if z = x then v (0::x) + w (1::x) else if z = 0::x ∨ z = 1::x then 0 else v z + w z

/-- The labels of the roots and the number of axioms that are left. -/
def ev (s e : Prop) : FPT → Set Addr → (Addr → ℕ) × ℕ
  | .ax x y _, K | .ident x y _, K =>
    if x ∈ K ∨ y ∈ K then (fun _ => 0,0) else (fun z => if z = x ∨ z = y then 1 else 0,1)
  | .star, _ => (fun _ => 0,0)
  | .mark x t, K => ev s e t (insert x K)
  | .wk _ _ t, K => ev s e t K
  | .un r x t, K => (unL s r x t.concl (ev s e t (pull K r x)).1,(ev s e t (pull K r x)).2)
  | .mix p q, K => (fun z => (ev s e p K).1 z + (ev s e q K).1 z,(ev s e p K).2 + (ev s e q K).2)
  | .and x p q, K =>
    let a := ev s e p (force K (0::x) (x ∈ K ∨ e ∧ (ev s e q (force K (1::x) (x ∈ K))).1 (1::x) = 0))
    let b := ev s e q (force K (1::x) (x ∈ K ∨ e ∧ (ev s e p (force K (0::x) (x ∈ K))).1 (0::x) = 0))
    (andL x a.1 b.1,a.2 + b.2)

lemma ev_absent (h : t.WF) (n : t.concl z = none) : (ev s e t K).1 z = 0 := by
  induction t generalizing K z with
  | ax x y k | ident x y A =>
    simp only [FPT.concl,axOp] at n
    split_ifs at n
    simp only [ev]; split <;> simp_all
  | star => rfl
  | mark x t ih => exact ih h.1 n
  | wk x A t ih =>
    refine ih h.1 ?_
    by_cases k : z = x
    · exact k ▸ h.2
    · simpa [FPT.concl,addRoot,k] using n
  | mix p q ip iq =>
    simp only [FPT.concl,mixOp,Option.or_eq_none_iff] at n
    simp [ev,ip h.1 n.1,iq h.2.1 n.2]
  | un r x t ih =>
    have nx : z ≠ x := by rintro rfl; exact h.2.1 (by simpa [FPT.concl,unOp] using n)
    simp only [ev,unL,nx,ite_false]
    split_ifs with i j
    · rfl
    · exact (j.2.2.2 (by simpa [FPT.concl,unOp,nx,i] using n)).elim
    · exact ih h.1 (by simpa [FPT.concl,unOp,nx,i] using n)
  | and x p q ip iq =>
    have nx : z ≠ x := by
      rintro rfl; exact andSeq_live h.2.2.1 h.2.2.2.1 (by simpa [FPT.concl,andOp] using n)
    simp only [ev,andL,nx,ite_false]
    split_ifs with i
    · rfl
    · push Not at i
      have n : p.concl z = none ∧ q.concl z = none := by
        simpa [FPT.concl,andOp,nx,i] using n
      rw [ip h.1 n.1,iq h.2.1 n.2]

/-- Only marks on roots matter. -/
lemma ev_congr (h : t.WF) (i : ∀ z, t.concl z ≠ none → (z ∈ S ↔ z ∈ T)) : ev s e t S = ev s e t T := by
  induction t generalizing S T with
  | ax x y k | ident x y A =>
    have a := i x (by simp [FPT.concl,axOp])
    have b := i y (by simp only [FPT.concl,axOp]; split_ifs <;> simp)
    simp only [ev,a,b]
  | star => rfl
  | mark x t ih => exact ih h.1 fun z n => by simp [i z n]
  | wk x A t ih =>
    refine ih h.1 fun z n => i z ?_
    simp only [FPT.concl,addRoot]; split_ifs <;> simp [n]
  | mix p q ip iq =>
    simp only [ev]
    rw [ip h.1 fun z n => i z (by simp [FPT.concl,mixOp,n]),
      iq h.2.1 fun z n => i z (by simp [FPT.concl,mixOp,n])]
  | un r x t ih =>
    have hx := i x (by simpa [FPT.concl,unOp] using h.2.1)
    have k : ev s e t (pull S r x) = ev s e t (pull T r x) := ih h.1 fun z n => by
      rw [mem_pull,mem_pull]
      split_ifs with j
      · exact hx
      · have nx : z ≠ x := by rintro rfl; exact n h.2.2
        exact i z (by simpa [FPT.concl,unOp,nx,j] using n)
    simp only [ev,k]
  | and x p q ip iq =>
    have hx := i x (by simpa [FPT.concl,andOp] using andSeq_live h.2.2.1 h.2.2.2.1)
    have side {z} (n : p.concl z ≠ none ∨ q.concl z ≠ none) (n₀ : z ≠ 0::x) (n₁ : z ≠ 1::x) :
        z ∈ S ↔ z ∈ T := by
      have nx : z ≠ x := by rintro rfl; exact n.elim (· h.2.2.2.2.1) (· h.2.2.2.2.2.1)
      refine i z ?_
      simp only [FPT.concl,andOp,nx,n₀,n₁,ite_false,ne_eq,Option.or_eq_none_iff,not_and_or]
      exact n
    have d := h.2.2.2.2.2.2
    have kp {D E : Prop} (de : D ↔ E) :
        ev s e p (force S (0::x) D) = ev s e p (force T (0::x) E) := ip h.1 fun z n => by
      simp only [force,Set.mem_ofPred_eq]
      split_ifs with j
      · exact de
      · exact side (.inl n) j fun f => by
          subst f; exact (d (1::x)).elim n h.2.2.2.1
    have kq {D E : Prop} (de : D ↔ E) :
        ev s e q (force S (1::x) D) = ev s e q (force T (1::x) E) := iq h.2.1 fun z n => by
      simp only [force,Set.mem_ofPred_eq]
      split_ifs with j
      · exact de
      · exact side (.inr n) (fun f => by subst f; exact (d (0::x)).elim h.2.2.1 n) j
    simp only [ev]
    rw [kp hx,kq hx]
    rw [kp (or_congr hx Iff.rfl),kq (or_congr hx Iff.rfl)]

lemma ev_marks (l : List Addr) (t : FPT) (K : Set Addr) :
    ev s e (marks l t) K = ev s e t ({z | z ∈ l} ∪ K) := by
  induction l generalizing K with
  | nil => simp [marks]
  | cons x l ih =>
    simp only [marks,ev,ih]
    congr 1
    ext z
    simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,List.mem_cons]
    tauto

lemma ev_readdress {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C) (h : t.WF)
    (o : ∀ z, t.Occurs z → z ∈ C) (i : ∀ z ∈ C, (z ∈ S ↔ σ z ∈ T)) :
    (ev s e (t.readdress σ) T).2 = (ev s e t S).2 ∧
      ∀ z ∈ C, (ev s e (t.readdress σ) T).1 (σ z) = (ev s e t S).1 z := by
  induction t generalizing S T with
  | ax x y k | ident x y A =>
    have hx := o x (.inl rfl)
    have hy := o y (.inr rfl)
    simp only [ev,FPT.readdress,← i x hx,← i y hy]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    · exact ⟨rfl,fun z m => by simp only [U.eq_iff m hx,U.eq_iff m hy]⟩
  | star => exact ⟨rfl,fun _ _ => rfl⟩
  | mark x t ih =>
    have hx := o x (concl_occurs h.2)
    exact ih h.1 o fun z m => by simp only [Set.mem_insert_iff,i z m,U.eq_iff m hx]
  | wk x A t ih => exact ih h.1 (fun z m => o z (.inr m)) i
  | mix p q ip iq =>
    obtain ⟨a,b⟩ := ip h.1 (fun z m => o z (.inl m)) i
    obtain ⟨c,d⟩ := iq h.2.1 (fun z m => o z (.inr m)) i
    exact ⟨by simp only [FPT.readdress,ev,a,c],fun z m => by
      simp only [FPT.readdress,ev,b z m,d z m]⟩
  | un r x t ih =>
    have hx := o x (.inl rfl)
    have ot : ∀ z, t.Occurs z → z ∈ C := fun z m => o z (.inr m)
    obtain ⟨a,b⟩ := ih (S:=pull S r x) (T:=pull T r (σ x)) h.1 ot fun z m => by
      rw [mem_pull,mem_pull]
      have k := U.mem_inputs_iff hx m r
      by_cases j : z ∈ Inputs r x
      · rw [ite_eq_left j,ite_eq_left (k.mpr j)]; exact i x hx
      · rw [ite_eq_right j,ite_eq_right (mt k.mp j)]; exact i z m
    refine ⟨a,fun z m => ?_⟩
    have c (d) : (ev s e (t.readdress σ) (pull T r (σ x))).1 (d :: σ x) =
        (ev s e t (pull S r x)).1 (d::x) := by
      rw [← U.cons x hx d]; exact b _ (U.closed x hx d)
    have k : σ z ∈ Inputs r (σ x) ↔ z ∈ Inputs r x := U.mem_inputs_iff hx m r
    simp only [FPT.readdress,ev,unL,c,b z m,U.eq_iff m hx,k,U.concl t ot m]
  | and x p q ip iq =>
    have hx := o x (.inl rfl)
    have op : ∀ z, p.Occurs z → z ∈ C := fun z m => o z (.inr (.inl m))
    have oq : ∀ z, q.Occurs z → z ∈ C := fun z m => o z (.inr (.inr m))
    have f (d : ℕ) {D E : Prop} (j : D ↔ E) :
        ∀ z ∈ C, z ∈ force S (d::x) D ↔ σ z ∈ force T (d::σ x) E := by
      intro z m
      simp only [force,Set.mem_ofPred_eq,← U.cons x hx,U.eq_iff m (U.closed x hx d)]
      split
      · exact j
      · exact i z m
    have a₀ := (ip h.1 op (f 0 (i x hx))).2 _ (U.closed x hx 0)
    have b₀ := (iq h.2.1 oq (f 1 (i x hx))).2 _ (U.closed x hx 1)
    rw [U.cons x hx] at a₀ b₀
    have ja : (x ∈ S ∨ e ∧ (ev s e q (force S (1::x) (x ∈ S))).1 (1::x) = 0) ↔ (σ x ∈ T ∨ e ∧
        (ev s e (q.readdress σ) (force T (1::σ x) (σ x ∈ T))).1 (1::σ x) = 0) := by
      rw [b₀,i x hx]
    have jb : (x ∈ S ∨ e ∧ (ev s e p (force S (0::x) (x ∈ S))).1 (0::x) = 0) ↔ (σ x ∈ T ∨ e ∧
        (ev s e (p.readdress σ) (force T (0::σ x) (σ x ∈ T))).1 (0::σ x) = 0) := by
      rw [a₀,i x hx]
    have a := ip h.1 op (f 0 ja)
    have b := iq h.2.1 oq (f 1 jb)
    refine ⟨by simp only [FPT.readdress,ev,a.1,b.1],fun z m => ?_⟩
    have a₁ := a.2 _ (U.closed x hx 0)
    have b₁ := b.2 _ (U.closed x hx 1)
    rw [U.cons x hx] at a₁ b₁
    have i₀ : σ z = 0::σ x ↔ z = 0::x := by
      rw [← U.cons x hx]; exact U.eq_iff m (U.closed x hx 0)
    have i₁ : σ z = 1::σ x ↔ z = 1::x := by
      rw [← U.cons x hx]; exact U.eq_iff m (U.closed x hx 1)
    simp only [FPT.readdress,ev,andL,a.2 z m,b.2 z m,a₁,b₁,U.eq_iff m hx,i₀,i₁]

lemma ev_rule {n} (h : Ruled n p q) (g : FGood p) (hs : s → n ≠ .O1) (he : n = .M1 → e)
    (K : Set Addr) : ev s e p K = ev s e q K := by
  have g' := LRed.good (LRed.single h.rule g) g
  have cc := (LRed.single h.rule g).structural.2
  cases h with
  | @o2 x A p d c b =>
    have hp := g.un.wk
    obtain ⟨so,ec⟩ := only_copy b g
    have hc : c::x ∈ Inputs .ctr x := by
      rcases b with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [Inputs,URule.digits]
    have oc := o2_occurs b g
    obtain ⟨k₁,k₂⟩ := ev_readdress (s:=s) (e:=e) (S:={z | dropCopy x c z ∈ K}) (T:=K)
      (uni_drop x c) hp.1 oc (fun z _ => Iff.rfl)
    have k : ev s e p (pull K .ctr x) = ev s e p {z | dropCopy x c z ∈ K} := by
      refine ev_congr hp.1 fun z m => ?_
      rw [mem_pull]
      change _ ↔ dropCopy x c z ∈ K
      by_cases s : x <:+ z
      · obtain rfl := so.only z m s
        rw [ite_eq_left hc,show dropCopy x c (c::x) = x from drop_append x c []]
      · have i : z ∉ Inputs .ctr x := by
          intro i
          obtain ⟨d,_,rfl⟩ := mem_inputs.mp i
          exact s (List.suffix_cons d x)
        rw [ite_eq_right i,drop_out s]
    simp only [ev,k]
    refine Prod.ext (funext fun z => ?_) k₁.symm
    by_cases n : (p.readdress (dropCopy x c)).concl z = none
    · refine Eq.trans ?_ (ev_absent g'.1 n).symm
      have := ev_absent (s:=s) (e:=e) (K:=K) g.1 (cc.symm ▸ n)
      simpa only [ev,k] using this
    have dz : (ev s e p {z | dropCopy x c z ∈ K}).1 (d::x) = 0 := ev_absent hp.1 g.un.1.2
    by_cases e₁ : z = x
    · subst e₁
      have := k₂ (c::z) (oc _ (concl_occurs so.main))
      rw [show dropCopy z c (c::z) = z from drop_append z c []] at this
      rw [this]
      rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [unL,URule.digits,dz]
    · rw [← cc] at n
      have i : z ∉ Inputs .ctr x := by
        intro i; simp [FPT.concl,unOp,e₁,i] at n
      have m : p.concl z ≠ none := by
        intro a
        have : z ≠ d::x := by
          rintro rfl; exact i (by rcases b with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [Inputs,URule.digits])
        simp [FPT.concl,unOp,addRoot,e₁,i,this,a] at n
      have sx : ¬ x <:+ z := fun f => i (so.only z m f ▸ hc)
      have := k₂ z (oc _ (concl_occurs m))
      rw [drop_out sx] at this
      simp [unL,e₁,i,this]
  | ww | wmixL | wmixR | wandL | wandR => rfl
  | wun =>
    have : ¬ s := fun k => hs k rfl
    simp only [ev]
    refine Prod.ext (funext fun z => ?_) rfl
    simp [unL,this]
  | @o4 x A B p q =>
    have hp := g.and.1.wk
    have hq := g.and.2.wk
    have p0 : p.concl (0::x) = none := g.and.1.1.2
    have q1 : q.concl (1::x) = none := g.and.2.1.2
    have p1 : p.concl (1::x) = none := by
      have := (g.1.2.2.2.2.2.2 (1::x)).resolve_right (by simp [FPT.concl,addRoot])
      simpa [FPT.concl,addRoot] using this
    have q0 : q.concl (0::x) = none := by
      have := (g.1.2.2.2.2.2.2 (0::x)).resolve_left (by simp [FPT.concl,addRoot])
      simpa [FPT.concl,addRoot] using this
    have px : p.concl x = none := by
      simpa [FPT.concl,addRoot] using g.1.2.2.2.2.1
    have qx : q.concl x = none := by
      simpa [FPT.concl,addRoot] using g.1.2.2.2.2.2.1
    have a (D) : ev s e p (force K (0::x) D) = ev s e p K := ev_congr hp.1 fun z m => by
      have : z ≠ 0::x := by rintro rfl; exact m p0
      simp [force,this]
    have b (D) : ev s e q (force K (1::x) D) = ev s e q K := ev_congr hq.1 fun z m => by
      have : z ≠ 1::x := by rintro rfl; exact m q1
      simp [force,this]
    simp only [ev,a,b]
    refine Prod.ext (funext fun z => ?_) rfl
    simp only [andL,ev_absent hp.1 p0,ev_absent hq.1 q1]
    split_ifs with i j
    · rw [i,ev_absent hp.1 px,ev_absent hq.1 qx]
    · rcases j with rfl|rfl
      · rw [ev_absent hp.1 p0,ev_absent hq.1 q0]
      · rw [ev_absent hp.1 p1,ev_absent hq.1 q1]
    · rfl
  | @o3a x A p | @o3b x A p | @o3c x A B p | @o3d x A B p =>
    have hp := g.un.wk
    have w := g.un.1.2
    have px : p.concl x = none := by simpa [FPT.concl,addRoot] using g.1.2.2
    first
    | have c : ev s e p (pull K .or₂ x) = ev s e p (pull K (.or₁ A) x) := ev_congr hp.1 fun z m => by
        have : z ≠ 0::x := by rintro rfl; exact m w
        simp [mem_pull,Inputs,URule.digits,this]
      refine Prod.ext (funext fun z => ?_) (by simp only [ev,c])
      simp only [ev,unL,c]
      by_cases n : z = 0::x
      · subst n; simp [Inputs,URule.digits,ev_absent hp.1 w,w]
      · simp [Inputs,URule.digits,ev_absent hp.1 w,n,FPT.concl,addRoot]
    | have c : ev s e p (pull K .or₂ x) = ev s e p (pull K (.or₀ A) x) := ev_congr hp.1 fun z m => by
        have : z ≠ 1::x := by rintro rfl; exact m w
        simp [mem_pull,Inputs,URule.digits,this]
      refine Prod.ext (funext fun z => ?_) (by simp only [ev,c])
      simp only [ev,unL,c]
      by_cases n : z = 1::x
      · subst n; simp [Inputs,URule.digits,ev_absent hp.1 w,w]
      · simp [Inputs,URule.digits,ev_absent hp.1 w,n,FPT.concl,addRoot]
    | have c : ev s e p (pull K (.or₀ B) x) = ev s e p K := ev_congr hp.1 fun z m => by
        have : z ≠ 0::x := by rintro rfl; exact m w
        simp [mem_pull,Inputs,URule.digits,this]
      refine Prod.ext (funext fun z => ?_) (by simp only [ev,c])
      simp only [ev,unL,c]
      by_cases n : z = 0::x
      · subst n; simp [Inputs,URule.digits,ev_absent hp.1 w]
      · by_cases n' : z = x
        · subst n'; simp [URule.digits,ev_absent hp.1 w,ev_absent hp.1 px]
        · simp [Inputs,URule.digits,ev_absent hp.1 w,n,n']
    | have c : ev s e p (pull K (.or₁ A) x) = ev s e p K := ev_congr hp.1 fun z m => by
        have : z ≠ 1::x := by rintro rfl; exact m w
        simp [mem_pull,Inputs,URule.digits,this]
      refine Prod.ext (funext fun z => ?_) (by simp only [ev,c])
      simp only [ev,unL,c]
      by_cases n : z = 1::x
      · subst n; simp [Inputs,URule.digits,ev_absent hp.1 w]
      · by_cases n' : z = x
        · subst n'; simp [URule.digits,ev_absent hp.1 w,ev_absent hp.1 px]
        · simp [Inputs,URule.digits,ev_absent hp.1 w,n,n']
  | @m2un x r p =>
    have k : ev s e p (pull (insert x K) r x) = ev s e p ({z | z ∈ Inputs r x} ∪ pull K r x) :=
      ev_congr g.mark.un.1 fun z m => by
        have : z ≠ x := by rintro rfl; exact m g.mark.1.2.2
        by_cases j : z ∈ Inputs r x
        · rw [mem_pull,ite_eq_left j]
          exact iff_of_true (.inl rfl) (.inl j)
        · rw [mem_pull,ite_eq_right j]
          change (z = x ∨ z ∈ K) ↔ (z ∈ Inputs r x ∨ z ∈ pull K r x)
          rw [mem_pull,ite_eq_right j]
          simp only [this,j,false_or]
    simp only [ev,ev_marks,marks_concl,k]
  | @m2side x y r p n =>
    have k : ev s e p (pull (insert y K) r x) = ev s e p (insert y (pull K r x)) :=
      ev_congr g.mark.un.1 fun z m => by
        have i : y ∉ Inputs r x := by
          intro i; exact g.1.2 (by simp [FPT.concl,unOp,n,i])
        by_cases j : z ∈ Inputs r x
        · have : z ≠ y := by rintro rfl; exact i j
          simp [mem_pull,j,this,n.symm]
        · simp [mem_pull,j]
    simp only [ev,k]; rfl
  | m2wk => rfl
  | @m2and x p q =>
    have h := g.mark.and
    have w := g.mark.1.2.2.2.2
    have a (D E : Prop) (d : D) : ev s e p (force (insert x K) (0::x) D) =
        ev s e p (insert (0::x) (force K (0::x) E)) := ev_congr h.1.1 fun z m => by
      have : z ≠ x := by rintro rfl; exact m w.1
      by_cases j : z = 0::x <;> simp [force,j,this,d]
    have b (D E : Prop) (d : D) : ev s e q (force (insert x K) (1::x) D) =
        ev s e q (insert (1::x) (force K (1::x) E)) := ev_congr h.2.1 fun z m => by
      have : z ≠ x := by rintro rfl; exact m w.2.1
      by_cases j : z = 1::x <;> simp [force,j,this,d]
    simp only [ev]
    rw [a _ (x ∈ K ∨ e ∧ (ev s e q (insert (1::x) (force K (1::x) (x ∈ K)))).1 (1::x) = 0)
        (.inl (.inl rfl)),
      b _ (x ∈ K ∨ e ∧ (ev s e p (insert (0::x) (force K (0::x) (x ∈ K)))).1 (0::x) = 0)
        (.inl (.inl rfl))]
  | @m2mixL y p q a =>
    have : ev s e q (insert y K) = ev s e q K := ev_congr g.mark.mix.2.1 fun z m => by
      have : z ≠ y := by rintro rfl; exact (g.mark.1.2.2 z).elim a m
      simp [this]
    simp only [ev,this]
  | @m2mixR y p q a =>
    have : ev s e p (insert y K) = ev s e p K := ev_congr g.mark.mix.1.1 fun z m => by
      have : z ≠ y := by rintro rfl; exact (g.mark.1.2.2 z).elim m a
      simp [this]
    simp only [ev,this]
  | @m2andL x y p q a n =>
    have w := g.mark.1.2.2
    have nx : x ≠ y := by rintro rfl; exact a w.2.2.1
    have ix : x ∈ insert y K ↔ x ∈ K := by simp [nx]
    have k (D) : ev s e q (force (insert y K) (1::x) D) = ev s e q (force K (1::x) D) :=
      ev_congr g.mark.and.2.1 fun z m => by
        have : z ≠ y := by rintro rfl; exact (w.2.2.2.2 z).elim a m
        simp [force,this]
    have j (D) : force (insert y K) (0::x) D = insert y (force K (0::x) D) := by
      ext z
      by_cases i : z = 0::x
      · simp [force,i,n.symm]
      · simp [force,i]
    simp only [ev,ix,k,j]
  | @m2andR x y p q a n =>
    have w := g.mark.1.2.2
    have nx : x ≠ y := by rintro rfl; exact a w.2.2.2.1
    have ix : x ∈ insert y K ↔ x ∈ K := by simp [nx]
    have k (D) : ev s e p (force (insert y K) (0::x) D) = ev s e p (force K (0::x) D) :=
      ev_congr g.mark.and.1.1 fun z m => by
        have : z ≠ y := by rintro rfl; exact (w.2.2.2.2 z).elim m a
        simp [force,this]
    have j (D) : force (insert y K) (1::x) D = insert y (force K (1::x) D) := by
      ext z
      by_cases i : z = 1::x
      · simp [force,i,n.symm]
      · simp [force,i]
    simp only [ev,ix,k,j]
  | m2comm => simp only [ev,Set.insert_comm]
  | m2idem => simp only [ev,Set.insert_idem]
  | @m3 x A p =>
    refine ev_congr g.mark.wk.1 fun z m => ?_
    have : z ≠ x := by rintro rfl; exact m g.mark.1.2
    simp [this]
  | m5L | m5R => simp [ev]
  | @m1R x A p q =>
    obtain rfl : e = True := eq_true (he rfl)
    have p0 : p.concl (0::x) = none := g.and.1.1.2
    have hp := g.and.1.wk
    have a (D) : ev s True p (force K (0::x) D) = ev s True p K := ev_congr hp.1 fun z m => by
      have : z ≠ 0::x := by rintro rfl; exact m p0
      simp [force,this]
    have b (E) : insert (1::x) (force K (1::x) E) = force K (1::x) True := by
      ext z; by_cases i : z = 1::x <;> simp [force,i]
    simp only [ev,a,b,ev_absent hp.1 p0,and_self,or_true]
  | @m1L x A p q =>
    obtain rfl : e = True := eq_true (he rfl)
    have q1 : q.concl (1::x) = none := g.and.2.1.2
    have hq := g.and.2.wk
    have a (D) : ev s True q (force K (1::x) D) = ev s True q K := ev_congr hq.1 fun z m => by
      have : z ≠ 1::x := by rintro rfl; exact m q1
      simp [force,this]
    have b (E) : insert (0::x) (force K (0::x) E) = force K (0::x) True := by
      ext z; by_cases i : z = 0::x <;> simp [force,i]
    simp only [ev,a,b,ev_absent hq.1 q1,and_self,or_true]
  | m4 b | m4id b => rcases b with rfl|rfl <;> simp [ev,axPad,idPad]

lemma ev_plug (C : Full.Context) (c : p.concl = q.concl) (i : ev s e p = ev s e q) :
    ev s e (C.plug p) = ev s e (C.plug q) := by
  have k : ∀ C : Full.Context, (C.plug p).concl = (C.plug q).concl := fun C => plug_concl C c
  funext K
  induction C generalizing K with
  | hole => exact congrFun i K
  | wk x A C ih | mark x C ih => exact ih _
  | un r x C ih => simp only [Full.Context.plug,ev,ih,k C]
  | andL x C t ih | andR x t C ih => simp only [Full.Context.plug,ev,ih]
  | mixL C t ih | mixR t C ih => simp only [Full.Context.plug,ev,ih]

lemma ev_restore (Γ : ASeq) (l : List Addr) (t : FPT) :
    ev s e (Full.restore Γ l t) = ev s e t := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => rw [Full.restore,ih]; rfl

/-! ## The value for M2 -/

/-- The roots that are not weakened, the number of axioms and the number of live rules. -/
structure Val where
  live : Addr → Prop
  ax : ℕ
  rules : ℕ

namespace Val

@[ext] lemma ext' {a b : Val} (h : ∀ z, a.live z ↔ b.live z) (i : a.ax = b.ax)
    (j : a.rules = b.rules) : a = b := by
  obtain ⟨u,v,w⟩ := a
  obtain ⟨u',v',w'⟩ := b
  obtain rfl : u = u' := funext fun z => propext (h z)
  simp_all

def zero : Val := ⟨fun _ => False,0,0⟩

/-- A mark at z. -/
def kill (z : Addr) (v : Val) : Val := if v.live z ∧ v.ax = 1 ∧ v.rules = 0 then zero else v

def add (v w : Val) : Val := ⟨fun z => v.live z ∨ w.live z,v.ax + w.ax,v.rules + w.rules⟩

/-- An ∨ or a contraction. -/
def un (r : URule) (x : Addr) (v : Val) : Val :=
  ⟨fun z => if z = x then ∃ d ∈ r.digits, v.live (d::x) else z ∉ Inputs r x ∧ v.live z,v.ax,
    v.rules + if (if r = .ctr then ∀ d ∈ r.digits, v.live (d::x) else ∃ d ∈ r.digits, v.live (d::x))
      then 1 else 0⟩

/-- An ∧. A weakened input marks the other one. -/
def and (x : Addr) (v w : Val) : Val :=
  let a := if w.live (1::x) then v else kill (0::x) v
  let b := if v.live (0::x) then w else kill (1::x) w
  ⟨fun z => if z = x then a.live (0::x) ∨ b.live (1::x) else
      z ≠ 0::x ∧ z ≠ 1::x ∧ (a.live z ∨ b.live z),
    a.ax + b.ax,a.rules + b.rules + if a.live (0::x) ∨ b.live (1::x) then 1 else 0⟩

lemma kill_kill (z : Addr) (v : Val) : kill z (kill z v) = kill z v := by
  unfold kill; split_ifs <;> simp_all [zero]

lemma kill_off {z : Addr} {v : Val} (h : ¬ v.live z) : kill z v = v := by simp [kill,h]

end Val

def val : FPT → Val
  | .ax x y _ | .ident x y _ => ⟨fun z => z = x ∨ z = y,1,0⟩
  | .star => .zero
  | .mark z t => (val t).kill z
  | .wk _ _ t => val t
  | .un r x t => (val t).un r x
  | .mix p q => (val p).add (val q)
  | .and x p q => (val p).and x (val q)

lemma Val.kill_live {z y : Addr} {v : Val} (h : (v.kill z).live y) : v.live y := by
  unfold Val.kill at h; split_ifs at h <;> simp_all [Val.zero]

lemma val_absent (h : t.WF) (n : t.concl z = none) : ¬ (val t).live z := by
  induction t generalizing z with
  | ax x y k | ident x y A =>
    simp only [FPT.concl,axOp] at n
    split_ifs at n
    simp_all [val]
  | star => exact fun h => h
  | mark x t ih => exact fun k => ih h.1 n (Val.kill_live k)
  | wk x A t ih =>
    refine ih h.1 ?_
    by_cases k : z = x
    · exact k ▸ h.2
    · simpa [FPT.concl,addRoot,k] using n
  | mix p q ip iq =>
    simp only [FPT.concl,mixOp,Option.or_eq_none_iff] at n
    simp [val,Val.add,ip h.1 n.1,iq h.2.1 n.2]
  | un r x t ih =>
    have nx : z ≠ x := by rintro rfl; exact h.2.1 (by simpa [FPT.concl,unOp] using n)
    simp only [val,Val.un,nx,ite_false,not_and]
    exact fun i => ih h.1 (by simpa [FPT.concl,unOp,nx,i] using n)
  | and x p q ip iq =>
    have nx : z ≠ x := by
      rintro rfl; exact andSeq_live h.2.2.1 h.2.2.2.1 (by simpa [FPT.concl,andOp] using n)
    simp only [val,Val.and,nx,ite_false]
    rintro ⟨i,j,k⟩
    have n : p.concl z = none ∧ q.concl z = none := by simpa [FPT.concl,andOp,nx,i,j] using n
    rcases k with k|k
    · refine ip h.1 n.1 ?_
      split_ifs at k
      exacts [k,Val.kill_live k]
    · refine iq h.2.1 n.2 ?_
      split_ifs at k
      exacts [k,Val.kill_live k]

/-- Equality of values up to an address map. -/
structure Val.Moved (σ : Addr → Addr) (C : Set Addr) (v w : Val) : Prop where
  live : ∀ z ∈ C, (w.live (σ z) ↔ v.live z)
  ax : w.ax = v.ax
  rules : w.rules = v.rules

lemma Val.Moved.kill {σ : Addr → Addr} {C : Set Addr} {v w : Val} (m : v.Moved σ C w) (h : z ∈ C) :
    (v.kill z).Moved σ C (w.kill (σ z)) := by
  unfold Val.kill
  rw [m.live z h,m.ax,m.rules]
  split
  · exact ⟨fun _ _ => Iff.rfl,rfl,rfl⟩
  · exact m

lemma val_readdress {σ : Addr → Addr} {C : Set Addr} (U : Uni σ C) (h : t.WF)
    (o : ∀ z, t.Occurs z → z ∈ C) : (val t).Moved σ C (val (t.readdress σ)) := by
  induction t with
  | ax x y k | ident x y A =>
    have hx := o x (.inl rfl)
    have hy := o y (.inr rfl)
    exact ⟨fun z m => by simp only [val,FPT.readdress,U.eq_iff m hx,U.eq_iff m hy],rfl,rfl⟩
  | star => exact ⟨fun _ _ => Iff.rfl,rfl,rfl⟩
  | mark x t ih => exact (ih h.1 o).kill (o x (concl_occurs h.2))
  | wk x A t ih => exact ih h.1 fun z m => o z (.inr m)
  | mix p q ip iq =>
    have a := ip h.1 fun z m => o z (.inl m)
    have b := iq h.2.1 fun z m => o z (.inr m)
    exact ⟨fun z m => or_congr (a.live z m) (b.live z m),congrArg₂ _ a.ax b.ax,
      congrArg₂ _ a.rules b.rules⟩
  | un r x t ih =>
    have hx := o x (.inl rfl)
    have a := ih h.1 fun z m => o z (.inr m)
    have c (d) : (val (t.readdress σ)).live (d :: σ x) ↔ (val t).live (d::x) := by
      rw [← U.cons x hx d]; exact a.live _ (U.closed x hx d)
    refine ⟨fun z m => ?_,a.ax,?_⟩
    · have k : σ z ∈ Inputs r (σ x) ↔ z ∈ Inputs r x := U.mem_inputs_iff hx m r
      simp only [FPT.readdress,val,Val.un,c,a.live z m,U.eq_iff m hx,k]
    · simp only [FPT.readdress,val,Val.un,c,a.rules]
  | and x p q ip iq =>
    have hx := o x (.inl rfl)
    have a := ip h.1 fun z m => o z (.inr (.inl m))
    have b := iq h.2.1 fun z m => o z (.inr (.inr m))
    have h₀ := U.closed x hx 0
    have h₁ := U.closed x hx 1
    have a₀ := a.live _ h₀
    have b₁ := b.live _ h₁
    have ka := a.kill h₀
    have kb := b.kill h₁
    rw [U.cons x hx] at a₀ b₁ ka kb
    have a' : (if (val q).live (1::x) then val p else (val p).kill (0::x)).Moved σ C
        (if (val (q.readdress σ)).live (1::σ x) then val (p.readdress σ)
          else (val (p.readdress σ)).kill (0::σ x)) := by
      rw [b₁]; split
      · exact a
      · exact ka
    have b' : (if (val p).live (0::x) then val q else (val q).kill (1::x)).Moved σ C
        (if (val (p.readdress σ)).live (0::σ x) then val (q.readdress σ)
          else (val (q.readdress σ)).kill (1::σ x)) := by
      rw [a₀]; split
      · exact b
      · exact kb
    have a₂ := a'.live _ h₀
    have b₂ := b'.live _ h₁
    rw [U.cons x hx] at a₂ b₂
    refine ⟨fun z m => ?_,congrArg₂ (· + ·) a'.ax b'.ax,?_⟩
    · have i₀ : σ z = 0::σ x ↔ z = 0::x := by
        rw [← U.cons x hx]; exact U.eq_iff m h₀
      have i₁ : σ z = 1::σ x ↔ z = 1::x := by
        rw [← U.cons x hx]; exact U.eq_iff m h₁
      simp only [FPT.readdress,val,Val.and,a₂,b₂,a'.live z m,b'.live z m,U.eq_iff m hx,i₀,i₁,ne_eq]
    · simp only [FPT.readdress,val,Val.and,a₂,b₂,a'.rules,b'.rules]

lemma val_rule {n} (h : Ruled n p q) (g : FGood p) (o : n ≠ .M2) : val p = val q := by
  have g' := LRed.good (LRed.single h.rule g) g
  have cc := (LRed.single h.rule g).structural.2
  cases h with
  | @o2 x A p d c b =>
    have hp := g.un.wk
    obtain ⟨so,ec⟩ := only_copy b g
    have hc : c::x ∈ Inputs .ctr x := by
      rcases b with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [Inputs,URule.digits]
    have oc := o2_occurs b g
    have k := val_readdress (uni_drop x c) hp.1 oc
    have dz : ¬ (val p).live (d::x) := val_absent hp.1 g.un.1.2
    refine Val.ext' (fun z => ?_) k.ax.symm ?_
    · by_cases n : (p.readdress (dropCopy x c)).concl z = none
      · exact iff_of_false (val_absent g.1 (cc.symm ▸ n)) (val_absent g'.1 n)
      by_cases e₁ : z = x
      · subst e₁
        have := k.live (c::z) (oc _ (concl_occurs so.main))
        rw [show dropCopy z c (c::z) = z from drop_append z c []] at this
        rw [this]
        rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [val,Val.un,URule.digits,dz]
      · rw [← cc] at n
        have i : z ∉ Inputs .ctr x := by
          intro i; simp [FPT.concl,unOp,e₁,i] at n
        have m : p.concl z ≠ none := by
          intro a
          have : z ≠ d::x := by
            rintro rfl; exact i (by rcases b with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [Inputs,URule.digits])
          simp [FPT.concl,unOp,addRoot,e₁,i,this,a] at n
        have sx : ¬ x <:+ z := fun f => i (so.only z m f ▸ hc)
        have := k.live z (oc _ (concl_occurs m))
        rw [drop_out sx] at this
        rw [this]
        simp only [val,Val.un,e₁,ite_false]
        exact and_iff_right i
    · rw [k.rules]
      rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [val,Val.un,URule.digits,dz]
  | ww | wmixL | wmixR | wandL | wandR | wun => rfl
  | @o4 x A B p q =>
    have hp := g.and.1.wk
    have hq := g.and.2.wk
    have p0 := val_absent hp.1 g.and.1.1.2
    have q1 := val_absent hq.1 g.and.2.1.2
    have p1 : ¬ (val p).live (1::x) := val_absent hp.1 (by
      have := (g.1.2.2.2.2.2.2 (1::x)).resolve_right (by simp [FPT.concl,addRoot])
      simpa [FPT.concl,addRoot] using this)
    have q0 : ¬ (val q).live (0::x) := val_absent hq.1 (by
      have := (g.1.2.2.2.2.2.2 (0::x)).resolve_left (by simp [FPT.concl,addRoot])
      simpa [FPT.concl,addRoot] using this)
    have px : ¬ (val p).live x := val_absent hp.1 (by
      simpa [FPT.concl,addRoot] using g.1.2.2.2.2.1)
    have qx : ¬ (val q).live x := val_absent hq.1 (by
      simpa [FPT.concl,addRoot] using g.1.2.2.2.2.2.1)
    refine Val.ext' (fun z => ?_) ?_ ?_
    · simp only [val,Val.and,Val.add,p0,q1,Val.kill_off p0,Val.kill_off q1,ite_false,or_self]
      split_ifs with i
      · simp [i,px,qx]
      · constructor
        · exact fun h => h.2.2
        · refine fun h => ⟨?_,?_,h⟩ <;> rintro rfl <;> simp_all
    · simp only [val,Val.and,Val.add,p0,q1,Val.kill_off p0,Val.kill_off q1,ite_false]
    · simp only [val,Val.and,Val.add,p0,q1,Val.kill_off p0,Val.kill_off q1,ite_false,or_self,add_zero]
  | @o3a x A p | @o3b x A p | @o3c x A B p | @o3d x A B p =>
    have hp := g.un.wk
    have w := val_absent hp.1 g.un.1.2
    have px : ¬ (val p).live x := val_absent hp.1 (by simpa [FPT.concl,addRoot] using g.1.2.2)
    refine Val.ext' (fun z => ?_) rfl (by simp [val,Val.un,URule.digits,w])
    simp only [val,Val.un,URule.digits,Inputs]
    by_cases n' : z = x
    · subst n'; simp [w,px]
    · by_cases n : z = 0::x
      · subst n; simp [w]
      · by_cases n₁ : z = 1::x
        · subst n₁; simp [w]
        · simp [n,n₁,n']
  | m2un | m2side | m2wk | m2and | m2mixL | m2mixR | m2andL | m2andR | m2comm | m2idem =>
    exact (o rfl).elim
  | @m3 x A p => exact Val.kill_off (v := val (.wk x A p)) (val_absent (t := p) g.mark.wk.1 g.mark.1.2)
  | m5L | m5R => refine Val.ext' (fun z => ?_) ?_ ?_ <;> simp [val,Val.add,Val.zero]
  | @m1R x A p q =>
    have p0 := val_absent g.and.1.wk.1 g.and.1.1.2
    simp only [val,Val.and,p0,ite_false,Val.kill_off p0,ite_self,Val.kill_kill]
  | @m1L x A p q =>
    have q1 := val_absent g.and.2.wk.1 g.and.2.1.2
    simp only [val,Val.and,q1,ite_false,Val.kill_off q1,ite_self,Val.kill_kill]
  | m4 b | m4id b => rcases b with rfl|rfl <;> simp [val,axPad,idPad,Val.kill]

lemma val_plug (C : Full.Context) (h : val p = val q) : val (C.plug p) = val (C.plug q) := by
  induction C with
  | hole => exact h
  | _ => simp_all [Full.Context.plug,val]

lemma val_restore (Γ : ASeq) (l : List Addr) (t : FPT) : val (Full.restore Γ l t) = val t := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => rw [Full.restore,ih]; rfl

/-! ## The examples -/

/-- The atom a. -/
abbrev pa : Formula := .lit 0 false

/-- A contraction of a weakened formula. -/
def exO2 : WPT := .un .ctr [0] (.wk [2,0] pa (.ax [3,0] [1] 0))

/-- A weakened input of one ∨ above another ∨. -/
def exO1 : WPT := .un .or₂ [0] (.un (.or₀ pa) [1] (.wk [0,0] pa (.ax [1,0] [0,1] 0)))

def exO3 : WPT := .un (.or₀ pa) [0] (.wk [0,0] pa (.ax [1] [2] 0))

def exO4 : WPT := .and [0] (.wk [0,0] pa (.ax [1] [2] 0)) (.wk [1,0] pa (.ax [3] [4] 0))

/-- One weakened input of ∧ over an axiom. -/
def exM : WPT := .and [0] (.wk [0,0] pa (.ax [1] [2] 0)) (.ax [1,0] [3] 0)

/-- One weakened input of ∧ over an ∨. -/
def exM2 : WPT := .and [0] (.wk [0,0] pa (.ax [1] [2] 0)) (.un (.or₀ pa) [1,0] (.ax [0,1,0] [3] 0))

/-- Roots with one digit are incomparable. -/
lemma good_of (t : WPT) (w : t.WF) (h : ∀ z : Addr, z.length ≠ 1 → t.concl z = none) : WGood t := by
  refine ⟨w,fun y z m n s => s.eq_of_length ?_⟩
  rw [not_not.mp (mt (h y) m),not_not.mp (mt (h z) n)]

macro "good_example" : tactic => `(tactic| (
  refine good_of _ ?_ fun z hz => ?_
  · simp [exO1,exO2,exO3,exO4,exM,exM2,WPT.WF,WPT.concl,axOp,addRoot,unOp,andOp,URule.seq,andSeq,andV,
      URule.digits,Disj]
    try first
      | rfl
      | grind
  · have n (i : ℕ) : z ≠ [i] := fun e => hz (by rw [e]; rfl)
    simp only [exO1,exO2,exO3,exO4,exM,exM2,WPT.concl,axOp,addRoot,unOp,andOp,URule.digits,n,ite_false,
      List.map]
    split_ifs <;> simp_all))

lemma good_O1 : WGood exO1 := by good_example
lemma good_O2 : WGood exO2 := by good_example
lemma good_O3 : WGood exO3 := by good_example
lemma good_O4 : WGood exO4 := by good_example
lemma good_M : WGood exM := by good_example
lemma good_M2 : WGood exM2 := by good_example

macro "core" : tactic => `(tactic| (
  simp [exO1,exO2,exO3,exO4,exM,exM2,ofW,ofM,Marked.embed,excCore,Full.ε,Full.excise,Full.prune,
    Full.Part.rebuild,Full.Part.unary,Full.Part.join,Full.Part.pair,Full.Part.rise,Full.Part.concl,
    Full.Part.proof,pull,force,Inputs,URule.digits,FPT.concl,axOp,unOp,addRoot,URule.fseq]))

lemma core_O1 : excCore (ofW exO1) = .un (.or₁ pa) [0] (.un (.or₀ pa) [1] (.ax [1,0] [0,1] 0)) := by
  core
lemma core_O2 : ∃ x y, excCore (ofW exO2) = .ax x y 0 := by core; exact ⟨_,_,rfl⟩
lemma core_O3 : excCore (ofW exO3) = .ax [1] [2] 0 := by core
lemma core_O4 : excCore (ofW exO4) = .mix (.ax [1] [2] 0) (.ax [3] [4] 0) := by core
lemma core_M : excCore (ofW exM) = .ax [1] [2] 0 := by core
lemma core_M2 : excCore (ofW exM2) = .ax [1] [2] 0 := by core

/-! ## The verdicts -/

lemma by_count (w : WPT) (h : WGood w) (k : Weights) (f : ∀ n, n ≠ m → Fits k n)
    (d : count k (ofW w) ≠ count k (excCore (ofW w))) : Qc1Weak m :=
  ⟨w,h,fun e => d ((invariant (count k) (fun o r _ => count_rule k f r o)
    (fun C _ => count_plug k C) e).trans (count_gc k _))⟩

lemma by_ev (w : WPT) (h : WGood w) (s e : Prop) (hs : m ≠ .O1 → ¬ s) (he : m ≠ .M1 → e)
    (d : ev s e (ofW w) ∅ ≠ ev s e (excCore (ofW w)) ∅) : Qc1Weak m := by
  refine ⟨w,h,fun k => d ?_⟩
  have := invariant (m:=m) (ev s e) (fun {n _ _} o r g => funext fun K => ev_rule r g
    (fun k e => hs (fun f => o (e.trans f.symm)) k)
    (fun e => he fun f => o (e.trans f.symm)) K) (fun C c => ev_plug C c) k
  exact congrFun (this.trans (ev_restore _ _ _)) ∅

/-- c1 for LK*W. -/
theorem c1_weak (h : m ≠ .M3) : Qc1Weak m := by
  cases m with
  | M3 => exact (h rfl).elim
  | O2 =>
    refine by_count exO2 good_O2 ⟨1,0,0,0,0⟩ (by rintro ⟨⟩ <;> simp [Fits]) ?_
    obtain ⟨x,y,e⟩ := core_O2
    rw [e]; simp [exO2,ofW,ofM,Marked.embed,count]
  | O3 =>
    refine by_count exO3 good_O3 ⟨0,1,0,0,0⟩ (by rintro ⟨⟩ <;> simp [Fits]) ?_
    rw [core_O3]; simp [exO3,ofW,ofM,Marked.embed,count]
  | O4 =>
    refine by_count exO4 good_O4 ⟨0,0,1,0,0⟩ (by rintro ⟨⟩ <;> simp [Fits]) ?_
    rw [core_O4]; simp [exO4,ofW,ofM,Marked.embed,count]
  | M4 =>
    refine by_count exM good_M ⟨0,0,0,1,0⟩ (by rintro ⟨⟩ <;> simp [Fits]) ?_
    rw [core_M]; simp [exM,ofW,ofM,Marked.embed,count]
  | M5 =>
    refine by_count exM good_M ⟨0,0,0,1,1⟩ (by rintro ⟨⟩ <;> simp [Fits]) ?_
    rw [core_M]; simp [exM,ofW,ofM,Marked.embed,count]
  | M1 =>
    refine by_ev exM good_M False False (fun _ => id) (fun f => (f rfl).elim) fun e => ?_
    have := congrArg Prod.snd e
    rw [core_M] at this
    simp [exM,ofW,ofM,Marked.embed,ev,force] at this
  | O1 =>
    refine by_ev exO1 good_O1 True True (fun f => (f rfl).elim) (fun _ => trivial) fun e => ?_
    have := congrFun (congrArg Prod.fst e) [0]
    rw [core_O1] at this
    simp [exO1,ofW,ofM,Marked.embed,ev,unL,pull,Inputs,URule.digits,FPT.concl,axOp,unOp,addRoot] at this
  | M2 =>
    refine ⟨exM2,good_M2,fun e => ?_⟩
    have := (invariant val (fun o r g => val_rule r g o) (fun C _ => val_plug C) e).trans
      (val_restore _ _ _)
    have := congrArg Val.ax this
    rw [core_M2] at this
    simp [exM2,ofW,ofM,Marked.embed,val,Val.and,Val.un,Val.kill,URule.digits] at this

/-- c1. Every move except M3 is needed. -/
theorem c1 (h : m ≠ .M3) : Qc1 m := by
  obtain ⟨w,g,n⟩ := c1_weak h
  exact ⟨ofW w,ofW_good g,ofW_ordinary w,n⟩

end PWS.LKStar.G12
