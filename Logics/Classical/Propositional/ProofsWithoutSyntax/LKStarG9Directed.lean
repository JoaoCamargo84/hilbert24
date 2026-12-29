import ProofsWithoutSyntax.LKStarFLPrime
import ProofsWithoutSyntax.LKStarNTransport

/-! # G9d: collection without M3 cannot be directed

`LStep'` is the directed local system without M3 (`LKStarFNoM3`). A mark whose
occurrence carries no token of the proof above it is *stuck*: no directed step
removes the last stuck mark of a tree (`stuck_step`). This is a general fact about
`LStep'`, for every well-formed marked proof.

The ordinary proof

```
u = ∧_[0] ( W[e] ax(d, d̄),  ∨ ax(y, ȳ) )
```

has collected form `W[e ∧ (y ∨ ȳ)] ax(d, d̄)`. The only marks that can reach the
axiom on `y` come from the whole disjunction, by M2(b), which marks both ports. M4
uses one of them, and the other is left on a weakening. Hence every tree reachable from
`u` is of the initial shape or stuck, and `gc u` is neither (`not_reach_gc`,
`no_directed_collection`). No ordinary tree other than `u` itself is reachable.
The proof is the image of an LK*W proof, so the failure is already in LK*W.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {p q t u v : FPT} {x y z : Addr} {A B : Formula} {r : URule}

/-! ## Tokens above a root -/

/-- Some identity of the tree has an end above `z`. -/
def Hit (z : Addr) : FPT → Prop
  | .ax p q _ | .ident p q _ => z <:+ p ∨ z <:+ q
  | .un _ _ t | .wk _ _ t | .mark _ t => Hit z t
  | .and _ t u | .mix t u => Hit z t ∨ Hit z u
  | .star => False

/-- Some mark sits on an occurrence without tokens. -/
def Stuck : FPT → Prop
  | .ax .. | .ident .. | .star => False
  | .un _ _ t | .wk _ _ t => Stuck t
  | .and _ t u | .mix t u => Stuck t ∨ Stuck u
  | .mark x t => ¬ Hit x t ∨ Stuck t

lemma Stuck.not_ordinary (s : Stuck t) : ¬ t.Ordinary := by
  induction t with
  | ax | ident | star => exact s.elim
  | un _ _ _ ih | wk _ _ _ ih => exact ih s
  | and _ _ _ i j | mix _ _ i j => exact fun o => s.elim (fun s => i s o.1) (fun s => j s o.2)
  | mark => exact fun o => o

lemma Hit.mono (e : y <:+ z) (h : Hit z t) : Hit y t := by
  induction t with
  | ax | ident => exact h.imp e.trans e.trans
  | star => exact h
  | un _ _ _ ih | wk _ _ _ ih | mark _ _ ih => exact ih h
  | and _ _ _ i j | mix _ _ i j => exact h.imp i j

@[simp] lemma hit_marks (l : List Addr) : Hit z (marks l t) ↔ Hit z t := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma stuck_marks {l : List Addr} (m : x ∈ l) (h : ¬ Hit x t) : Stuck (marks l t) := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl (by simpa using h)
    · exact .inr (ih m)

lemma stuck_marks_of (l : List Addr) (h : Stuck t) : Stuck (marks l t) := by
  induction l with
  | nil => exact h
  | cons y l ih => exact .inr ih

/-! ## O2 keeps tokens and stuck marks -/

/-- Away from the discarded copy, `dropCopy` reflects the order of occurrences. -/
lemma drop_reflect {c : ℕ} (hy : c::x <:+ y ∨ ¬ x <:+ y) (hz : c::x <:+ z ∨ ¬ x <:+ z)
    (e : dropCopy x c y <:+ dropCopy x c z) : y <:+ z := by
  rcases hy with ⟨a, rfl⟩ | hy <;> rcases hz with ⟨b, rfl⟩ | hz
  · rw [drop_append, drop_append] at e
    obtain ⟨d, e⟩ := e
    rw [← List.append_assoc] at e
    exact ⟨d, by rw [← List.append_assoc, List.append_cancel_right e]⟩
  · rw [drop_append, drop_out hz] at e
    exact (hz ((List.suffix_append a x).trans e)).elim
  · rw [drop_append, drop_out hy] at e
    rcases List.suffix_or_suffix_of_suffix e (List.suffix_append b x) with f | f
    · exact f.trans ((List.suffix_cons c x).trans (List.suffix_append b _))
    · exact (hy f).elim
  · rwa [drop_out hy, drop_out hz] at e

lemma sole_occurs {c : ℕ} (h : FGood t) (s : Sole t.concl x c) (o : t.Occurs z) :
    c::x <:+ z ∨ ¬ x <:+ z := by
  by_contra n
  push Not at n
  obtain ⟨w, hw, wz⟩ := FPT.exists_root h.1 o
  rcases List.suffix_or_suffix_of_suffix n.2 wz with e | e
  · exact n.1 (s.only w hw e ▸ wz)
  · have := h.2 w _ hw s.main (e.trans (List.suffix_cons c x))
    exact n.1 (this ▸ wz)

lemma hit_drop {c : ℕ} (hz : c::x <:+ z ∨ ¬ x <:+ z)
    (o : ∀ w, t.Occurs w → c::x <:+ w ∨ ¬ x <:+ w)
    (h : Hit (dropCopy x c z) (t.readdress (dropCopy x c))) : Hit z t := by
  induction t with
  | ax | ident =>
    exact h.imp (drop_reflect hz (o _ (.inl rfl))) (drop_reflect hz (o _ (.inr rfl)))
  | star => exact h
  | un _ _ _ ih | wk _ _ _ ih => exact ih (fun w m => o w (.inr m)) h
  | mark _ _ ih => exact ih o h
  | and _ _ _ i j =>
    exact h.imp (i fun w m => o w (.inr (.inl m))) (j fun w m => o w (.inr (.inr m)))
  | mix _ _ i j => exact h.imp (i fun w m => o w (.inl m)) (j fun w m => o w (.inr m))

lemma stuck_drop {c : ℕ} (w : t.WF) (o : ∀ w, t.Occurs w → c::x <:+ w ∨ ¬ x <:+ w)
    (h : Stuck t) : Stuck (t.readdress (dropCopy x c)) := by
  induction t with
  | ax | ident | star => exact h.elim
  | un _ _ _ ih | wk _ _ _ ih => exact ih w.1 (fun w m => o w (.inr m)) h
  | mark y t ih =>
    refine h.imp (fun n k => n (hit_drop (o _ (concl_occurs w.2)) o k)) (ih w.1 o)
  | and _ _ _ i j =>
    exact h.imp (i w.1 fun w m => o w (.inr (.inl m))) (j w.2.1 fun w m => o w (.inr (.inr m)))
  | mix _ _ i j =>
    exact h.imp (i w.1 fun w m => o w (.inl m)) (j w.2.1 fun w m => o w (.inr m))

/-! ## Directed steps -/

/-- A directed rule creates no token above a root of the redex. -/
lemma LRule'.hit (m : LRule' p q) (h : FGood p) (hz : p.concl z ≠ none) (k : Hit z q) :
    Hit z p := by
  cases m with
  | @o2 x A t d c b =>
    have w := h.un.wk
    have s := (only_copy b h).1
    have nz : ¬ x <:+ z ∨ z = x := by
      by_cases e : x <:+ z
      · exact .inr (h.2 x z h.un_seq hz e).symm
      · exact .inl e
    change Hit z t
    rcases nz with nz | rfl
    · exact hit_drop (.inr nz) (fun _ => sole_occurs w s) (by rwa [drop_out nz])
    · refine Hit.mono (List.suffix_cons c z) (hit_drop (.inl (List.suffix_refl _))
        (fun _ => sole_occurs w s) ?_)
      rw [show dropCopy z c (c::z) = z from drop_append z c []]
      exact k
  | m2un => simpa [Hit] using k
  | m4 | m4id => exact k.elim
  | m5L => exact .inr k
  | m5R => exact .inl k
  | _ => exact k

/-- A directed rule keeps a stuck mark. -/
lemma LRule'.stuck (m : LRule' p q) (h : FGood p) (s : Stuck p) : Stuck q := by
  cases m with
  | o2 b => exact stuck_drop h.un.wk.1 (fun _ => sole_occurs h.un.wk (only_copy b h).1) s
  | @m2un x r t =>
    rcases s with s | s
    · obtain ⟨d, hd⟩ : ∃ d, d ∈ r.digits := by cases r <;> simp [URule.digits]
      exact stuck_marks (mem_inputs.mpr ⟨d, hd, rfl⟩) (fun k => s (Hit.mono (List.suffix_cons d x) k))
    · exact stuck_marks_of _ s
  | m2and =>
    rcases s with s | s | s
    · exact .inl (.inl fun k => s (.inl (Hit.mono (List.suffix_cons 0 _) k)))
    · exact .inl (.inr s)
    · exact .inr (.inr s)
  | m4 b =>
    rcases s with s | s
    · exact (s (by rcases b with rfl | rfl <;> simp [Hit])).elim
    · exact s.elim
  | m4id b =>
    rcases s with s | s
    · exact (s (by rcases b with rfl | rfl <;> simp [Hit])).elim
    · exact s.elim
  | _ => simp only [Stuck, Hit] at s ⊢; tauto

lemma LStep'.structural (s : LStep' p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl :=
  s.step.structural

/-- A directed step creates no token above a conclusion occurrence. -/
theorem LStep'.hit (s : LStep' p q) (h : FGood p) (hz : p.concl z ≠ none) (k : Hit z q) :
    Hit z p := by
  obtain ⟨C, a, b, m, _, rfl, rfl⟩ := s.exists_ctx
  suffices H : ∀ (C : Context) (z : Addr), FGood (C.plug a) → (C.plug a).concl z ≠ none →
      Hit z (C.plug b) → Hit z (C.plug a) from H C z h hz k
  clear h hz k s z C
  intro C z h hz k
  -- `z` is a root of the whole tree. Only O2 needs this.
  have key : Hit z b → Hit z a := by
    intro kb
    have ha : FGood a := Context.good h
    cases m with
    | @o2 x A t d c e =>
      have w := ha.un.wk
      have s := (only_copy e ha).1
      have ox : (C.plug (.un .ctr x (.wk (d::x) A t))).Occurs x := by
        clear hz k kb h
        induction C with
        | hole => exact .inl rfl
        | wk _ _ _ ih | un _ _ _ ih => exact .inr ih
        | mark _ _ ih => exact ih
        | andL _ _ _ ih => exact .inr (.inl ih)
        | andR _ _ _ ih => exact .inr (.inr ih)
        | mixL _ _ ih => exact .inl ih
        | mixR _ _ ih => exact .inr ih
      obtain ⟨y, hy, yx⟩ := FPT.exists_root h.1 ox
      change Hit z t
      by_cases e : x <:+ z
      · have : y = z := h.2 y z hy hz (yx.trans e)
        subst this
        obtain rfl : y = x := yx.eq_of_length (le_antisymm yx.length_le e.length_le)
        refine Hit.mono (List.suffix_cons c y) (hit_drop (.inl (List.suffix_refl _))
          (fun _ => sole_occurs w s) ?_)
        rw [show dropCopy y c (c::y) = y from drop_append y c []]
        exact kb
      · exact hit_drop (.inr e) (fun _ => sole_occurs w s) (by rwa [drop_out e])
    | m2un => simpa [Hit] using kb
    | m4 | m4id => exact kb.elim
    | m5L => exact .inr kb
    | m5R => exact .inl kb
    | _ => exact kb
  clear h hz
  induction C with
  | hole => exact key k
  | wk _ _ _ ih | un _ _ _ ih | mark _ _ ih => exact ih k
  | andL _ _ _ ih | mixL _ _ ih => exact k.imp ih _root_.id
  | andR _ _ _ ih | mixR _ _ ih => exact k.imp _root_.id ih

/-- **A stuck mark persists** along every directed step without M3. -/
theorem stuck_step (s : LStep' p q) (h : FGood p) (k : Stuck p) : Stuck q := by
  induction s with
  | rule m _ => exact m.stuck h k
  | @ctx a b C s ih =>
    induction C with
    | hole => exact ih h k
    | wk _ _ _ i => exact i h.wk k
    | un _ _ _ i => exact i h.un k
    | mark x C i =>
      exact k.imp (fun n e => n ((LStep'.ctx C s).hit h.mark h.1.2 e)) (i h.mark)
    | andL _ _ _ i => exact k.imp (i h.and.1) _root_.id
    | andR _ _ _ i => exact k.imp _root_.id (i h.and.2)
    | mixL _ _ i => exact k.imp (i h.mix.1) _root_.id
    | mixR _ _ i => exact k.imp _root_.id (i h.mix.2)

/-- The directed closure without M3. -/
def LRed' : FPT → FPT → Prop := Relation.ReflTransGen LStep'

lemma LRed'.structural (e : LRed' p q) : (p.WF ↔ q.WF) ∧ p.concl = q.concl := by
  induction e with
  | refl => exact ⟨Iff.rfl, rfl⟩
  | tail _ s ih => exact ⟨ih.1.trans s.structural.1, ih.2.trans s.structural.2⟩

lemma LRed'.good (e : LRed' p q) (h : FGood p) : FGood q :=
  ⟨e.structural.1.mp h.1, by rw [← e.structural.2]; exact h.2⟩

/-- No ordinary proof is reachable from a stuck one. -/
theorem Stuck.no_exit (k : Stuck p) (h : FGood p) (e : LRed' p q) : ¬ q.Ordinary := by
  have : Stuck q := by
    induction e with
    | refl => exact k
    | tail e s ih => exact stuck_step s (LRed'.good e h) ih
  exact this.not_ordinary

/-! ## Inversion of steps by the last rule -/

lemma LStep'.and_inv {l r : FPT} (s : LStep' (.and x l r) q) :
    LRule' (.and x l r) q ∨ (∃ l', LStep' l l' ∧ q = .and x l' r) ∨
      ∃ r', LStep' r r' ∧ q = .and x l r' := by
  generalize e : FPT.and x l r = p at s
  induction s with
  | rule m _ => exact .inl m
  | ctx C s ih =>
    cases C with
    | hole => exact ih e
    | andL y C t => cases e; exact .inr (.inl ⟨_, .ctx C s, rfl⟩)
    | andR y t C => cases e; exact .inr (.inr ⟨_, .ctx C s, rfl⟩)
    | _ => cases e

lemma LStep'.un_inv (s : LStep' (.un r x t) q) :
    LRule' (.un r x t) q ∨ ∃ t', LStep' t t' ∧ q = .un r x t' := by
  generalize e : FPT.un r x t = p at s
  induction s with
  | rule m _ => exact .inl m
  | ctx C s ih =>
    cases C with
    | hole => exact ih e
    | un r y C => cases e; exact .inr ⟨_, .ctx C s, rfl⟩
    | _ => cases e

lemma LStep'.mark_inv (s : LStep' (.mark x t) q) :
    LRule' (.mark x t) q ∨ ∃ t', LStep' t t' ∧ q = .mark x t' := by
  generalize e : FPT.mark x t = p at s
  induction s with
  | rule m _ => exact .inl m
  | ctx C s ih =>
    cases C with
    | hole => exact ih e
    | mark y C => cases e; exact .inr ⟨_, .ctx C s, rfl⟩
    | _ => cases e

lemma LStep'.wk_inv (s : LStep' (.wk x A t) q) :
    LRule' (.wk x A t) q ∨ ∃ t', LStep' t t' ∧ q = .wk x A t' := by
  generalize e : FPT.wk x A t = p at s
  induction s with
  | rule m _ => exact .inl m
  | ctx C s ih =>
    cases C with
    | hole => exact ih e
    | wk y B C => cases e; exact .inr ⟨_, .ctx C s, rfl⟩
    | _ => cases e

lemma LStep'.ax_inv {a b : Addr} {n : ℕ} (s : LStep' (.ax a b n) q) : False := by
  generalize e : FPT.ax a b n = p at s
  induction s with
  | rule m _ => subst e; cases m
  | ctx C s ih =>
    cases C with
    | hole => exact ih e
    | _ => cases e

/-- Steps on a stack of marks over an axiom: permute or merge marks, or use the
innermost one for M4. -/
lemma marks_ax_step {a b : Addr} {n : ℕ} {l : List Addr} (s : LStep' (marks l (.ax a b n)) q) :
    (∃ l', q = marks l' (.ax a b n) ∧ ∀ z, z ∈ l' ↔ z ∈ l) ∨
      ∃ k z, l = k ++ [z] ∧ q = marks k (axPad a b n) := by
  induction l generalizing q with
  | nil => exact (LStep'.ax_inv s).elim
  | cons y l ih =>
    rcases LStep'.mark_inv s with m | ⟨t, s', rfl⟩
    · cases l with
      | nil => cases m with
        | m4 => exact .inr ⟨[], y, rfl, rfl⟩
      | cons w l => cases m with
        | m2comm => exact .inl ⟨w::y::l, rfl, fun z => by simp only [List.mem_cons]; tauto⟩
        | m2idem => exact .inl ⟨y::l, rfl, fun z => by simp⟩
    · rcases ih s' with ⟨l', rfl, m⟩ | ⟨k, z, rfl, rfl⟩
      · exact .inl ⟨y::l', rfl, fun z => by simp [m z]⟩
      · exact .inr ⟨y::k, z, rfl, rfl⟩

/-! ## The example -/

namespace NoM3

/-- `∧_[0](W[e] ax(d,d̄), ∨ ax(y,ȳ))` as an LK*W proof. -/
def weak : WPT := .and [0] (.wk [0,0] (.lit 1 false) (.ax [1] [2] 0))
  (.un .or₂ [1,0] (.ax [0,1,0] [1,1,0] 2))

/-- The live premise. It never changes. -/
def L : FPT := .wk [0,0] (.lit 1 false) (.ax [1] [2] 0)

def tree : FPT := .and [0] L (.un .or₂ [1,0] (.ax [0,1,0] [1,1,0] 2))

lemma ofW_w : ofW weak = tree := rfl

lemma ordinary : tree.Ordinary := ⟨trivial, trivial⟩

private lemma separate {p q : FPT} (d : Disjoint (candidates p) (candidates q)) :
    Disj p.concl q.concl := by
  intro z
  by_cases e : p.concl z = none
  · exact .inl e
  exact .inr (by by_contra n; exact Finset.disjoint_left.mp d (covered e) (covered n))

lemma good : FGood tree := by
  constructor
  · simp only [tree, L, FPT.WF]
    repeat' first | apply And.intro | apply separate | decide
  · have root (z : Addr) (m : tree.concl z ≠ none) : z.length = 1 := by
      have test : ∀ v ∈ candidates tree, tree.concl v ≠ none → v.length = 1 := by decide
      exact test _ (covered m) m
    intro a b ha hb d
    exact d.eq_of_length ((root a ha).trans (root b hb).symm)

/-- The dead premise before its axiom is touched: marks on the disjunction, below the
rule, and above it marks on no port or on both. -/
def Dead (t : FPT) : Prop := ∃ k l : List Addr, (∀ z ∈ k, z = [1,0]) ∧
  (l = [] ∨ ([0,1,0] ∈ l ∧ [1,1,0] ∈ l)) ∧ (∀ z ∈ l, z = [0,1,0] ∨ z = [1,1,0]) ∧
  t = marks k (.un .or₂ [1,0] (marks l (.ax [0,1,0] [1,1,0] 2)))

lemma or_step {l : List Addr} (h : l = [] ∨ ([0,1,0] ∈ l ∧ [1,1,0] ∈ l))
    (hl : ∀ z ∈ l, z = [0,1,0] ∨ z = [1,1,0])
    (s : LStep' (.un .or₂ [1,0] (marks l (.ax [0,1,0] [1,1,0] 2))) q) : Dead q ∨ Stuck q := by
  rcases LStep'.un_inv s with m | ⟨t, s', rfl⟩
  · cases l <;> cases m
  rcases marks_ax_step s' with ⟨l', rfl, m⟩ | ⟨k, z, rfl, rfl⟩
  · refine .inl ⟨[], l', by simp, ?_, fun z a => hl z ((m z).mp a), rfl⟩
    rcases h with rfl | h
    · exact .inl (List.eq_nil_iff_forall_not_mem.mpr fun z a => by simpa using (m z).mp a)
    · exact .inr ⟨(m _).mpr h.1, (m _).mpr h.2⟩
  · -- M4 has used the innermost mark. The other port is still marked.
    refine .inr ?_
    have hn (w : Addr) : ¬ Hit w (axPad [0,1,0] [1,1,0] 2) := fun e => e
    rcases h with h | ⟨h0, h1⟩
    · simp at h
    rcases hl z (by simp) with rfl | rfl
    · exact stuck_marks (x := [1,1,0]) (by simpa using h1) (hn _)
    · exact stuck_marks (x := [0,1,0]) (by simpa using h0) (hn _)

lemma dead_step (d : Dead t) (s : LStep' t q) : Dead q ∨ Stuck q := by
  obtain ⟨k, l, hk, h, hl, rfl⟩ := d
  induction k generalizing q with
  | nil => exact or_step h hl s
  | cons y k ih =>
    obtain rfl := hk y (by simp)
    have hk' : ∀ z ∈ k, z = [1,0] := fun z m => hk z (by simp [m])
    rcases LStep'.mark_inv s with m | ⟨t, s', rfl⟩
    · cases k with
      | nil =>
        cases m with
        | m2un =>
          refine .inl ⟨[], [0,1,0]::[1,1,0]::l, by simp, .inr (by simp), ?_, rfl⟩
          intro z m
          simp only [List.mem_cons] at m
          rcases m with rfl | rfl | m
          · exact .inl rfl
          · exact .inr rfl
          · exact hl z m
        | m2side n => exact (n rfl).elim
      | cons w k =>
        obtain rfl := hk' w (by simp)
        cases m with
        | m2comm => exact .inl ⟨_, l, hk, h, hl, rfl⟩
        | m2idem => exact .inl ⟨_, l, hk', h, hl, rfl⟩
    · rcases ih hk' s' with ⟨k', l', a, b, c, rfl⟩ | e
      · refine .inl ⟨[1,0]::k', l', ?_, b, c, rfl⟩
        intro z m
        rcases List.mem_cons.mp m with rfl | m
        · rfl
        · exact a z m
      · exact .inr (.inr e)

/-- The closed set: the initial shape, or a stuck mark. -/
def Reach (t : FPT) : Prop := (∃ d, Dead d ∧ t = .and [0] L d) ∨ Stuck t

lemma live_no_step (s : LStep' L q) : False := by
  rcases LStep'.wk_inv s with m | ⟨t, s', rfl⟩
  · cases m
  · exact LStep'.ax_inv s'

lemma reach_step (h : FGood t) (r : Reach t) (s : LStep' t q) : Reach q := by
  rcases r with ⟨d, hd, rfl⟩ | r
  · rcases LStep'.and_inv s with m | ⟨l', s', rfl⟩ | ⟨r', s', rfl⟩
    · obtain ⟨k, l, hk, a, b, rfl⟩ := id hd
      have e : LRule' (.and [0] (.wk [0,0] (.lit 1 false) (.ax [1] [2] 0))
        (marks k (.un .or₂ [1,0] (marks l (.ax [0,1,0] [1,1,0] 2))))) q := m
      cases k with
      | nil =>
        cases e with
        | wandL n => exact (n rfl).elim
        | m1R => exact .inl ⟨_, ⟨[[1,0]], l, by simp, a, b, rfl⟩, rfl⟩
      | cons w k =>
        cases e with
        | wandL n => exact (n rfl).elim
        | m1R =>
          refine .inl ⟨_, ⟨[1,0]::w::k, l, ?_, a, b, rfl⟩, rfl⟩
          intro z m
          rcases List.mem_cons.mp m with rfl | m
          · rfl
          · exact hk z m
    · exact (live_no_step s').elim
    · exact (dead_step hd s').imp (fun a => ⟨_, a, rfl⟩) .inr
  · exact .inr (stuck_step s h r)

/-- Every tree reachable from `tree`, by a path of any length, lies in the closed set. -/
theorem reach (e : LRed' tree t) : Reach t := by
  induction e with
  | refl => exact .inl ⟨_, ⟨[], [], by simp, .inl rfl, by simp, rfl⟩, rfl⟩
  | tail e s ih => exact reach_step (LRed'.good e good) ih s

/-- `tree` is the only ordinary proof reachable from `tree`. -/
theorem ordinary_reach (e : LRed' tree t) (o : t.Ordinary) : t = tree := by
  rcases reach e with ⟨d, ⟨k, l, _, _, _, rfl⟩, rfl⟩ | s
  · cases k with
    | cons => exact o.2.elim
    | nil => cases l with
      | cons => exact o.2.elim
      | nil => rfl
  · exact (s.not_ordinary o).elim

set_option maxHeartbeats 1000000 in
lemma core : excCore tree = .ax [1] [2] 0 := by
  simp [excCore, ε, excise, tree, L, prune, pull, force, Inputs, URule.digits,
    Part.rebuild, Part.proof, Part.concl, Part.join, FPT.concl, axOp]

lemma restore_not_and (Γ : ASeq) (l : List Addr) :
    ∀ t : FPT, (∀ x a b, t ≠ .and x a b) → ∀ x a b, restore Γ l t ≠ .and x a b := by
  induction l with
  | nil => exact fun t h => h
  | cons y l ih => exact fun t _ => ih (put Γ y t) (fun _ _ _ e => by cases e)

lemma gc_ne : gc tree ≠ tree := by
  rw [gc, core]
  exact restore_not_and _ _ _ (fun _ _ _ e => by cases e) _ _ _

/-- **The collected proof is not reachable without M3.** -/
theorem not_reach_gc : ¬ Relation.ReflTransGen LStep' tree (gc tree) :=
  fun e => gc_ne (ordinary_reach e (gc_ordinary ordinary))

/-- The comparison at the same pair: `tree` reaches `gc tree` with M3 (Theorem L_F), is
equivalent to it without M3 (Proposition L′), and does not reach it without M3. The
endpoint is the image of LK*W garbage collection. -/
theorem comparison : LRed tree (gc tree) ∧ L'Eq tree (gc tree) ∧ gc tree = ofW (Weak.gc weak) ∧
    ¬ Relation.ReflTransGen LStep' tree (gc tree) := by
  have sep {p q : WPT} (d : Disjoint (Weak.candidates p) (Weak.candidates q)) :
      Disj p.concl q.concl := by
    intro z
    by_cases e : p.concl z = none
    · exact .inl e
    exact .inr (by
      by_contra n
      exact Finset.disjoint_left.mp d (Weak.covered e) (Weak.covered n))
  have k : weak.WF := by
    simp only [weak, WPT.WF]
    repeat' first | apply And.intro | apply sep | decide
  have g : WGood weak := ⟨k, by
    have := good.2
    rwa [← ofW_w, ofW_concl k] at this⟩
  exact ⟨theoremL_F good ordinary, theoremL'_F good ordinary, gc_ofW g, not_reach_gc⟩

end NoM3

/-- **G9d.** The proposed directed form of Proposition L′ is false. -/
theorem no_directed_collection :
    ¬ ∀ u : FPT, FGood u → u.Ordinary → Relation.ReflTransGen LStep' u (gc u) :=
  fun h => NoM3.not_reach_gc (h NoM3.tree NoM3.good NoM3.ordinary)

end PWS.LKStar.Weak.Full
