import ProofsWithoutSyntax.LKStarHughesTwin

/-!
# Lists up to the order

`packs` lists all multisets of a bounded weight. `assign` lists all ways to match the roots
of two contexts with the same formulas.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq)

variable {α β : Type} {w : α → ℕ} {f : β → α} {A : Formula} {G H : Ctx} {m n : ℕ}

/-! ## Multisets -/

/-- Take a up to n times, as long as the weight allows, and then a list of `rest`. -/
def packsFrom (w : α → ℕ) (a : α) (rest : ℕ → List (List α)) : ℕ → ℕ → List (List α) :=
  Nat.rec rest fun _ more m =>
    cond (Nat.ble (w a) m) (app (each (a :: ·) (more (Nat.sub m (w a)))) (rest m)) (rest m)

/-- All lists over L with total weight at most m, up to the order. -/
def packs (w : α → ℕ) (L : List α) : ℕ → List (List α) :=
  List.rec (fun _ => [[]]) (fun a _ rest m => packsFrom w a rest m m) L

lemma packsFrom_succ {a : α} {rest : ℕ → List (List α)} : packsFrom w a rest (n + 1) m =
    if w a ≤ m then (packsFrom w a rest n (m - w a)).map (a :: ·) ++ rest m else rest m := by
  change cond (Nat.ble (w a) m) (app (each _ (packsFrom w a rest n (m - w a))) (rest m))
    (rest m) = _
  rw [app_eq,each_eq]
  by_cases h : w a ≤ m
  · rw [ite_eq_left h,Nat.ble_eq_true_of_le h]; rfl
  · rw [ite_eq_right h,Bool.eq_false_iff.mpr (fun k => h (Nat.le_of_ble_eq_true k))]; rfl

theorem packs_spec {L : List α} (pos : ∀ a ∈ L, 0 < w a) {l : List β}
    (h : ∀ x ∈ l, f x ∈ L) (s : (l.map fun x => w (f x)).sum ≤ m) :
    ∃ l' : List β, l'.Perm l ∧ l'.map f ∈ packs w L m := by
  induction L generalizing l m with
  | nil =>
    cases l with
    | nil => exact ⟨[],.refl _,List.mem_singleton_self _⟩
    | cons x l => exact (List.not_mem_nil (h x (List.mem_cons_self ..))).elim
  | cons a L ih =>
    have weigh {l : List β} {x : β} (k : x ∈ l) : w (f x) ≤ (l.map fun x => w (f x)).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem k)
    have key (n : ℕ) : ∀ {l : List β} {m : ℕ}, m ≤ n → (∀ x ∈ l, f x ∈ a :: L) →
        (l.map fun x => w (f x)).sum ≤ m →
          ∃ l' : List β, l'.Perm l ∧ l'.map f ∈ packsFrom w a (packs w L) n m := by
      induction n with
      | zero =>
        intro l m b h s
        refine ih (fun b k => pos b (List.mem_cons_of_mem _ k)) (fun x k => ?_) s
        refine (List.mem_cons.mp (h x k)).resolve_left fun e => ?_
        have := weigh k
        have := pos _ (h x k)
        omega
      | succ n jh =>
        intro l m b h s
        rw [packsFrom_succ]
        by_cases e : ∃ x ∈ l, f x = a
        · obtain ⟨x,k,rfl⟩ := e
          have p := pos _ (h x k)
          have q := weigh k
          obtain ⟨u,v,rfl⟩ := List.append_of_mem k
          have t : (u ++ x :: v).Perm (x :: (u ++ v)) := List.perm_middle
          have r := (t.map fun x => w (f x)).sum_eq
          rw [List.map_cons,List.sum_cons] at r
          obtain ⟨l',c,d⟩ := jh (l:=u ++ v) (m:=m - w (f x)) (by omega)
            (fun y i => h y (t.symm.subset (List.mem_cons_of_mem _ i))) (by omega)
          refine ⟨x :: l',(c.cons x).trans t.symm,?_⟩
          rw [ite_eq_left (by omega)]
          exact List.mem_append_left _ (List.mem_map_of_mem d)
        · push Not at e
          obtain ⟨l',c,d⟩ := ih (fun b k => pos b (List.mem_cons_of_mem _ k))
            (fun x k => (List.mem_cons.mp (h x k)).resolve_left (e x k)) s
          refine ⟨l',c,?_⟩
          split_ifs
          · exact List.mem_append_right _ d
          · exact d
    exact key m le_rfl h s

/-- A matching of two finite lists extends to a permutation. -/
lemma exists_perm {l l' : List α} (n : l.Nodup) (n' : l'.Nodup) (e : l.length = l'.length) :
    ∃ σ : Equiv.Perm α, l.map σ = l' := by
  classical
  induction l generalizing l' with
  | nil => exact ⟨.refl _,(List.length_eq_zero_iff.mp e.symm).symm⟩
  | cons a l ih =>
    cases l' with
    | nil => cases e
    | cons b l' =>
      obtain ⟨a',n⟩ := List.nodup_cons.mp n
      obtain ⟨b',n'⟩ := List.nodup_cons.mp n'
      obtain ⟨σ,rfl⟩ := ih n n' (Nat.succ.inj e)
      refine ⟨σ.trans (Equiv.swap (σ a) b),?_⟩
      rw [List.map_cons]
      refine congrArg₂ List.cons (Equiv.swap_apply_left _ _) (List.map_congr_left fun x m => ?_)
      refine Equiv.swap_apply_of_ne_of_ne (fun h => a' ?_) fun h => b' ?_
      · rwa [← σ.injective h]
      · rw [← h]; exact List.mem_map_of_mem m

/-! ## Matching roots -/

/-- All ways to take a root with the formula A out of a context. -/
def takes (A : Formula) (H : Ctx) : List (ℕ × Ctx) :=
  List.rec [] (fun r t k => cond (eqv r.2 A) ((r.1,t) :: each (fun s => (s.1,r :: s.2)) k)
    (each (fun s => (s.1,r :: s.2)) k)) H

/-- All matchings of the roots of G and H that keep the formulas. -/
def assign (G : Ctx) : Ctx → List (List (ℕ × ℕ)) :=
  List.rec (fun H => List.casesOn H [[]] fun _ _ => [])
    (fun r _ k H => spread (takes r.2 H) fun s => each ((r.1,s.1) :: ·) (k s.2)) G

lemma mem_takes {s : ℕ × Ctx} :
    s ∈ takes A H ↔ ∃ u v, H = u ++ (s.1,A) :: v ∧ s.2 = u ++ v := by
  induction H generalizing s with
  | nil => exact iff_of_false List.not_mem_nil fun ⟨u,v,h,_⟩ => by simp at h
  | cons r H ih =>
    have tail : s ∈ each (fun s : ℕ × Ctx => (s.1,r :: s.2)) (takes A H) ↔
        ∃ u v, r :: H = (r :: u) ++ (s.1,A) :: v ∧ s.2 = (r :: u) ++ v := by
      rw [each_eq,List.mem_map]
      constructor
      · rintro ⟨t,m,rfl⟩
        obtain ⟨u,v,h,k⟩ := ih.mp m
        exact ⟨u,v,congrArg _ h,congrArg _ k⟩
      · rintro ⟨u,v,h,k⟩
        obtain ⟨c,t⟩ := s
        exact ⟨(c,u ++ v),ih.mpr ⟨u,v,(List.cons.inj h).2,rfl⟩,Prod.ext rfl k.symm⟩
    have split : (∃ u v, r :: H = u ++ (s.1,A) :: v ∧ s.2 = u ++ v) ↔
        (r = (s.1,A) ∧ s.2 = H) ∨
          ∃ u v, r :: H = (r :: u) ++ (s.1,A) :: v ∧ s.2 = (r :: u) ++ v := by
      constructor
      · rintro ⟨u,v,h,k⟩
        cases u with
        | nil =>
          obtain ⟨a,b⟩ := List.cons.inj h
          exact .inl ⟨a,k.trans b.symm⟩
        | cons q u =>
          obtain rfl : r = q := (List.cons.inj h).1
          exact .inr ⟨u,v,h,k⟩
      · rintro (⟨a,b⟩|⟨u,v,h,k⟩)
        · exact ⟨[],H,by rw [a]; rfl,b⟩
        · exact ⟨r :: u,v,h,k⟩
    rw [split,← tail]
    change s ∈ cond (eqv r.2 A) ((r.1,H) :: each _ (takes A H)) (each _ (takes A H)) ↔ _
    cases e : eqv r.2 A with
    | true =>
      rw [Bool.cond_true,List.mem_cons]
      refine or_congr_left ⟨fun h => ?_,fun ⟨a,b⟩ => ?_⟩
      · cases h; exact ⟨Prod.ext rfl (eqv_iff.mp e),rfl⟩
      · exact Prod.ext (congrArg Prod.fst a).symm b
    | false =>
      rw [Bool.cond_false]
      refine ⟨.inr,fun h => h.resolve_left fun ⟨a,_⟩ => ?_⟩
      exact Bool.false_ne_true (e.symm.trans (eqv_iff.mpr (congrArg Prod.snd a)))

lemma assign_cons {r : ℕ × Formula} {q : List (ℕ × ℕ)} : q ∈ assign (r :: G) H ↔
    ∃ s ∈ takes r.2 H, ∃ q' ∈ assign G s.2, q = (r.1,s.1) :: q' := by
  change q ∈ spread (takes r.2 H) (fun s => each ((r.1,s.1) :: ·) (assign G s.2)) ↔ _
  rw [spread_eq,List.mem_flatMap]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [each_eq,List.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- What a matching of the roots is. -/
lemma assign_sound {q : List (ℕ × ℕ)} (h : q ∈ assign G H) :
    q.map Prod.fst = G.map Prod.fst ∧ (q.map Prod.snd).Perm (H.map Prod.fst) ∧
      ∀ r ∈ q, ∃ B, (r.1,B) ∈ G ∧ (r.2,B) ∈ H := by
  induction G generalizing H q with
  | nil =>
    cases H with
    | nil =>
      obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,.refl _,fun _ m => (List.not_mem_nil m).elim⟩
    | cons => exact (List.not_mem_nil h).elim
  | cons r G ih =>
    obtain ⟨s,m,q,n,rfl⟩ := assign_cons.mp h
    obtain ⟨u,v,rfl,e⟩ := mem_takes.mp m
    obtain ⟨a,b,c⟩ := ih n
    rw [e] at b c
    refine ⟨congrArg _ a,?_,fun x k => ?_⟩
    · have := (b.cons s.1)
      rw [List.map_append] at this
      rw [List.map_append]
      exact this.trans List.perm_middle.symm
    · rcases List.mem_cons.mp k with rfl|k
      · exact ⟨r.2,List.mem_cons_self ..,List.mem_append_right _ (List.mem_cons_self ..)⟩
      · obtain ⟨B,i,j⟩ := c x k
        refine ⟨B,List.mem_cons_of_mem _ i,?_⟩
        rcases List.mem_append.mp j with j|j
        · exact List.mem_append_left _ j
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ j)

/-- Every renaming of the roots is found. -/
lemma assign_complete {τ : ℕ → ℕ} (h : (G.map fun r => (τ r.1,r.2)).Perm H) :
    (G.map fun r => (r.1,τ r.1)) ∈ assign G H := by
  induction G generalizing H with
  | nil => rw [h.symm.eq_nil]; exact List.mem_singleton_self _
  | cons r G ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (h.subset (List.mem_cons_self ..))
    exact assign_cons.mpr ⟨(τ r.1,u ++ v),mem_takes.mpr ⟨u,v,rfl,rfl⟩,_,
      ih (h.trans List.perm_middle).cons_inv,rfl⟩

end PWS.LKStar.Hughes.Eval
