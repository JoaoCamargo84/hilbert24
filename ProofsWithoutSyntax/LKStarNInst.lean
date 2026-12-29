import ProofsWithoutSyntax.LKStarNClique

/-! # Theorem N_DE foundations, part 5: the generators are bounded replacements

The 24 rotation families, E, binary D and O1–O4 give directed replacements
of size at most 4. The forward proof for O5 needs a wire in the hole
(`Garbage.brep`). For a wireless hole, `LKStarNMoves` proves the reverse
step with the same bound and the same HubIso condition.

The rules that readdress a premise are `ctrComm`, `ctrAssoc`, D and O2. Each of
their readdressings is a transport: it moves the cones of finitely many roots
above `x` and fixes everything incomparable with `x` (`transport_of_table`,
`tmap_of_table`).
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Full

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Graph

variable {p q t : FPT} {x y z : Addr} {A B : Formula} {r : URule}

/-- A rule instance given by two frames over the same holes is a bounded local
replacement in every mark-free context, for any (S3) that follows from the law. -/
theorem BRepBy.of_frames {S3 : FPT → FPT → Prop} {s : ℕ} {l r : FPT} (C : Context)
    (L R : OT) (θ : ℕ → FPT)
    (hl : L.fill θ = l) (hr : R.fill θ = r) (mC : C.MarkFree) (ml : l.MarkFree)
    (mr : r.MarkFree) (ip : L.InPlace) (rl : L.rules ≤ s) (rr : R.rules ≤ s)
    (s2 : ∀ i ∈ L.idx, i ∈ R.idx) (s2' : ∀ i ∈ R.idx, i ∈ L.idx)
    (tr : ∀ i f, (i, some f) ∈ R.holes →
      FGood (θ i) ∧ (θ i).MarkFree ∧ TMap (θ i).concl f)
    (hg : FGood l) (law : Law l r) (k : r.WF → r.MarkFree → Iso l r → S3 l r) :
    BRepBy S3 s (C.plug l) (C.plug r) := by
  obtain ⟨w, c, a⟩ := law hg
  have k' := k w mr a
  subst hl hr
  exact ⟨C, L, R, θ, rfl, rfl, Context.markFree_plug.mpr ⟨mC, ml⟩,
    Context.markFree_plug.mpr ⟨mC, mr⟩, ip, rl, rr, fun i hi => .inl (s2 i hi), s2', tr,
    hg, hg.build w c, c.symm, k'⟩

/-- The same, with (S3) as `HubIso`: the law gives `Iso`, and the right side keeps a
wire whenever the left side has one. -/
theorem BRep.of_frames {s : ℕ} {l r : FPT} (C : Context) (L R : OT) (θ : ℕ → FPT)
    (hl : L.fill θ = l) (hr : R.fill θ = r) (mC : C.MarkFree) (ml : l.MarkFree)
    (mr : r.MarkFree) (ip : L.InPlace) (rl : L.rules ≤ s) (rr : R.rules ≤ s)
    (s2 : ∀ i ∈ L.idx, i ∈ R.idx) (s2' : ∀ i ∈ R.idx, i ∈ L.idx)
    (tr : ∀ i f, (i, some f) ∈ R.holes →
      FGood (θ i) ∧ (θ i).MarkFree ∧ TMap (θ i).concl f)
    (hg : FGood l) (law : Law l r) (hw : Nonempty l.Wire → Nonempty r.Wire) :
    BRep s (C.plug l) (C.plug r) :=
  BRepBy.of_frames C L R θ hl hr mC ml mr ip rl rr s2 s2' tr hg law
    (fun w mr a => hubIso_of_iso_mf hg.1 w ml mr a (wireFun hw))

/-- Wires of a plugged derivation come from the context or from the hole. -/
lemma Context.wire_cases {t : FPT} (C : Context) (h : Nonempty (C.plug t).Wire) :
    Nonempty C.Side ∨ Nonempty t.Wire := by
  induction C with
  | hole => exact .inr h
  | wk _ _ C ih | un _ _ C ih | mark _ C ih => exact ih h
  | andL _ C q ih | mixL C q ih =>
    obtain ⟨w⟩ := h
    change (C.plug t).Wire ⊕ q.Wire at w
    rcases w with w | v
    · exact (ih ⟨w⟩).imp (fun ⟨s⟩ => ⟨(Sum.inl s : C.Side ⊕ q.Wire)⟩) _root_.id
    · exact .inl ⟨(Sum.inr v : C.Side ⊕ q.Wire)⟩
  | andR _ p C ih | mixR p C ih =>
    obtain ⟨w⟩ := h
    change p.Wire ⊕ (C.plug t).Wire at w
    rcases w with v | w
    · exact .inl ⟨(Sum.inl v : p.Wire ⊕ C.Side)⟩
    · exact (ih ⟨w⟩).imp (fun ⟨s⟩ => ⟨(Sum.inr s : p.Wire ⊕ C.Side)⟩) _root_.id

/-- **Counterexample: O5 with an empty hole is not a bounded local replacement**, of
any size and under any decomposition. The right side has no wire, so neither the
context nor the reduct has one, while the redex keeps the axiom's wire. -/
theorem o5_star_not_brep (s : ℕ) (x y : Addr) (A : Formula) (n : ℕ) :
    Garbage (.and x (.wk (0::x) A .star) (axAt (1::x) y n false))
        (.wk x (.conj A (lit n false)) (.wk y (lit n true) .star)) ∧
      ¬ BRep s (.and x (.wk (0::x) A .star) (axAt (1::x) y n false))
        (.wk x (.conj A (lit n false)) (.wk y (lit n true) .star)) := by
  refine ⟨.o5R false n, ?_⟩
  rintro ⟨C, L, R, θ, e1, e2, -, -, -, -, -, -, -, -, -, -, -, j, -⟩
  have none' : (C.plug (R.fill θ)).Wire → False := by
    rw [← e2]; exact fun w => Empty.elim w
  have w0 : (C.plug (L.fill θ)).Wire := by
    rw [← e1]; exact Sum.inr ()
  rcases Context.wire_cases C ⟨w0⟩ with ⟨⟨sd⟩⟩ | ⟨⟨w⟩⟩
  · exact none' (C.sideLab (p := R.fill θ) _root_.id sd)
  · exact none' (C.holeLab (p := R.fill θ) _root_.id (j w))

/-- Hole contents from a list. -/
def hs (l : List FPT) : ℕ → FPT := fun i => l.getD i .star

/-! ## Readdressings that are transports -/

/-- A readdressing commuting with prepending digits above the roots is a transport. -/
lemma readdress_eq_transport {θ : FPT} {σ : Addr → Addr} (h : FGood θ) (mf : θ.MarkFree)
    (u : ∀ z, θ.concl z ≠ none → ∀ l : Addr, σ (l ++ z) = l ++ σ z) :
    θ.readdress σ = transport σ θ := by
  apply readdress_occ_mf mf
  intro w o
  obtain ⟨z, hz, ⟨l, rfl⟩⟩ := occurs_cone h.1 o
  rw [u z hz l, stem_app h.2 σ hz]

lemma incomp_append {x z : Addr} (n : ¬ x <:+ z ∧ ¬ z <:+ x) (l : Addr) : ¬ x <:+ l ++ z := by
  intro k
  rcases List.suffix_or_suffix_of_suffix k (List.suffix_append l z) with k | k
  · exact n.1 k
  · exact n.2 k

/-- The roots of a derivation are given by a table of stems above `x`, the other
roots being incomparable with `x`. A readdressing that moves the cones of the
tabled roots uniformly and fixes the rest is a transport. -/
lemma transport_of_table {θ : FPT} {σ : Addr → Addr} (h : FGood θ) (mf : θ.MarkFree)
    {x : Addr} (S : List Addr)
    (roots : ∀ z, θ.concl z ≠ none → (∃ w ∈ S, z = w ++ x) ∨ (¬ x <:+ z ∧ ¬ z <:+ x))
    (up : ∀ w ∈ S, ∀ l : Addr, σ (l ++ (w ++ x)) = l ++ σ (w ++ x))
    (out : ∀ z, ¬ x <:+ z → σ z = z) : θ.readdress σ = transport σ θ := by
  apply readdress_eq_transport h mf
  intro z hz l
  rcases roots z hz with ⟨w, hw, rfl⟩ | n
  · exact up w hw l
  · rw [out _ (incomp_append n l), out _ n.1]

/-- Under the same table, the readdressing has incomparable images on the roots. -/
lemma tmap_of_table {Γ : ASeq} (inc : Incomp Γ) {σ : Addr → Addr} {x : Addr} (S : List Addr)
    (roots : ∀ z, Γ z ≠ none → (∃ w ∈ S, z = w ++ x) ∨ (¬ x <:+ z ∧ ¬ z <:+ x))
    (T1 : ∀ w₁ ∈ S, ∀ w₂ ∈ S, σ (w₁ ++ x) <:+ σ (w₂ ++ x) → w₁ = w₂)
    (T2 : ∀ w ∈ S, x <:+ σ (w ++ x))
    (out : ∀ z, ¬ x <:+ z → σ z = z) : TMap Γ σ := by
  intro a b ha hb k
  rcases roots a ha with ⟨w₁, h₁, rfl⟩ | na <;> rcases roots b hb with ⟨w₂, h₂, rfl⟩ | nb
  · rw [T1 w₁ h₁ w₂ h₂ k]
  · rw [out b nb.1] at k
    exact (nb.1 ((T2 w₁ h₁).trans k)).elim
  · rw [out a na.1] at k
    rcases List.suffix_or_suffix_of_suffix k (T2 w₂ h₂) with k | k
    · exact (na.2 k).elim
    · exact (na.1 k).elim
  · rw [out a na.1, out b nb.1] at k
    exact inc a b ha hb k

lemma roots_un (h : FGood (.un r x t)) (hz : t.concl z ≠ none) :
    z ∈ Inputs r x ∨ (¬ x <:+ z ∧ ¬ z <:+ x) := by
  by_cases i : z ∈ Inputs r x
  · exact .inl i
  · exact .inr (un_roots_incomp h hz i)

lemma stemMap_root (x : Addr) (g : List ℕ → List ℕ) (w : Addr)
    (pre : ∀ m, g (w.reverse ++ m) = g w.reverse ++ m) (l : Addr) :
    stemMap x g (l ++ (w ++ x)) = l ++ stemMap x g (w ++ x) := by
  rw [← List.append_assoc, stemMap_append, stemMap_append, List.reverse_append, pre,
    List.reverse_append, List.reverse_reverse, List.append_assoc]

lemma suffix_cancel_right {a b x : Addr} : a ++ x <:+ b ++ x ↔ a <:+ b := by
  constructor
  · rintro ⟨l, e⟩
    exact ⟨l, List.append_cancel_right (by simpa using e)⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l, by simp⟩

/-! ## The rotation families -/

/-- **The 24 rotation families are bounded replacements of size 4.** -/
theorem Rotation.brep {l r : FPT} (m : Rotation l r) (C : Context) (mC : C.MarkFree)
    (ml : l.MarkFree) : BRep 4 (C.plug l) (C.plug r) := by
  have hg := m.sound.1
  have law := law_rot m
  have mr : r.MarkFree := by
    cases m <;> simp_all [FPT.MarkFree, markFree_readdress]
  have hw : Nonempty l.Wire → Nonempty r.Wire := fun ⟨w⟩ => by
    obtain ⟨e, -⟩ := m.sound.2.2
    exact ⟨e w⟩
  cases m with
  | @uu r' s x y t _ _ =>
    exact BRep.of_frames C (.un r' x (.un s y (.hole 0 none))) (.un s y (.un r' x (.hole 0 none)))
      (hs [t]) rfl rfl mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @mixL s y P Q _ =>
    exact BRep.of_frames C (.mix (.un s y (.hole 0 none)) (.hole 1 none))
      (.un s y (.mix (.hole 0 none) (.hole 1 none))) (hs [P, Q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) hg law hw
  | @mixR s y P Q _ =>
    exact BRep.of_frames C (.mix (.hole 0 none) (.un s y (.hole 1 none)))
      (.un s y (.mix (.hole 0 none) (.hole 1 none))) (hs [P, Q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) hg law hw
  | @andL s x y P Q _ _ =>
    exact BRep.of_frames C (.and x (.un s y (.hole 0 none)) (.hole 1 none))
      (.un s y (.and x (.hole 0 none) (.hole 1 none))) (hs [P, Q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) hg law hw
  | @andR s x y P Q _ _ =>
    exact BRep.of_frames C (.and x (.hole 0 none) (.un s y (.hole 1 none)))
      (.un s y (.and x (.hole 0 none) (.hole 1 none))) (hs [P, Q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) hg law hw
  | @aa00 x y P Q R _ _ _ =>
    exact BRep.of_frames C (.and x (.and y (.hole 0 none) (.hole 1 none)) (.hole 2 none))
      (.and y (.and x (.hole 0 none) (.hole 2 none)) (.hole 1 none)) (hs [P, Q, R]) rfl rfl
      mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @aa01 x y P Q R _ _ _ =>
    exact BRep.of_frames C (.and x (.and y (.hole 0 none) (.hole 1 none)) (.hole 2 none))
      (.and y (.hole 0 none) (.and x (.hole 1 none) (.hole 2 none))) (hs [P, Q, R]) rfl rfl
      mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @aa10 x y P Q R _ _ _ =>
    exact BRep.of_frames C (.and x (.hole 2 none) (.and y (.hole 0 none) (.hole 1 none)))
      (.and y (.and x (.hole 2 none) (.hole 0 none)) (.hole 1 none)) (hs [P, Q, R]) rfl rfl
      mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @aa11 x y P Q R _ _ _ =>
    exact BRep.of_frames C (.and x (.hole 2 none) (.and y (.hole 0 none) (.hole 1 none)))
      (.and y (.hole 0 none) (.and x (.hole 2 none) (.hole 1 none))) (hs [P, Q, R]) rfl rfl
      mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @ma00 y P Q R _ =>
    exact BRep.of_frames C (.mix (.and y (.hole 0 none) (.hole 1 none)) (.hole 2 none))
      (.and y (.mix (.hole 0 none) (.hole 2 none)) (.hole 1 none)) (hs [P, Q, R]) rfl rfl
      mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @ma01 y P Q R _ =>
    exact BRep.of_frames C (.mix (.and y (.hole 0 none) (.hole 1 none)) (.hole 2 none))
      (.and y (.hole 0 none) (.mix (.hole 1 none) (.hole 2 none))) (hs [P, Q, R]) rfl rfl
      mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @ma10 y P Q R _ =>
    exact BRep.of_frames C (.mix (.hole 2 none) (.and y (.hole 0 none) (.hole 1 none)))
      (.and y (.mix (.hole 2 none) (.hole 0 none)) (.hole 1 none)) (hs [P, Q, R]) rfl rfl
      mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @ma11 y P Q R _ =>
    exact BRep.of_frames C (.mix (.hole 2 none) (.and y (.hole 0 none) (.hole 1 none)))
      (.and y (.hole 0 none) (.mix (.hole 2 none) (.hole 1 none))) (hs [P, Q, R]) rfl rfl
      mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @mixComm P Q _ =>
    exact BRep.of_frames C (.mix (.hole 0 none) (.hole 1 none)) (.mix (.hole 1 none) (.hole 0 none))
      (hs [P, Q]) rfl rfl mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules])
      (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by simp [OT.holes]) hg law hw
  | @mixAssoc P Q R _ =>
    exact BRep.of_frames C (.mix (.mix (.hole 0 none) (.hole 1 none)) (.hole 2 none))
      (.mix (.hole 0 none) (.mix (.hole 1 none) (.hole 2 none))) (hs [P, Q, R]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) hg law hw
  | @ctrComm x t h =>
    have ht : FGood t := h.un
    have mt : t.MarkFree := ml
    have roots : ∀ z, t.concl z ≠ none → (∃ w ∈ ([[2], [3]] : List Addr), z = w ++ x) ∨
        (¬ x <:+ z ∧ ¬ z <:+ x) := by
      intro z hz
      rcases roots_un h hz with i | n
      · left
        simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at i
        rcases i with rfl | rfl
        · exact ⟨[2], by simp, rfl⟩
        · exact ⟨[3], by simp, rfl⟩
      · exact .inr n
    have out : ∀ z, ¬ x <:+ z → commMap x z = z := fun z n => stemMap_of_not _ n
    have v2 : ∀ l : Addr, commMap x (l ++ ([2] ++ x)) = l ++ ([3] ++ x) := fun l => by
      change stemMap x commR (l ++ ([2] ++ x)) = _
      rw [stemMap_root x commR [2] (fun m => rfl), stemMap_append]; rfl
    have v3 : ∀ l : Addr, commMap x (l ++ ([3] ++ x)) = l ++ ([2] ++ x) := fun l => by
      change stemMap x commR (l ++ ([3] ++ x)) = _
      rw [stemMap_root x commR [3] (fun m => rfl), stemMap_append]; rfl
    have img : ∀ w ∈ ([[2], [3]] : List Addr), ∃ w' ∈ ([[3], [2]] : List Addr),
        (∀ l : Addr, commMap x (l ++ (w ++ x)) = l ++ (w' ++ x)) ∧ (w = [2] ↔ w' = [3]) := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨[3], by simp, v2, by simp⟩
      · exact ⟨[2], by simp, v3, by simp⟩
    have eq := transport_of_table ht mt _ roots
      (fun w hw l => by
        obtain ⟨w', -, u, -⟩ := img w hw
        rw [u, show w ++ x = [] ++ (w ++ x) from rfl, u]; rfl) out
    have tm : TMap t.concl (commMap x) := tmap_of_table ht.2 _ roots
      (fun w₁ h₁ w₂ h₂ k => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        have e2 := v2 []
        have e3 := v3 []
        simp only [List.nil_append] at e2 e3
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
          simp only [e2, e3, suffix_cancel_right] at k <;>
          first | rfl | exact absurd k (by decide))
      (fun w hw => by
        obtain ⟨w', -, u, -⟩ := img w hw
        rw [show w ++ x = [] ++ (w ++ x) from rfl, u]
        exact List.suffix_append _ _) out
    exact BRep.of_frames C (.un .ctr x (.hole 0 none)) (.un .ctr x (.hole 0 (some (commMap x))))
      (hs [t]) rfl (by show FPT.un .ctr x (transport (commMap x) t) = _; rw [← eq]) mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by
        intro i f hi
        simp only [OT.holes, List.mem_singleton, Prod.mk.injEq] at hi
        obtain ⟨rfl, hf⟩ := hi
        cases hf
        exact ⟨ht, mt, tm⟩) hg law hw
  | @ctrAssoc x t h =>
    have h₁ : FGood (FPT.un .ctr (2 :: x) t) := h.un
    have ht : FGood t := h₁.un
    have mt : t.MarkFree := ml
    have roots : ∀ z, t.concl z ≠ none →
        (∃ w ∈ ([[2, 2], [3, 2], [3]] : List Addr), z = w ++ x) ∨ (¬ x <:+ z ∧ ¬ z <:+ x) := by
      intro z hz
      rcases roots_un h₁ hz with i | n
      · left
        simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at i
        rcases i with rfl | rfl
        · exact ⟨[2, 2], by simp, rfl⟩
        · exact ⟨[3, 2], by simp, rfl⟩
      have ni : z ∉ Inputs .ctr (2 :: x) := fun i => by
        obtain ⟨d, -, rfl⟩ := mem_inputs.mp i
        exact n.1 (List.suffix_cons d _)
      have hz' : (FPT.un .ctr (2 :: x) t).concl z ≠ none := wconcl_un_ne_none_of hz ni h₁.1.2.2
      rcases roots_un h hz' with i | n'
      · simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at i
        rcases i with rfl | rfl
        · exact absurd (List.suffix_refl _) n.2
        · exact .inl ⟨[3], by simp, rfl⟩
      · exact .inr n'
    have out : ∀ z, ¬ x <:+ z → assocMap x z = z := fun z n => stemMap_of_not _ n
    have va : ∀ (w w' : Addr), (∀ m, assocR (w.reverse ++ m) = w'.reverse ++ m) →
        ∀ l : Addr, assocMap x (l ++ (w ++ x)) = l ++ (w' ++ x) := by
      intro w w' pre l
      have g0 : assocR w.reverse = w'.reverse := by simpa using pre []
      change stemMap x assocR (l ++ (w ++ x)) = _
      rw [stemMap_root x assocR w (fun m => by rw [pre, g0]), stemMap_append, g0,
        List.reverse_reverse]
    have a22 := va [2, 2] [2] (fun m => by simp [assocR])
    have a32 := va [3, 2] [2, 3] (fun m => by simp [assocR])
    have a3 := va [3] [3, 3] (fun m => by rcases m with _ | ⟨e, v⟩ <;> simp [assocR])
    have img : ∀ w ∈ ([[2, 2], [3, 2], [3]] : List Addr),
        ∃ w' ∈ ([[2], [2, 3], [3, 3]] : List Addr),
        ∀ l : Addr, assocMap x (l ++ (w ++ x)) = l ++ (w' ++ x) := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨[2], by simp, va [2, 2] [2] (fun m => by simp [assocR])⟩
      · exact ⟨[2, 3], by simp, va [3, 2] [2, 3] (fun m => by simp [assocR])⟩
      · exact ⟨[3, 3], by simp, va [3] [3, 3] (fun m => by
          rcases m with _ | ⟨e, v⟩ <;> simp [assocR])⟩
    have eq := transport_of_table ht mt _ roots
      (fun w hw l => by
        obtain ⟨w', -, u⟩ := img w hw
        rw [u, show w ++ x = [] ++ (w ++ x) from rfl, u]; rfl) out
    have tm : TMap t.concl (assocMap x) := tmap_of_table ht.2 _ roots
      (fun w₁ h₁ w₂ h₂ k => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        have e22 := a22 []
        have e32 := a32 []
        have e3 := a3 []
        simp only [List.nil_append] at e22 e32 e3
        rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
          simp only [e22, e32, e3, suffix_cancel_right] at k <;>
          first | rfl | exact absurd k (by decide))
      (fun w hw => by
        obtain ⟨w', -, u⟩ := img w hw
        rw [show w ++ x = [] ++ (w ++ x) from rfl, u]
        exact List.suffix_append _ _) out
    exact BRep.of_frames C (.un .ctr x (.un .ctr (2 :: x) (.hole 0 none)))
      (.un .ctr x (.un .ctr (3 :: x) (.hole 0 (some (assocMap x)))))
      (hs [t]) rfl (by show FPT.un .ctr x (.un .ctr (3 :: x) (transport (assocMap x) t)) = _
                       rw [← eq]) mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by
        intro i f hi
        simp only [OT.holes, List.mem_singleton, Prod.mk.injEq] at hi
        obtain ⟨rfl, hf⟩ := hi
        cases hf
        exact ⟨ht, mt, tm⟩) hg law hw

/-! ## E and binary D -/

lemma rules_idt (p q : Addr) (A : Formula) : (OT.ofFPT (idt p q A)).rules = 1 := by
  cases A with
  | lit a b => cases b <;> rfl
  | conj | disj => rfl

lemma markFree_idt (p q : Addr) (A : Formula) : (idt p q A).MarkFree := by
  cases A with
  | lit a b => cases b <;> trivial
  | conj | disj => trivial

/-- **E on a conjunction is a bounded replacement of size 4.** -/
theorem brep_eConj {p q : Addr} {A B : Formula} (h : FGood (.ident p q (.conj A B)))
    (C : Context) (mC : C.MarkFree) :
    BRep 4 (C.plug (.ident p q (.conj A B)))
      (C.plug (.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))) := by
  have mr : (FPT.un .or₂ q (.and p (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))).MarkFree :=
    ⟨markFree_idt _ _ _, markFree_idt _ _ _⟩
  exact BRep.of_frames C (.ident p q (.conj A B)) (OT.ofFPT _) (hs []) rfl
    (OT.fill_ofFPT _ mr) mC trivial mr (by simp [OT.InPlace, OT.idx, OT.holes])
    (by simp [OT.rules]) (by simp [OT.ofFPT, OT.rules, rules_idt])
    (by simp [OT.idx, OT.holes]) (by simp [OT.idx]) (by simp) h Rule.eConj.law
    (fun ⟨w⟩ => by obtain ⟨e, -⟩ := (plaw_eConj h).2; exact ⟨e w⟩)

/-- **E on a disjunction is a bounded replacement of size 4.** -/
theorem brep_eDisj {p q : Addr} {A B : Formula} (h : FGood (.ident p q (.disj A B)))
    (C : Context) (mC : C.MarkFree) :
    BRep 4 (C.plug (.ident p q (.disj A B)))
      (C.plug (.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B)))) := by
  have mr : (FPT.un .or₂ p (.and q (idt (0::p) (0::q) A) (idt (1::p) (1::q) B))).MarkFree :=
    ⟨markFree_idt _ _ _, markFree_idt _ _ _⟩
  exact BRep.of_frames C (.ident p q (.disj A B)) (OT.ofFPT _) (hs []) rfl
    (OT.fill_ofFPT _ mr) mC trivial mr (by simp [OT.InPlace, OT.idx, OT.holes])
    (by simp [OT.rules]) (by simp [OT.ofFPT, OT.rules, rules_idt])
    (by simp [OT.idx, OT.holes]) (by simp [OT.idx]) (by simp) h Rule.eDisj.law
    (fun ⟨w⟩ => by obtain ⟨e, -⟩ := (plaw_eDisj h).2; exact ⟨e w⟩)

lemma roots_step {r : URule} {x z : Addr} {t : FPT} (h : FGood (.un r x t))
    (hz : t.concl z ≠ none) (n : ¬ x <:+ z ∧ ¬ z <:+ x) : (FPT.un r x t).concl z ≠ none := by
  have ni : z ∉ Inputs r x := fun i => by
    obtain ⟨d, -, rfl⟩ := mem_inputs.mp i
    exact n.1 (List.suffix_cons d _)
  exact wconcl_un_ne_none_of hz ni h.1.2.2

/-- **Binary D is a bounded replacement of size 4**; its readdressing `dMap` is a
transport of the premise. -/
theorem brep_d {x : Addr} {ρ : FPT}
    (h : FGood (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ)))) (C : Context)
    (mC : C.MarkFree) (mρ : ρ.MarkFree) :
    BRep 4 (C.plug (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) ρ))))
      (C.plug (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x)))))) := by
  have h2 := h.un
  have h3 := h2.un
  have hρ := h3.un
  have roots : ∀ z, ρ.concl z ≠ none →
      (∃ w ∈ ([[0, 3], [1, 3], [0, 2], [1, 2]] : List Addr), z = w ++ x) ∨
        (¬ x <:+ z ∧ ¬ z <:+ x) := by
    intro z hz
    rcases roots_un h3 hz with i | n3
    · simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at i
      rcases i with rfl | rfl
      · exact .inl ⟨[0, 3], by simp, rfl⟩
      · exact .inl ⟨[1, 3], by simp, rfl⟩
    have z3 := roots_step h3 hz n3
    rcases roots_un h2 z3 with i | n2
    · simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at i
      rcases i with rfl | rfl
      · exact .inl ⟨[0, 2], by simp, rfl⟩
      · exact .inl ⟨[1, 2], by simp, rfl⟩
    have z2 := roots_step h2 z3 n2
    rcases roots_un h z2 with i | n
    · simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at i
      rcases i with rfl | rfl
      · exact absurd (List.suffix_refl _) n2.2
      · exact absurd (List.suffix_refl _) n3.2
    · exact .inr n
  have out : ∀ z, ¬ x <:+ z → dMap x z = z := fun z n => stemMap_of_not _ n
  have d02 : ∀ l : Addr, dMap x (l ++ ([0, 2] ++ x)) = l ++ ([2, 0] ++ x) :=
    fun l => dMap_swap x l 0 2 (by decide)
  have d12 : ∀ l : Addr, dMap x (l ++ ([1, 2] ++ x)) = l ++ ([2, 1] ++ x) :=
    fun l => dMap_swap x l 1 2 (by decide)
  have d03 : ∀ l : Addr, dMap x (l ++ ([0, 3] ++ x)) = l ++ ([3, 0] ++ x) :=
    fun l => dMap_swap x l 0 3 (by decide)
  have d13 : ∀ l : Addr, dMap x (l ++ ([1, 3] ++ x)) = l ++ ([3, 1] ++ x) :=
    fun l => dMap_swap x l 1 3 (by decide)
  have img : ∀ w ∈ ([[0, 3], [1, 3], [0, 2], [1, 2]] : List Addr), ∃ w' : Addr,
      ∀ l : Addr, dMap x (l ++ (w ++ x)) = l ++ (w' ++ x) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨_, d03⟩
    · exact ⟨_, d13⟩
    · exact ⟨_, d02⟩
    · exact ⟨_, d12⟩
  have eq := transport_of_table hρ mρ _ roots
    (fun w hw l => by
      obtain ⟨w', u⟩ := img w hw
      rw [u, show w ++ x = [] ++ (w ++ x) from rfl, u]; rfl) out
  have tm : TMap ρ.concl (dMap x) := tmap_of_table hρ.2 _ roots
    (fun w₁ h₁ w₂ h₂ k => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      have e02 := d02 []
      have e12 := d12 []
      have e03 := d03 []
      have e13 := d13 []
      simp only [List.nil_append] at e02 e12 e03 e13
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        simp only [e02, e12, e03, e13, suffix_cancel_right] at k <;>
        first | rfl | exact absurd k (by decide))
    (fun w hw => by
      obtain ⟨w', u⟩ := img w hw
      rw [show w ++ x = [] ++ (w ++ x) from rfl, u]
      exact List.suffix_append _ _) out
  have mr : (FPT.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (ρ.readdress (dMap x))))).MarkFree :=
    (markFree_readdress _ _).mpr mρ
  exact BRep.of_frames C (.un .ctr x (.un .or₂ (2::x) (.un .or₂ (3::x) (.hole 0 none))))
    (.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (.hole 0 (some (dMap x)))))) (hs [ρ]) rfl
    (by show FPT.un .or₂ x (.un .ctr (0::x) (.un .ctr (1::x) (transport (dMap x) ρ))) = _
        rw [← eq]) mC mρ mr
    (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
    (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
    (by
      intro i f hi
      simp only [OT.holes, List.mem_singleton, Prod.mk.injEq] at hi
      obtain ⟨rfl, hf⟩ := hi
      cases hf
      exact ⟨hρ, mρ, tm⟩) h Rule.d.law
    (fun ⟨w⟩ => by obtain ⟨e, -⟩ := (plaw_d h).2; exact ⟨e w⟩)

/-! ## The O-moves -/

/-- Every O-move (O1–O5, with O2 on any formula and O5 also on compound identities)
has the frames of a bounded replacement of size 4, for any (S3) given by the law. -/
theorem Garbage.brepBy {S3 : FPT → FPT → Prop} {l r : FPT} (g : Garbage l r)
    (h : FGood l) (C : Context) (mC : C.MarkFree) (ml : l.MarkFree)
    (k : r.WF → r.MarkFree → Iso l r → S3 l r) : BRepBy S3 4 (C.plug l) (C.plug r) := by
  have law := g.law
  have mr : r.MarkFree := by
    cases g <;> first
      | exact (markFree_readdress _ _).mpr ml
      | (cases ‹Bool› <;> simp_all [FPT.MarkFree, axAt, idAt])
      | simp_all [FPT.MarkFree]
  cases g with
  | @o2 x A p d c bc =>
    have hW : FGood (FPT.wk (d::x) A p) := h.un
    have hp : FGood p := hW.wk
    have mp : p.MarkFree := ml
    have roots : ∀ z, p.concl z ≠ none → (∃ w ∈ ([[c]] : List Addr), z = w ++ x) ∨
        (¬ x <:+ z ∧ ¬ z <:+ x) := by
      intro z hz
      have nd : z ≠ d :: x := fun e => hz (e ▸ hW.1.2)
      have hz' : (FPT.wk (d::x) A p).concl z ≠ none := by simpa [FPT.concl, addRoot, nd] using hz
      rcases roots_un h hz' with i | n
      · left
        simp only [Inputs, URule.digits, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at i
        refine ⟨[c], by simp, ?_⟩
        rcases bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases i with rfl | rfl <;> simp_all
      · exact .inr n
    have out : ∀ z, ¬ x <:+ z → dropCopy x c z = z := fun z n => drop_out n
    have dc : ∀ l : Addr, dropCopy x c (l ++ ([c] ++ x)) = l ++ ([] ++ x) :=
      fun l => drop_append x c l
    have eq := transport_of_table hp mp _ roots
      (fun w hw l => by
        simp only [List.mem_singleton] at hw
        subst hw
        rw [dc, show [c] ++ x = [] ++ ([c] ++ x) from rfl, dc]; rfl) out
    have tm : TMap p.concl (dropCopy x c) := tmap_of_table hp.2 _ roots
      (fun w₁ h₁ w₂ h₂ _ => by
        simp only [List.mem_singleton] at h₁ h₂
        rw [h₁, h₂])
      (fun w hw => by
        simp only [List.mem_singleton] at hw
        subst hw
        rw [show [c] ++ x = [] ++ ([c] ++ x) from rfl, dc]
        exact List.suffix_refl _) out
    exact BRepBy.of_frames C (.un .ctr x (.wk (d::x) A (.hole 0 none)))
      (.hole 0 (some (dropCopy x c))) (hs [p]) rfl
      (by show transport (dropCopy x c) p = _; rw [← eq]) mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes])
      (by
        intro i f hi
        simp only [OT.holes, List.mem_singleton, Prod.mk.injEq] at hi
        obtain ⟨rfl, hf⟩ := hi
        cases hf
        exact ⟨hp, mp, tm⟩) h law k
  | @ww x y A B p =>
    exact BRepBy.of_frames C (.wk y B (.wk x A (.hole 0 none))) (.wk x A (.wk y B (.hole 0 none))) (hs [p]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @wun x y A r p _ =>
    exact BRepBy.of_frames C (.un r x (.wk y A (.hole 0 none))) (.wk y A (.un r x (.hole 0 none))) (hs [p]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @wmixL x A p q =>
    exact BRepBy.of_frames C (.mix (.wk x A (.hole 0 none)) (.hole 1 none)) (.wk x A (.mix (.hole 0 none) (.hole 1 none))) (hs [p, q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @wmixR x A p q =>
    exact BRepBy.of_frames C (.mix (.hole 0 none) (.wk x A (.hole 1 none))) (.wk x A (.mix (.hole 0 none) (.hole 1 none))) (hs [p, q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @wandL x y A p q _ =>
    exact BRepBy.of_frames C (.and x (.wk y A (.hole 0 none)) (.hole 1 none)) (.wk y A (.and x (.hole 0 none) (.hole 1 none))) (hs [p, q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @wandR x y B p q _ =>
    exact BRepBy.of_frames C (.and x (.hole 0 none) (.wk y B (.hole 1 none))) (.wk y B (.and x (.hole 0 none) (.hole 1 none))) (hs [p, q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o3a x A p =>
    exact BRepBy.of_frames C (.un .or₂ x (.wk (0::x) A (.hole 0 none))) (.un (.or₁ A) x (.hole 0 none)) (hs [p]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o3b x B p =>
    exact BRepBy.of_frames C (.un .or₂ x (.wk (1::x) B (.hole 0 none))) (.un (.or₀ B) x (.hole 0 none)) (hs [p]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o3c x A B p =>
    exact BRepBy.of_frames C (.un (.or₀ B) x (.wk (0::x) A (.hole 0 none))) (.wk x (.disj A B) (.hole 0 none)) (hs [p]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o3d x A B p =>
    exact BRepBy.of_frames C (.un (.or₁ A) x (.wk (1::x) B (.hole 0 none))) (.wk x (.disj A B) (.hole 0 none)) (hs [p]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o4 x A B p q =>
    exact BRepBy.of_frames C (.and x (.wk (0::x) A (.hole 0 none)) (.wk (1::x) B (.hole 1 none))) (.wk x (.conj A B) (.mix (.hole 0 none) (.hole 1 none))) (hs [p, q]) rfl rfl mC ml mr
      (by simp [OT.InPlace, OT.idx, OT.holes]) (by simp [OT.rules]) (by simp [OT.rules]) (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o5R x y A p b n =>
    exact BRepBy.of_frames C (.and x (.wk (0::x) A (.hole 0 none)) (OT.ofFPT (axAt (1::x) y n b)))
      (.wk x (.conj A (lit n b)) (.wk y (lit n (!b)) (.hole 0 none))) (hs [p])
      (by cases b <;> rfl) rfl mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes])
      (by cases b <;> simp [OT.rules, OT.ofFPT, axAt]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o5L x y B q b n =>
    exact BRepBy.of_frames C (.and x (OT.ofFPT (axAt (0::x) y n b)) (.wk (1::x) B (.hole 0 none)))
      (.wk x (.conj (lit n b) B) (.wk y (lit n (!b)) (.hole 0 none))) (hs [q])
      (by cases b <;> rfl) rfl mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes])
      (by cases b <;> simp [OT.rules, OT.ofFPT, axAt]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o5Rid x y A C' p b =>
    exact BRepBy.of_frames C (.and x (.wk (0::x) A (.hole 0 none)) (OT.ofFPT (idAt (1::x) y C' b)))
      (.wk x (.conj A (cond b C'.dual C')) (.wk y (cond b C' C'.dual) (.hole 0 none))) (hs [p])
      (by cases b <;> rfl) rfl mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes])
      (by cases b <;> simp [OT.rules, OT.ofFPT, idAt]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k
  | @o5Lid x y B C' q b =>
    exact BRepBy.of_frames C (.and x (OT.ofFPT (idAt (0::x) y C' b)) (.wk (1::x) B (.hole 0 none)))
      (.wk x (.conj (cond b C'.dual C') B) (.wk y (cond b C' C'.dual) (.hole 0 none))) (hs [q])
      (by cases b <;> rfl) rfl mC ml mr (by simp [OT.InPlace, OT.idx, OT.holes])
      (by cases b <;> simp [OT.rules, OT.ofFPT, idAt]) (by simp [OT.rules])
      (by simp [OT.idx, OT.holes]) (by simp [OT.idx, OT.holes]) (by simp [OT.holes]) h law k

/-- **Every O-move is a bounded replacement of size 4**, provided the right side keeps
a wire when the left side has one. The proviso holds for O1–O4, where both sides
have the same wires (`Garbage.keepsWire`). For O5 it says that the hole has a wire;
without one the instance is not a step (`o5_star_not_brep`). -/
theorem Garbage.brep {l r : FPT} (g : Garbage l r) (h : FGood l) (C : Context)
    (mC : C.MarkFree) (ml : l.MarkFree) (hw : Nonempty l.Wire → Nonempty r.Wire) :
    BRep 4 (C.plug l) (C.plug r) :=
  g.brepBy h C mC ml fun w mr a => hubIso_of_iso_mf h.1 w ml mr a (wireFun hw)

/-- **Every O-move is a step of the repaired notion**, with `Iso` in (S3), with no
proviso. -/
theorem Garbage.brepIso {l r : FPT} (g : Garbage l r) (h : FGood l) (C : Context)
    (mC : C.MarkFree) (ml : l.MarkFree) : BRepIso 4 (C.plug l) (C.plug r) :=
  g.brepBy h C mC ml fun _ _ a => a

/-- **The proviso of `Garbage.brep` fails only in O5 with a wireless hole.** Either
the right side keeps a wire whenever the left side has one, or the redex is a
conjunction with a weakened premise `p` without wires, and the reduct has no
wire. -/
theorem Garbage.keepsWire {l r : FPT} (g : Garbage l r) :
    (Nonempty l.Wire → Nonempty r.Wire) ∨
      ∃ (x : Addr) (A : Formula) (p a : FPT), IsEmpty p.Wire ∧ IsEmpty r.Wire ∧
        (l = .and x (.wk (0::x) A p) a ∨ l = .and x a (.wk (1::x) A p)) := by
  cases g with
  | o2 => exact .inl fun ⟨w⟩ => ⟨(FPT.readdressWire _ _).symm w⟩
  | ww | wun | o3a | o3b | o3c | o3d => exact .inl fun ⟨w⟩ => ⟨w⟩
  | wmixL | wmixR | wandL | wandR | o4 => exact .inl fun ⟨w⟩ => ⟨w⟩
  | @o5R x y A p b n | @o5Rid x y A C' p b =>
    by_cases e : Nonempty p.Wire
    · exact .inl fun _ => e
    · have ie : IsEmpty p.Wire := not_nonempty_iff.mp e
      exact .inr ⟨x, A, p, _, ie, ie, .inl rfl⟩
  | @o5L x y B q b n | @o5Lid x y B C' q b =>
    by_cases e : Nonempty q.Wire
    · exact .inl fun _ => e
    · have ie : IsEmpty q.Wire := not_nonempty_iff.mp e
      exact .inr ⟨x, B, q, _, ie, ie, .inr rfl⟩

end PWS.LKStar.Weak.Full
