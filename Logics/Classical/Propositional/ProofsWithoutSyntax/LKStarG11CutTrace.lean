import ProofsWithoutSyntax.LKStarHughesThread
import ProofsWithoutSyntax.LKStarHughesTiming

/-!
# Where the links of a result come from

Let E be a coupling with one cut c. In a run of Hughes's procedure from E every link is
made of links of E that meet at leaves of the cut formula. `Trace` records for every end
the end of E it stands for, and for every link the links of E it passes through. Every
step keeps such a record, whenever garbage is collected.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Ports (flip)
open Graph (litLabel)

variable {Γ Δ Θ : ASeq} {c d : Addr} {p q r : Path} {s t o : Bool}

/-! ## The addresses of the later cuts -/

/-- The cut on the part of the cut formula at the path q. -/
def place (c : Addr) (q : Path) : Addr := (q.map fun b => if b then 1 else 0).reverse ++ c

@[simp] lemma place_nil : place c [] = c := rfl

lemma place_snoc (b : Bool) : place c (q ++ [b]) = child (place c q) b := by simp [place]

lemma place_inj (h : place c p = place c q) : p = q := by
  have h := List.reverse_injective (List.append_cancel_right h)
  exact List.map_injective_iff.mpr (by intro a b; cases a <;> cases b <;> simp) h

lemma place_prefix (h : q <+: p) : place c q <:+ place c p := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨(r.map fun b => if b then 1 else 0).reverse,by simp [place]⟩

/-! ## Records -/

/-- No pending cut covers the leaf p of the cut formula. -/
def Gone (c : Addr) (cuts : Finset Addr) (p : Path) : Prop := ∀ q, q <+: p → place c q ∉ cuts

namespace Linking

variable {E : Linking Θ} {X : Linking Γ} {Y : Linking Δ} {cuts cuts' : Finset Addr}
  {g : Token X.ι → Token E.ι} {seg : X.ι → Set E.ι}

/-- Names of links that agree if two links meet at a leaf of the cut c. -/
def Meets (E : Linking Θ) (c : Addr) (ν : E.ι → ℕ) : Prop := ∀ ⦃u v : Token E.ι⦄ ⦃s p⦄,
  E.loc u = (c,s :: p) → E.loc v = (c,(!s) :: p) → ν u.1 = ν v.1

/-- The end w stands for the end g w of E, and the link k passes through the links seg k. -/
structure Trace (E : Linking Θ) (c : Addr) (X : Linking Γ) (cuts : Finset Addr)
    (g : Token X.ι → Token E.ι) (seg : X.ι → Set E.ι) : Prop where
  ctx : ∀ w, (X.loc w).1 ∉ cuts → (E.loc (g w)).1 ≠ c ∧ X.loc w = E.loc (g w)
  cut : ∀ w, (X.loc w).1 ∈ cuts → ∃ q s p, X.loc w = (place c q,s :: p) ∧
    E.loc (g w) = (c,s :: (q ++ p))
  adj : ∀ u v, (X.loc u).1 ∉ cuts → X.C.Adj u v → E.C.Adj (g u) (g v)
  own : ∀ w, (g w).1 ∈ seg w.1
  ends : ∀ k x, x ∈ seg k → ∀ b, (∃ r, g (k,r) = (x,b)) ∨ ∃ s p, E.loc (x,b) = (c,s :: p) ∧
    Gone c cuts p ∧ ∃ y, E.loc y = (c,(!s) :: p) ∧ y.1 ∈ seg k
  same : ∀ ν, E.Meets c ν → ∀ k, ∀ x ∈ seg k, ∀ y ∈ seg k, ν x = ν y

namespace Trace

/-- An end that is not at a leaf of a finished cut is still the end of its own link. -/
lemma flips (T : E.Trace c X cuts g seg) {w : Token X.ι}
    (h : ∀ s p, E.loc (flip (g w)) = (c,s :: p) → ¬ Gone c cuts p) : g (flip w) = flip (g w) := by
  rcases T.ends w.1 (g w).1 (T.own w) (!(g w).2) with ⟨r,e⟩|⟨s,p,e,n,_⟩
  · have : r ≠ w.2 := by
      rintro rfl
      have := congrArg Prod.snd e
      simp at this
    have : r = !w.2 := by cases r <;> cases h : w.2 <;> simp_all
    subst this
    exact e
  · exact (h s p e n).elim

lemma flips_ctx (T : E.Trace c X cuts g seg) {w : Token X.ι} (h : (E.loc (flip (g w))).1 ≠ c) :
    g (flip w) = flip (g w) := T.flips fun _ _ e => (h (congrArg Prod.fst e)).elim

lemma at_cut (T : E.Trace c X cuts g seg) {w : Token X.ι} (h : (X.loc w).1 ∈ cuts) :
    (E.loc (g w)).1 = c := by
  obtain ⟨_,_,_,_,e⟩ := T.cut w h; rw [e]

lemma ctx_iff (T : E.Trace c X cuts g seg) {w : Token X.ι} :
    (X.loc w).1 ∉ cuts ↔ (E.loc (g w)).1 ≠ c :=
  ⟨fun h => (T.ctx w h).1,fun h m => h (T.at_cut m)⟩

lemma start {A : Formula} (h : Θ c = some (conj A A.dual)) :
    E.Trace c E {c} id fun k => {k} where
  ctx := fun w h => ⟨fun e => h (Finset.mem_singleton.mpr e),rfl⟩
  cut := fun w m => by
    have m := Finset.mem_singleton.mp m
    obtain ⟨p,e,t⟩ := (E.leaf w).at_root h m
    obtain ⟨s,q,rfl,_⟩ := spot_conj.mp t
    exact ⟨[],s,q,e,e⟩
  adj := fun _ _ _ e => e
  own := fun _ => rfl
  ends := fun k x m b => .inl ⟨b,by obtain rfl := m; rfl⟩
  same := fun ν _ k x hx y hy => by obtain rfl := hx; obtain rfl := hy; rfl

end Trace

/-- The ends of Y outside the cuts stand for ends of X outside the cuts. -/
structure Carry (X : Linking Γ) (cuts : Finset Addr) (Y : Linking Δ) (cuts' : Finset Addr)
    (old : Token Y.ι → Token X.ι) : Prop where
  ctx : ∀ u, (Y.loc u).1 ∉ cuts' → (X.loc (old u)).1 ∉ cuts ∧ Y.loc u = X.loc (old u)
  adj : ∀ u v, (Y.loc u).1 ∉ cuts' → Y.C.Adj u v → X.C.Adj (old u) (old v)
  flip : ∀ u, old (flip u) = flip (old u) ∨ (X.loc (flip (old u))).1 ∈ cuts

/-! ## Deletion and renaming -/

lemma Trace.pull (T : E.Trace c X cuts g seg) (f : Y.ι → X.ι)
    (loc : ∀ u, Y.loc u = X.loc (f u.1,u.2))
    (adj : ∀ u v, Y.C.Adj u v → X.C.Adj (f u.1,u.2) (f v.1,v.2)) :
    E.Trace c Y cuts (fun u => g (f u.1,u.2)) (fun k => seg (f k)) ∧
      X.Carry cuts Y cuts fun u => (f u.1,u.2) := by
  refine ⟨⟨fun w h => ?_,fun w h => ?_,fun u v h e => ?_,fun w => T.own (f w.1,w.2),
    fun k x m b => T.ends _ x m b,fun ν h k => T.same ν h _⟩,
    ⟨fun u h => ⟨by rwa [← loc],loc u⟩,fun u v _ e => adj u v e,fun u => .inl rfl⟩⟩
  · rw [loc] at h ⊢; exact T.ctx _ h
  · rw [loc] at h ⊢; exact T.cut _ h
  · rw [loc] at h; exact T.adj _ _ h (adj u v e)

/-! ## The compound step -/

/-- Y is X after the compound step at d. The link k comes from the link (h k).1 in the
projection (h k).2. -/
structure Opens (X : Linking Γ) (Y : Linking Δ) (d : Addr) (o : Bool)
    (h : Y.ι → X.ι × Option Bool) : Prop where
  inj : Function.Injective h
  part : ∀ k, X.table.Part d o (h k)
  loc : ∀ u, Y.loc u = move d (X.loc ((h u.1).1,u.2))
  adj : ∀ u v, Y.C.Adj u v ↔ (X.table.compound d).adj (h u.1,u.2) (h v.1,v.2) = true
  deep : ∀ u, Deep d (X.loc u)

lemma opens_of (h : Y.Shows ((X.table.compound d).pick
    (Subtype.val : {q // X.table.Part d o q} → _))) (e : ∀ u, Deep d (X.loc u)) :
    ∃ h, X.Opens Y d o h := by
  obtain ⟨f,adj,loc⟩ := h
  refine ⟨fun k => (f.symm k).val,fun a b k => f.symm.injective (Subtype.ext k),
    fun k => (f.symm k).property,fun u => ?_,fun u v => ?_,e⟩
  · have := loc (f.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  · have := adj (f.symm u.1,u.2) (f.symm v.1,v.2)
    simp only [Equiv.apply_symm_apply] at this
    exact this

namespace Opens

variable {h : Y.ι → X.ι × Option Bool}

lemma place_off (O : X.Opens Y d o h) {u : Token Y.ι} (n : (X.loc ((h u.1).1,u.2)).1 ≠ d) :
    Y.loc u = X.loc ((h u.1).1,u.2) := by rw [O.loc,move_off n]

lemma place_at (O : X.Opens Y d o h) {u : Token Y.ι} (n : (X.loc ((h u.1).1,u.2)).1 = d) :
    ∃ a b p, X.loc ((h u.1).1,u.2) = (d,a :: b :: p) ∧ Y.loc u = (child d b,a :: p) := by
  rcases O.deep ((h u.1).1,u.2) with a|⟨a,b,p,e⟩
  · exact (a.1 n).elim
  · exact ⟨a,b,p,e,by rw [O.loc,e,move_at]⟩

/-- Outside the new cuts an edge joins ends in the same projection. -/
lemma edge (O : X.Opens Y d o h) {u v : Token Y.ι} (n : ∀ b, (Y.loc u).1 ≠ child d b) :
    Y.C.Adj u v ↔ (h u.1).2 = (h v.1).2 ∧ X.C.Adj ((h u.1).1,u.2) ((h v.1).1,v.2) := by
  rw [O.adj]
  change (if (h u.1).2 = (h v.1).2 then _ else decide _) = true ↔ _
  split
  · next e => exact ⟨fun k => ⟨e,of_decide_eq_true k⟩,fun k => decide_eq_true k.2⟩
  · next e =>
    refine iff_of_false (fun k => ?_) fun k => e k.1
    obtain ⟨-,k⟩ := of_decide_eq_true k
    change (move d (X.loc ((h u.1).1,u.2))).1 = 0 :: d ∨
      (move d (X.loc ((h u.1).1,u.2))).1 = 1 :: d at k
    rw [← O.loc] at k
    exact k.elim (n false) (n true)

end Opens

lemma gone_open (h : d = place c q) (m : d ∈ cuts)
    (e : cuts' = Insert.insert (0 :: d) (Insert.insert (1 :: d) (cuts.erase d))) (n : Gone c cuts p) :
    Gone c cuts' p := by
  intro r k a
  have below (b : Bool) (e : place c r = child d b) : False := by
    rw [h,← place_snoc] at e
    obtain rfl := place_inj e
    exact n q ((List.prefix_append q [b]).trans k) (h ▸ m)
  rw [e,Finset.mem_insert,Finset.mem_insert] at a
  rcases a with a|a|a
  · exact below false a
  · exact below true a
  · exact n r k (Finset.mem_of_mem_erase a)

theorem Trace.opens (T : E.Trace c X cuts g seg) {h : Y.ι → X.ι × Option Bool}
    (O : X.Opens Y d o h) (m : d ∈ cuts) (hd : ∃ q, d = place c q)
    (e : cuts' = Insert.insert (0 :: d) (Insert.insert (1 :: d) (cuts.erase d))) :
    E.Trace c Y cuts' (fun u => g ((h u.1).1,u.2)) (fun k => seg (h k).1) ∧
      X.Carry cuts Y cuts' fun u => ((h u.1).1,u.2) := by
  obtain ⟨q₀,hq⟩ := hd
  have new (b : Bool) : child d b ∈ cuts' := by rw [e]; cases b <;> simp
  have stay {z} (n : z ≠ d) (k : z ∈ cuts) : z ∈ cuts' := by rw [e]; simp [n,k]
  -- an end outside the new cuts was outside the old ones
  have out (u : Token Y.ι) (n : (Y.loc u).1 ∉ cuts') :
      (X.loc ((h u.1).1,u.2)).1 ∉ cuts ∧ Y.loc u = X.loc ((h u.1).1,u.2) := by
    by_cases k : (X.loc ((h u.1).1,u.2)).1 = d
    · obtain ⟨a,b,p,_,f⟩ := O.place_at k
      exact (n (by rw [f]; exact new b)).elim
    · have f := O.place_off k
      exact ⟨fun i => n (by rw [f]; exact stay k i),f⟩
  have carry : X.Carry cuts Y cuts' fun u => ((h u.1).1,u.2) :=
    ⟨out,fun u v n a => ((O.edge fun b k => n (k ▸ new b)).mp a).2,fun u => .inl rfl⟩
  refine ⟨⟨fun w n => ?_,fun w n => ?_,fun u v n a => ?_,fun w => T.own ((h w.1).1,w.2),
    fun k x i b => ?_,fun ν i k => T.same ν i _⟩,carry⟩
  · obtain ⟨a,f⟩ := out w n
    rw [f]; exact T.ctx _ a
  · by_cases k : (X.loc ((h w.1).1,w.2)).1 = d
    · obtain ⟨a,b,p,f,f'⟩ := O.place_at k
      obtain ⟨q,s,r,i,j⟩ := T.cut ((h w.1).1,w.2) (by rw [k]; exact m)
      rw [f] at i
      obtain ⟨i,i'⟩ := Prod.mk.inj i
      obtain ⟨rfl,rfl⟩ := List.cons.inj i'
      refine ⟨q ++ [b],a,p,?_,?_⟩
      · obtain rfl := ‹d = place c q›; rw [f',place_snoc]
      · rw [j]; simp
    · have f := O.place_off k
      have live : (X.loc ((h w.1).1,w.2)).1 ∈ cuts := by
        rw [f,e,Finset.mem_insert,Finset.mem_insert] at n
        rcases O.deep ((h w.1).1,w.2) with a|⟨a,b,p,i⟩
        · rcases n with n|n|n
          · exact (a.2 false n).elim
          · exact (a.2 true n).elim
          · exact Finset.mem_of_mem_erase n
        · exact (k (congrArg Prod.fst i)).elim
      rw [f]; exact T.cut _ live
  · exact T.adj _ _ (out u n).1 (carry.adj u v n a)
  · rcases T.ends _ x i b with ⟨r,i⟩|⟨s,p,i,j,k⟩
    · exact .inl ⟨r,i⟩
    · exact .inr ⟨s,p,i,gone_open hq m e j,k⟩

/-! ## The literal step -/

/-- The end of X that an end of a fused link stands for. -/
def former (X : Linking Γ) (d : Addr) (h : X.ι ⊕ X.ι × X.ι) (b : Bool) : Token X.ι :=
  old (X.table.source d (h,b))

/-- Y is X after the step at the literal cut d. -/
structure Fuses (X : Linking Γ) (Y : Linking Δ) (d : Addr) (t : Bool)
    (h : Y.ι → X.ι ⊕ X.ι × X.ι) : Prop where
  inj : Function.Injective h
  slot : ∀ k, X.table.Slot d t (h k)
  loc : ∀ u, Y.loc u = X.loc (X.former d (h u.1) u.2)
  adj : ∀ u v, Y.C.Adj u v ↔
    X.table.sheet (X.table.source d (h u.1,u.2)) (X.table.source d (h v.1,v.2)) = true
  side : ∀ u v, (X.loc u).1 = d → (X.loc v).1 = d → u.2 ≠ v.2 →
    ∃ s, X.loc u = (d,[s]) ∧ X.loc v = (d,[!s])
  tone : ∀ u v, (X.loc u).1 = d → (X.loc v).1 = d → u.2 = v.2 →
    ∃ s, X.loc u = (d,[s]) ∧ X.loc v = (d,[s])

lemma literal_sign {x : ℕ} (k : Γ d = some (conj (lit x s) (lit x (!s)))) (u : Token X.ι)
    (e : (X.loc u).1 = d) : ∃ b, X.loc u = (d,[b]) ∧ u.2 = cond b (!s) s := by
  obtain ⟨p,l,a⟩ := (X.leaf u).at_root k e
  obtain ⟨b,q,rfl,a⟩ := spot_conj.mp a
  cases b <;> cases q <;> first | exact a.elim | skip
  all_goals
    refine ⟨_,l,?_⟩
    revert a
    simp only [cond,Spot,litLabel]
    cases u.2 <;> cases s <;> simp

lemma literal_side {x : ℕ} (k : Γ d = some (conj (lit x s) (lit x (!s)))) (u v : Token X.ι)
    (hu : (X.loc u).1 = d) (hv : (X.loc v).1 = d) (n : u.2 ≠ v.2) :
    ∃ s, X.loc u = (d,[s]) ∧ X.loc v = (d,[!s]) := by
  obtain ⟨a,ha,ea⟩ := literal_sign k u hu
  obtain ⟨b,hb,eb⟩ := literal_sign k v hv
  refine ⟨a,ha,?_⟩
  rw [hb]
  cases a <;> cases b <;> simp_all

lemma literal_tone {x : ℕ} (k : Γ d = some (conj (lit x s) (lit x (!s)))) (u v : Token X.ι)
    (hu : (X.loc u).1 = d) (hv : (X.loc v).1 = d) (n : u.2 = v.2) :
    ∃ s, X.loc u = (d,[s]) ∧ X.loc v = (d,[s]) := by
  obtain ⟨a,ha,ea⟩ := literal_sign k u hu
  obtain ⟨b,hb,eb⟩ := literal_sign k v hv
  refine ⟨a,ha,?_⟩
  rw [hb]
  cases a <;> cases b <;> cases s <;> simp_all

lemma fuses_of {x : ℕ} (k : Γ d = some (conj (lit x s) (lit x (!s))))
    (h : Y.Shows ((X.table.literal d).pick (Subtype.val : {q // X.table.Slot d t q} → _))) :
    ∃ h, X.Fuses Y d t h := by
  obtain ⟨f,adj,loc⟩ := h
  refine ⟨fun k => (f.symm k).val,fun a b k => f.symm.injective (Subtype.ext k),
    fun k => (f.symm k).property,fun u => ?_,fun u v => ?_,literal_side k,literal_tone k⟩
  · have := loc (f.symm u.1,u.2)
    simp only [Equiv.apply_symm_apply] at this
    refine this.trans ?_
    change Sum.elim X.loc (fun q : X.ι × Token X.ι => X.loc q.2) _ = X.loc (old _)
    generalize X.table.source d _ = w
    cases w <;> rfl
  · have := adj (f.symm u.1,u.2) (f.symm v.1,v.2)
    simp only [Equiv.apply_symm_apply] at this
    exact this

lemma former_inl {k : X.ι} {b : Bool} : X.former d (.inl k) b = (k,b) := rfl

lemma former_at {k l : X.ι} {b : Bool} (h : (X.loc (l,b)).1 = d) :
    X.table.source d (.inr (k,l),b) = .inl (k,b) := ite_eq_left h

lemma former_off {k l : X.ι} {b : Bool} (h : (X.loc (l,b)).1 ≠ d) :
    X.table.source d (.inr (k,l),b) = .inr (k,(l,b)) := ite_eq_right h

/-- The links of E that a fused link passes through. -/
def chain (X : Linking Γ) (d : Addr) (t : Bool) (seg : X.ι → Set E.ι) :
    X.ι ⊕ X.ι × X.ι → Set E.ι
  | .inl k => seg k
  | .inr (k,l) => {x | x ∈ seg l ∨ (X.loc (l,!t)).1 = d ∧ x ∈ seg k}

lemma bool_split (t b : Bool) : b = t ∨ b = !t := by cases b <;> cases t <;> simp

namespace Fuses

variable {h : Y.ι → X.ι ⊕ X.ι × X.ι}

/-- No end of the fused coupling is at the cut. -/
lemma off (F : X.Fuses Y d t h) (k : Y.ι) (b : Bool) : (X.loc (X.former d (h k) b)).1 ≠ d := by
  have s := F.slot k
  revert s
  generalize h k = w
  rcases w with k|⟨k,l⟩
  · rintro ⟨a,a'⟩
    rcases bool_split t b with rfl|rfl
    · exact a
    · exact a'
  · rintro ⟨-,a,a'⟩
    by_cases e : (X.loc (l,b)).1 = d
    · unfold former
      rw [former_at e]
      rcases bool_split t b with rfl|rfl
      · exact (a' e).elim
      · exact a
    · unfold former
      rw [former_off e]; exact e

end Fuses

lemma gone_erase (n : Gone c cuts p) : Gone c (cuts.erase d) p :=
  fun q k m => n q k (Finset.mem_of_mem_erase m)

theorem Trace.fuses (T : E.Trace c X cuts g seg) {h : Y.ι → X.ι ⊕ X.ι × X.ι}
    (F : X.Fuses Y d t h) (m : d ∈ cuts) (clear : ∀ z ∈ cuts, z <:+ d → d = z) :
    E.Trace c Y (cuts.erase d) (fun u => g (X.former d (h u.1) u.2))
        (fun k => chain X d t seg (h k)) ∧
      X.Carry cuts Y (cuts.erase d) fun u => X.former d (h u.1) u.2 := by
  have iff_ (u : Token Y.ι) : (Y.loc u).1 ∈ cuts.erase d ↔
      (X.loc (X.former d (h u.1) u.2)).1 ∈ cuts := by
    rw [F.loc,Finset.mem_erase]
    exact and_iff_right (F.off u.1 u.2)
  have ground {u v : Token Y.ι} (a : Y.C.Adj u v) :
      X.C.Adj (X.former d (h u.1) u.2) (X.former d (h v.1) v.2) :=
    of_decide_eq_true (sheet_old ((F.adj u v).mp a))
  -- two ends at d stand for the two sides of one leaf, which is finished now
  have meet {u v : Token X.ι} (hu : (X.loc u).1 = d) (hv : (X.loc v).1 = d) (n : u.2 ≠ v.2) :
      ∃ s q, E.loc (g u) = (c,s :: q) ∧ E.loc (g v) = (c,(!s) :: q) ∧
        Gone c (cuts.erase d) q := by
    obtain ⟨s,a,b⟩ := F.side u v hu hv n
    obtain ⟨q,s₁,p₁,e₁,f₁⟩ := T.cut u (by rw [hu]; exact m)
    obtain ⟨q',s₂,p₂,e₂,f₂⟩ := T.cut v (by rw [hv]; exact m)
    rw [a] at e₁
    rw [b] at e₂
    obtain ⟨i,j⟩ := Prod.mk.inj e₁
    obtain ⟨i',j'⟩ := Prod.mk.inj e₂
    obtain ⟨rfl,rfl⟩ := List.cons.inj j
    obtain ⟨rfl,rfl⟩ := List.cons.inj j'
    obtain rfl := place_inj (i.symm.trans i')
    refine ⟨s,q,by rw [f₁]; simp,by rw [f₂]; simp,fun r k l => ?_⟩
    obtain ⟨n,l⟩ := Finset.mem_erase.mp l
    exact n (clear _ l (i ▸ place_prefix k)).symm
  have carry : X.Carry cuts Y (cuts.erase d) fun u => X.former d (h u.1) u.2 := by
    refine ⟨fun u n => ⟨fun k => n ((iff_ u).mpr k),F.loc u⟩,fun u v _ a => ground a,fun u => ?_⟩
    have s := F.slot u.1
    change X.former d (h u.1) (!u.2) = flip (X.former d (h u.1) u.2) ∨ _
    revert s
    generalize h u.1 = w
    generalize u.2 = b
    rcases w with k|⟨k,l⟩
    · exact fun _ => .inl rfl
    · rintro ⟨a,a₁,a₂⟩
      by_cases e : (X.loc (l,!t)).1 = d
      · right
        rcases bool_split t b with rfl|rfl
        · unfold former
          rw [former_off a₂]
          exact (congrArg (· ∈ cuts) e).mpr m
        · unfold former
          rw [former_at e]
          change (X.loc (k,!!t)).1 ∈ cuts
          rw [Bool.not_not]
          exact (congrArg (· ∈ cuts) a).mpr m
      · left
        have all (b) : (X.loc (l,b)).1 ≠ d := by
          rcases bool_split t b with rfl|rfl
          · exact a₂
          · exact e
        unfold former
        rw [former_off (all _),former_off (all _)]; rfl
  refine ⟨⟨fun w n => ?_,fun w n => ?_,fun u v n a => ?_,fun w => ?_,fun k x i b => ?_,
    fun ν i k x hx y hy => ?_⟩,carry⟩
  · rw [F.loc]; exact T.ctx _ fun k => n ((iff_ w).mpr k)
  · rw [F.loc]; exact T.cut _ ((iff_ w).mp n)
  · exact T.adj _ _ (fun k => n ((iff_ u).mpr k)) (ground a)
  · have s := F.slot w.1
    revert s
    generalize h w.1 = z
    generalize w.2 = b
    rcases z with k|⟨k,l⟩
    · exact fun _ => T.own (k,b)
    · rintro ⟨-,-,a₂⟩
      by_cases e : (X.loc (l,b)).1 = d
      · obtain rfl : b = !t := (bool_split t b).resolve_left fun r => a₂ (r ▸ e)
        unfold former
        rw [former_at e]
        exact .inr ⟨e,T.own (k,!t)⟩
      · unfold former
        rw [former_off e]
        exact .inl (T.own (l,b))
  · have s := F.slot k
    change x ∈ chain X d t seg (h k) at i
    change (∃ r, g (X.former d (h k) r) = (x,b)) ∨ ∃ s p, E.loc (x,b) = (c,s :: p) ∧ _ ∧
      ∃ y, E.loc y = _ ∧ y.1 ∈ chain X d t seg (h k)
    revert s i
    generalize h k = z
    rcases z with k|⟨k,l⟩
    · rintro - i
      rcases T.ends k x i b with r|⟨s,p,i,j,y⟩
      · exact .inl r
      · exact .inr ⟨s,p,i,gone_erase j,y⟩
    · rintro ⟨a,a₁,a₂⟩ i
      rcases i with i|⟨e,i⟩
      · rcases T.ends l x i b with ⟨r,j⟩|⟨s,p,i,j,y,y',z⟩
        · by_cases e : (X.loc (l,r)).1 = d
          · obtain rfl : r = !t := (bool_split t r).resolve_left fun q => a₂ (q ▸ e)
            obtain ⟨s,p,f,f',n⟩ := meet e a (by simp)
            rw [j] at f
            exact .inr ⟨s,p,f,n,_,f',.inr ⟨e,T.own (k,t)⟩⟩
          · refine .inl ⟨r,?_⟩
            unfold former
            rw [former_off e]; exact j
        · exact .inr ⟨s,p,i,gone_erase j,y,y',.inl z⟩
      · rcases T.ends k x i b with ⟨r,j⟩|⟨s,p,i,j,y,y',z⟩
        · rcases bool_split t r with rfl|rfl
          · obtain ⟨s,p,f,f',n⟩ := meet a e (by simp)
            rw [j] at f
            exact .inr ⟨s,p,f,n,_,f',.inl (T.own (l,!r))⟩
          · refine .inl ⟨!t,?_⟩
            unfold former
            rw [former_at e]; exact j
        · exact .inr ⟨s,p,i,gone_erase j,y,y',.inr ⟨e,z⟩⟩
  · have s := F.slot k
    revert s
    change x ∈ chain X d t seg (h k) at hx
    change y ∈ chain X d t seg (h k) at hy
    revert hx hy
    generalize h k = z
    rcases z with k|⟨k,l⟩
    · exact fun hx hy _ => T.same ν i k x hx y hy
    · rintro hx hy ⟨a,a₁,a₂⟩
      have link (e : (X.loc (l,!t)).1 = d) : ν (g (l,!t)).1 = ν (g (k,t)).1 := by
        obtain ⟨s,p,f,f',_⟩ := meet e a (by simp)
        exact i f f'
      have one {x} (h : x ∈ seg l) : ν x = ν (g (l,!t)).1 := T.same ν i l x h _ (T.own (l,!t))
      have two {x} (h : x ∈ seg k) : ν x = ν (g (k,t)).1 := T.same ν i k x h _ (T.own (k,t))
      rcases hx with hx|⟨e,hx⟩ <;> rcases hy with hy|⟨e',hy⟩
      · rw [one hx,one hy]
      · rw [one hx,two hy,link e']
      · rw [two hx,one hy,link e]
      · rw [two hx,two hy]

end Linking

end PWS.LKStar.Hughes
