import ProofsWithoutSyntax.LKStarG6Program
import ProofsWithoutSyntax.LKStarG6Table

/-!
# The component test takes at most 270 s n² steps

Here n is the number of vertices of the combinatorial proof, and s the number of occurrences of
subformulas in the sequent. One program works for all inputs (`joinTest_cost`). By the image
theorem it decides whether a combinatorial proof comes from a proof in LK (`joinTest_decides`).
No number in the run exceeds s + n (`joinTest_numbers`). So a step is a step on numbers with
O(log (s + n)) digits.

The input is promised to be a combinatorial proof. The program does not check that.
-/

namespace PWS.LKStar.Image.Cost

open Steps
open Perm (Addr ASeq)
open Hughes (spot_path)
open Atomic (FullImage)

/-! ## The graph -/

section Graph
variable {V : Type} {G : SimpleGraph V} {ℓ : V → ℕ} {d : Data} {f : ℕ} {L R : Set V} {c : V → ℕ}

/-- The numbers c of the vertices are 0, …, n - 1, and the matrix is the one of G. -/
structure Shows (d : Data) (G : SimpleGraph V) (c : V → ℕ) : Prop where
  inj : Function.Injective c
  lt : ∀ x, c x < d.verts
  all : ∀ i < d.verts, ∃ x, c x = i
  adj : ∀ x y, d.adj (c x) (c y) ≠ 0 ↔ G.Adj x y

/-- The values of rep replace the search for the components. -/
theorem good_iff_cut (s : Shows d G c) (left : ∀ x, d.side f (c x) = 1 ↔ x ∈ L)
    (right : ∀ x, d.side f (c x) = 2 ↔ x ∈ R) : d.Good f ↔ Cut G L R := by
  obtain ⟨inj,lt,all,adj⟩ := s
  have dom (x) : d.side f (c x) ≠ 0 ↔ x ∈ L ∪ R := by
    rw [Set.mem_union,← left,← right]
    have := d.side_le f (c x)
    omega
  have cross (x y) : d.Crosses f (c x) (c y) ↔
      (x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L) ∧ G.Adj x y := by
    unfold Data.Crosses
    rw [adj,← left,← left,← right,← right,← and_assoc]
    refine and_congr_left fun _ => ?_
    have := d.side_le f (c x)
    have := d.side_le f (c y)
    omega
  have near (x) : (∃ y, d.near f (c x) = c y ∧ d.Crosses f (c x) (c y)) ∨
      (∀ y, ¬ d.Crosses f (c x) (c y)) ∧ d.near f (c x) = d.verts := by
    rcases last_spec (q:=d.Crosses f (c x)) (d:=d.verts) (k:=d.verts) with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨y,e⟩ := all _ a
      exact .inl ⟨y,e.symm,by rw [e]; exact b⟩
    · exact .inr ⟨fun y => a _ (lt y),b⟩
  have disj {x} (a : x ∈ L) (b : x ∈ R) : False := by
    rw [← left] at a
    rw [← right] at b
    omega
  have edge {x y} (a : x ∈ L ∪ R) (b : y ∈ L ∪ R) (e : G.Adj x y) : Together G (L ∪ R) x y :=
    fun S h m => h a b e m
  constructor
  · intro good
    have ok (x y) : ¬ d.Bad f (c x) (c y) := good _ (lt x) _ (lt y)
    have some (x) (h : x ∈ L ∪ R) : ∃ y, d.Crosses f (c x) (c y) := by
      rcases near x with ⟨y,_,a⟩|⟨_,e⟩
      · exact ⟨y,a⟩
      · exact (ok x x ⟨(dom x).mpr h,.inl e⟩).elim
    have rep {x y} (a : x ∈ L ∪ R) (b : y ∈ L ∪ R) (e : G.Adj x y) :
        d.rep f (c x) = d.rep f (c y) := by
      by_contra n
      refine ok x y ⟨(dom x).mpr a,.inr ⟨(dom y).mpr b,?_⟩⟩
      rw [ite_eq_left ((adj x y).mpr e)]
      exact n
    refine ⟨fun x h => ?_,fun x h => ?_,fun x hx y hy t => ?_⟩
    · obtain ⟨y,a⟩ := some x (.inl h)
      obtain ⟨⟨_,b⟩|⟨b,_⟩,e⟩ := (cross x y).mp a
      exacts [⟨y,b,e⟩,(disj h b).elim]
    · obtain ⟨y,a⟩ := some x (.inr h)
      obtain ⟨⟨b,_⟩|⟨_,b⟩,e⟩ := (cross x y).mp a
      exacts [(disj b h).elim,⟨y,b,e⟩]
    · by_contra n
      have same : d.rep f (c x) = d.rep f (c y) :=
        t {z | z ∈ L ∪ R → d.rep f (c x) = d.rep f (c z)}
          (fun u v hu hv e s _ => (s hu).trans (rep hu hv e)) (fun _ => rfl) (.inr hy)
      refine ok x y ⟨(dom x).mpr (.inl hx),.inr ⟨(dom y).mpr (.inr hy),?_⟩⟩
      rw [ite_eq_right fun e => n ((adj x y).mp e),(left x).mpr hx,(right y).mpr hy]
      exact ⟨by decide,same⟩
  · intro k
    have step (x) (h : x ∈ L ∪ R) : ∃ y, d.near f (c x) = c y ∧ d.Crosses f (c x) (c y) := by
      refine (near x).resolve_right fun ⟨a,_⟩ => ?_
      rcases h with h|h
      · obtain ⟨y,b,e⟩ := k.left x h
        exact a y ((cross x y).mpr ⟨.inl ⟨h,b⟩,e⟩)
      · obtain ⟨y,b,e⟩ := k.right x h
        exact a y ((cross x y).mpr ⟨.inr ⟨h,b⟩,e⟩)
    -- Each vertex is in the component of a vertex of the left side with the same value.
    have base (x) (h : x ∈ L ∪ R) :
        ∃ a ∈ L, Together G (L ∪ R) x a ∧ d.rep f (c x) = d.near f (c a) := by
      by_cases hx : x ∈ L
      · exact ⟨x,hx,.refl _ _ _,by rw [Data.rep,ite_eq_left ((left x).mpr hx)]⟩
      · obtain ⟨y,e,a⟩ := step x h
        obtain ⟨⟨b,_⟩|⟨_,b⟩,g⟩ := (cross x y).mp a
        · exact (hx b).elim
        · exact ⟨y,b,edge h (.inl b) g,by
            rw [Data.rep,ite_eq_right (mt (left x).mp hx),e,ite_eq_left (lt y)]⟩
    have half {a b y} (ha : a ∈ L) (hb : b ∈ L) (t : Together G (L ∪ R) a b)
        (h : d.Crosses f (c a) (c y)) : d.Crosses f (c b) (c y) := by
      obtain ⟨⟨_,u⟩|⟨u,_⟩,e⟩ := (cross a y).mp h
      · exact (cross b y).mpr ⟨.inl ⟨hb,u⟩,
          k.full b hb y u (t.symm.trans (edge (.inl ha) (.inr u) e))⟩
      · exact (disj ha u).elim
    have same {a b} (ha : a ∈ L) (hb : b ∈ L) (t : Together G (L ∪ R) a b) :
        d.near f (c a) = d.near f (c b) := by
      refine last_congr fun i hi => ?_
      obtain ⟨y,rfl⟩ := all i hi
      exact ⟨half ha hb t,half hb ha t.symm⟩
    have back {a b} (ha : a ∈ L) (hb : b ∈ L) (e : d.near f (c a) = d.near f (c b)) :
        Together G (L ∪ R) a b := by
      obtain ⟨y,p,u⟩ := step a (.inl ha)
      obtain ⟨z,q,v⟩ := step b (.inl hb)
      obtain rfl : y = z := inj (p.symm.trans (e.trans q))
      obtain ⟨⟨_,h⟩|⟨h,_⟩,g⟩ := (cross a y).mp u
      · exact (edge (.inl ha) (.inr h) g).trans
          (edge (.inl hb) (.inr h) ((cross b y).mp v).2).symm
      · exact (disj ha h).elim
    have key {x y} (hx : x ∈ L ∪ R) (hy : y ∈ L ∪ R) :
        Together G (L ∪ R) x y ↔ d.rep f (c x) = d.rep f (c y) := by
      obtain ⟨a,ha,s,p⟩ := base x hx
      obtain ⟨b,hb,t,q⟩ := base y hy
      rw [p,q]
      exact ⟨fun u => same ha hb ((s.symm.trans u).trans t),
        fun u => (s.trans (back ha hb u)).trans t.symm⟩
    rintro v hv w hw ⟨a,b⟩
    obtain ⟨x,rfl⟩ := all v hv
    obtain ⟨y,rfl⟩ := all w hw
    have hx := (dom x).mp a
    rcases b with b|⟨b,e⟩
    · obtain ⟨z,p,_⟩ := step x hx
      have := lt z
      omega
    · have hy := (dom y).mp b
      split at e
      · next g => exact e ((key hx hy).mp (edge hx hy ((adj x y).mp g)))
      · next g =>
        have t := (key hx hy).mpr e.2
        refine g ((adj x y).mpr ?_)
        rcases hx with hx|hx <;> rcases hy with hy|hy
        · exact (e.1 (((left x).mpr hx).trans ((left y).mpr hy).symm)).elim
        · exact k.full x hx y hy t
        · exact (k.full y hy x hx t.symm).symm
        · exact (e.1 (((right x).mpr hx).trans ((right y).mpr hy).symm)).elim

theorem good_iff_fine {t : Entry} (s : Shows d G c) (leaf : ∀ x, d.leaf (c x) = ℓ x)
    (part : t.num < t.mid) (hk : d.kind t.num = t.kind) (hm : d.mid t.num = t.mid)
    (hf : d.fin t.num = t.fin) : d.Good t.num ↔ Fine G ℓ t := by
  by_cases k : t.kind = 2
  · refine (good_iff_cut (L:=between ℓ (t.num + 1) t.mid) (R:=between ℓ t.mid t.fin) s
      (fun x => ?_) fun x => ?_).trans ⟨fun h _ => h,fun h => h k⟩
    all_goals
      simp only [Data.side,mem_between,leaf,hk,hm,hf,k,true_and]
      split_ifs <;> first | omega | exact ⟨fun h => absurd h (by decide),fun h => by omega⟩
  · refine ⟨fun _ e => (k e).elim,fun _ v _ w _ b => b.1 ?_⟩
    unfold Data.side
    rw [ite_eq_right fun h => k (hk ▸ h.1)]

end Graph

/-! ## The estimate -/

section Estimate
variable {Γ : ASeq} {l : List (Addr × Formula)} {X : Annals Γ} {m : Memory Name}
  {e : X.W ≃ Fin (Fintype.card X.W)}

/-- The memory contains the input: s and n, the table of the sequent, the number of the leaf
below each vertex, and the adjacency matrix. The numbering e of the vertices is arbitrary, and so
are the contents of all other arrays. -/
structure Input (l : List (Addr × Formula)) (X : Annals Γ) (e : X.W ≃ Fin (Fintype.card X.W))
    (m : Memory Name) : Prop where
  occs : m .occs 0 0 = total l
  verts : m .verts 0 0 = Fintype.card X.W
  entry : ∀ t ∈ table l 0,
    m .kind t.num 0 = t.kind ∧ m .mid t.num 0 = t.mid ∧ m .fin t.num 0 = t.fin
  leaf : ∀ x, m .leaf (e x) 0 = spot l X x
  adj : ∀ x y, m .adj (e x) (e y) ≠ 0 ↔ X.C.Adj x y

theorem joinTest_correct (h : Lists l Γ) (i : Input l X e m) :
    Says ((joinTest.run m).1 .ok 0 0) (JoinOK X) := by
  have s : Shows (read m) X.C fun x => (e x : ℕ) := by
    refine ⟨fun x y h => e.injective (Fin.ext h),fun x => ?_,fun k hk => ?_,i.adj⟩
    · exact (e x).2.trans_eq i.verts.symm
    · exact ⟨e.symm ⟨k,hk.trans_eq i.verts⟩,by simp⟩
  have good {t : Entry} (ht : t ∈ table l 0) :
      (read m).Good t.num ↔ Fine X.C (spot l X) t := by
    obtain ⟨a,b,c⟩ := i.entry t ht
    exact good_iff_fine s i.leaf (num_lt_mid ht) a b c
  have nums {k : ℕ} : k < total l ↔ ∃ t ∈ table l 0, t.num = k := by
    rw [← List.mem_map,nums_table,List.mem_range'_1]
    omega
  refine (joinTest_run m).congr ((joinOK_iff h X).trans ⟨fun a f hf => ?_,fun a t ht => ?_⟩).symm
  · obtain ⟨t,ht,rfl⟩ := nums.mp (hf.trans_eq i.occs)
    exact (good ht).mpr (a t ht)
  · exact (good ht).mp (a _ ((nums.mpr ⟨t,ht,rfl⟩).trans_eq i.occs.symm))

lemma sizes_pos (h : Lists l Γ) (X : Annals Γ) : 0 < total l ∧ 0 < Fintype.card X.W := by
  obtain ⟨x⟩ := (isCograph_iff.mp X.isCograph).1
  refine ⟨?_,Fintype.card_pos_iff.mpr ⟨x⟩⟩
  have := place_mem h.1 ((h.2 _ _).mpr (X.h x).live) (spot_path _ (X.h x).v) 0
  omega

/-- The estimate. The same program decides the test for every finite sequent and every
combinatorial proof over it, in at most 270 s n² steps. -/
theorem joinTest_cost (h : Lists l Γ) (i : Input l X e m) :
    ((joinTest.run m).1 .ok 0 0 = 1 ↔ JoinOK X) ∧
      (joinTest.run m).2 ≤ 270 * (total l * Fintype.card X.W ^ 2) := by
  refine ⟨(joinTest_correct h i).iff,?_⟩
  obtain ⟨a,b⟩ := sizes_pos h X
  rw [joinTest_steps]
  change m .occs 0 0 * (135 * m .verts 0 0 ^ 2 + 110 * m .verts 0 0 + 17) + 8 ≤ _
  rw [i.occs,i.verts]
  generalize total l = s at a ⊢
  generalize Fintype.card X.W = n at b ⊢
  have c : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  have d : 1 ≤ s * n ^ 2 := Nat.mul_pos a (by omega)
  calc s * (135 * n ^ 2 + 110 * n + 17) + 8
      ≤ s * (262 * n ^ 2) + 8 := by gcongr; omega
    _ = 262 * (s * n ^ 2) + 8 := by ring
    _ ≤ 270 * (s * n ^ 2) := by omega

lemma Lists.finite (h : Lists l Γ) : (rootsOf Γ).Finite := by
  refine (l.map Prod.fst).finite_toSet.subset fun z hz => ?_
  obtain ⟨A,e⟩ := Option.ne_none_iff_exists'.mp hz
  exact List.mem_map_of_mem (f:=Prod.fst) ((h.2 z A).mpr e)

/-- So it decides whether the combinatorial proof comes from a proof in LK. -/
theorem joinTest_decides (hi : Perm.Incomp Γ) (h : Lists l Γ) (i : Input l X e m) :
    (joinTest.run m).1 .ok 0 0 = 1 ↔ FullImage X :=
  (joinTest_cost h i).1.trans (full_image_iff hi h.finite X).symm

/-! ## Sequents as lists of formulas -/

lemma lists_zip {Δ : Seq} {zs : List Addr} (h : zs.length = Δ.length) (d : zs.Nodup) :
    Lists (zs.zip Δ) (slots Δ zs) := by
  refine ⟨by rw [List.map_fst_zip h.le]; exact d,?_⟩
  induction Δ generalizing zs with
  | nil => intro z A; simp [slots]
  | cons B Δ ih =>
    obtain _|⟨w,zs⟩ := zs
    · simp at h
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    intro z A
    have k := ih (Nat.succ.inj h) d z A
    change (z,A) ∈ (w,B) :: zs.zip Δ ↔ (if z = w then some B else slots Δ zs z) = some A
    rw [List.mem_cons,Prod.mk.injEq]
    split
    · next e =>
      subst e
      constructor
      · rintro (⟨_,rfl⟩|m)
        · rfl
        · exact (n (List.of_mem_zip m).1).elim
      · intro e
        exact .inl ⟨rfl,(Option.some.inj e).symm⟩
    · next e =>
      rw [← k]
      exact ⟨fun h => h.resolve_left fun a => e a.1,.inr⟩

lemma total_zip {Δ : Seq} {zs : List Addr} (h : zs.length = Δ.length) :
    total (zs.zip Δ) = (Δ.map size).sum := by
  induction Δ generalizing zs with
  | nil => simp [total]
  | cons B Δ ih =>
    obtain _|⟨w,zs⟩ := zs
    · simp at h
    · simp only [List.zip_cons_cons,total,List.map_cons,List.sum_cons,ih (Nat.succ.inj h)]

/-- The estimate for a list of formulas. -/
theorem joinTest_listed {Δ : Seq} (X : Listed Δ) {e : X.W ≃ Fin (Fintype.card X.W)}
    (i : Input ((Perm.roots Δ.length).zip Δ) (address X) e m) :
    ((joinTest.run m).1 .ok 0 0 = 1 ↔ ListJoinOK X) ∧
      (joinTest.run m).2 ≤ 270 * ((Δ.map size).sum * Fintype.card X.W ^ 2) := by
  have k := joinTest_cost
    (lists_zip (Perm.roots_length Δ.length) (Perm.nice_roots Δ.length).nodup) i
  rwa [total_zip (Perm.roots_length Δ.length)] at k

/-! ## The input exists, and the numbers stay small -/

lemma exists_lists (hf : (rootsOf Γ).Finite) : ∃ l, Lists l Γ := by
  classical
  have some (z : {z // z ∈ hf.toFinset.toList}) : (Γ z.1).isSome := by
    have := (hf.mem_toFinset).mp (Finset.mem_toList.mp z.2)
    exact Option.isSome_iff_ne_none.mpr this
  refine ⟨hf.toFinset.toList.attach.map fun z => (z.1,(Γ z.1).get (some z)),?_,fun z A => ?_⟩
  · rw [List.map_map]
    have : (Prod.fst ∘ fun z : {z // z ∈ hf.toFinset.toList} => (z.1,(Γ z.1).get (some z))) =
        Subtype.val := rfl
    rw [this,List.attach_map_subtype_val]
    exact Finset.nodup_toList _
  · rw [List.mem_map]
    constructor
    · rintro ⟨y,_,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (Option.some_get _).symm
    · intro e
      have mem : z ∈ hf.toFinset.toList := by
        rw [Finset.mem_toList,hf.mem_toFinset]
        change Γ z ≠ none
        rw [e]; exact Option.some_ne_none A
      exact ⟨⟨z,mem⟩,List.mem_attach _ _,by simp [e]⟩

open Classical in
/-- The input, with zeros in all other arrays. -/
noncomputable def load (l : List (Addr × Formula)) (X : Annals Γ)
    (e : X.W ≃ Fin (Fintype.card X.W)) : Memory Name
  | .occs, _, _ => total l
  | .verts, _, _ => Fintype.card X.W
  | .kind, f, _ => ((table l 0)[f]?.map Entry.kind).getD 0
  | .mid, f, _ => ((table l 0)[f]?.map Entry.mid).getD 0
  | .fin, f, _ => ((table l 0)[f]?.map Entry.fin).getD 0
  | .leaf, v, _ => if h : v < Fintype.card X.W then spot l X (e.symm ⟨v,h⟩) else 0
  | .adj, v, w => if h : v < Fintype.card X.W ∧ w < Fintype.card X.W then
      if X.C.Adj (e.symm ⟨v,h.1⟩) (e.symm ⟨w,h.2⟩) then 1 else 0 else 0
  | _, _, _ => 0

lemma load_input (l : List (Addr × Formula)) (X : Annals Γ) (e : X.W ≃ Fin (Fintype.card X.W)) :
    Input l X e (load l X e) := by
  refine ⟨rfl,rfl,fun t ht => ?_,fun x => ?_,fun x y => ?_⟩
  · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ht
    have num : (table l 0)[k].num = k := by
      have a := congrArg (·[k]?) (nums_table l 0)
      simp only [List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some] at a
      obtain ⟨_,b⟩ := List.getElem?_eq_some_iff.mp a.symm
      rw [List.getElem_range'] at b
      omega
    simp only [load,num,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some,and_self]
  · simp [load]
  · simp [load]

lemma entry_le {t : Entry} {o : ℕ} (h : t ∈ table l o) :
    t.kind ≤ 2 ∧ t.mid ≤ o + total l ∧ t.fin ≤ o + total l := by
  have key (A : Formula) : ∀ o, ∀ t ∈ entries A o,
      t.kind ≤ 2 ∧ t.mid ≤ o + size A ∧ t.fin ≤ o + size A := by
    induction A with
    | lit => simp [entries,size]
    | conj A B i j | disj A B i j =>
      intro o t h
      rcases List.mem_cons.mp h with rfl|h
      · simp only [size]
        omega
      · simp only [size]
        rcases List.mem_append.mp h with h|h
        · have := i _ t h
          omega
        · have := j _ t h
          omega
  induction l generalizing o with
  | nil => cases h
  | cons r l ih =>
    simp only [total]
    rcases List.mem_append.mp h with h|h
    · have := key _ _ t h
      omega
    · have := ih h
      omega

lemma load_le (h : Lists l Γ) (a : Name) (i j : ℕ) :
    load l X e a i j ≤ total l + Fintype.card X.W := by
  obtain ⟨p,q⟩ := sizes_pos h X
  have row (g : Entry → ℕ) (hg : ∀ t ∈ table l 0, g t ≤ total l + Fintype.card X.W) :
      ((table l 0)[i]?.map g).getD 0 ≤ total l + Fintype.card X.W := by
    cases k : (table l 0)[i]? with
    | none => exact Nat.zero_le _
    | some t => exact hg t (List.mem_of_getElem? k)
  cases a with
  | occs => exact Nat.le_add_right _ _
  | verts => exact Nat.le_add_left _ _
  | kind => exact row _ fun t ht => by have := entry_le ht; omega
  | mid => exact row _ fun t ht => by have := entry_le ht; omega
  | fin => exact row _ fun t ht => by have := entry_le ht; omega
  | leaf =>
    simp only [load]
    split
    · next k =>
      have : spot l X (e.symm ⟨i,k⟩) < 0 + total l :=
        (place_mem h.1 ((h.2 _ _).mpr (X.h (e.symm ⟨i,k⟩)).live)
          (spot_path _ (X.h (e.symm ⟨i,k⟩)).v) 0).2
      omega
    · exact Nat.zero_le _
  | adj =>
    simp only [load]
    split_ifs <;> omega
  | _ => exact Nat.zero_le _

/-- In the whole run no number exceeds s + n. By `Expr.val_le` this also holds for the values of
all expressions, and so for the intermediate results and the indices. -/
theorem joinTest_numbers (h : Lists l Γ) (X : Annals Γ) (e : X.W ≃ Fin (Fintype.card X.W)) :
    ∀ r ∈ joinTest.visited (load l X e), ∀ a i j, r a i j ≤ total l + Fintype.card X.W := by
  obtain ⟨p,q⟩ := sizes_pos h X
  refine Code.visited_le ?_ (by omega) (load_le h)
  simp only [joinTest,sides,nears,reps,checks,sideOf,crosses,repOf,bad,both,non,cell,var,
    Code.Below,Expr.Below]
  omega

end Estimate

end PWS.LKStar.Image.Cost
