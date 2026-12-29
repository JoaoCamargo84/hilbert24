import ProofsWithoutSyntax.LKStarG12Swept

/-!
# b4 · The premises of a tensor and of a Mix

The program divides the roots. If no colour is cut, then both parts are sound.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph Expansion)
open PWS.LKStar.Graph (Linked merge fork mem_support support_merge linked_merge linked_fork support_fork)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Perm (Val andVal)
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open Ports (flip)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot ctx ends live Sound ends_app ends_cons ctx_app
  ctx_cons AddCell live_app live_hit)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named inks links recs recs_ink inks_ends)

variable {p q : Sheet} {l m l₁ l₂ : Rows} {x y s : Slot} {F : (fig p).V → Token ℕ} {name : ℕ → Option ℕ}
  {I J a : List ℕ} {z n : ℕ}

lemma closed_links (h : p.closed a = true) {u v : Name} (m : u ∈ p.vs) (e : p.mate u = some v) :
    p.root u ∈ a ↔ p.root v ∈ a := by
  have k := List.all_eq_true.mp h (p.root u,p.root v)
    (List.mem_filterMap.mpr ⟨u,m,by rw [e]; rfl⟩)
  have k : a.contains (p.root u) = a.contains (p.root v) := beq_iff_eq.mp k
  rw [← List.contains_iff_mem,← List.contains_iff_mem,k]

lemma ends_row {t : Token ℕ} (I : List ℕ) : t ∈ ends (I.map (row l)) ↔
    ∃ i ∈ I, t ∈ (row l i).draw.support := by
  rw [← inks_ends]
  constructor
  · rintro ⟨G,m,k⟩
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,w',rfl⟩ := List.mem_map.mp w
    exact ⟨i,w',k⟩
  · rintro ⟨i,m,k⟩
    exact ⟨_,List.mem_map_of_mem (List.mem_map_of_mem m),k⟩

lemma row_low {t : Token ℕ} {i : ℕ} (h : t ∈ (row l i).draw.support) : l[i]? = some (row l i) := by
  refine row_get ?_
  by_contra k
  have e : row l i = .gap .bot := by
    rw [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; rfl
  rw [e] at h
  exact Multiset.notMem_zero _ h

/-- A part that contains the mate of every vertex contains both ends of every colour. -/
lemma paired_part (d : Named (fig p) (l.map Cell.draw) F)
    (pr : ∀ x ∈ ends l, (name x.1).isSome → flip x ∈ ends l)
    (c : ∀ u ∈ p.vs, ∀ v ∈ p.vs, p.mate u = some v → p.root u ∈ I → p.root v ∈ I) :
    Paired name (live (I.map (row l))) := by
  intro t ht nm
  change t ∈ ends _ at ht
  change flip t ∈ ends _
  obtain ⟨i,mi,ht⟩ := (ends_row I).mp ht
  have e := row_low ht
  obtain ⟨u,rfl⟩ := vertex_of d e ht
  have r := root_of d e ht
  obtain ⟨v,k⟩ := (d.range _).mp (inks_ends.mpr
    (pr _ (inks_ends.mp ((d.range _).mpr ⟨u,rfl⟩)) nm))
  rcases (d.same u v).mpr (congrArg Prod.fst k).symm with o|o
  · obtain rfl : u = v := Subtype.ext o
    have := congrArg Prod.snd k
    change (F u).2 = !(F u).2 at this
    generalize (F u).2 = c at this
    cases c <;> cases this
  · have w := c u.1 u.2 v.1 v.2 o (by rw [r]; exact mi)
    rw [← k]
    refine (ends_row I).mpr ⟨_,w,over_root d v (row_get ?_)⟩
    obtain ⟨y,e,_⟩ := rec_row.mp (d.here v)
    exact (List.getElem?_eq_some_iff.mp e).1

lemma live_of (h : ∃ t, t ∈ ends l) : live l ≠ [] := by
  obtain ⟨t,h⟩ := h
  intro e
  rw [ends,e] at h
  exact Multiset.notMem_zero _ h

/-- The two sides of a Mix. -/
theorem mix_parts (d : Draws p l) (so : Sound l) (c : p.closed a = true)
    (ha : ∃ u ∈ p.vs, p.root u ∈ a) (hb : ∃ u ∈ p.vs, p.root u ∉ a) {A B : List ℕ}
    (eA : A = (List.range l.length).filter fun k => a.contains k)
    (eB : B = (List.range l.length).filter fun k => !a.contains k) :
    (Draws (p.part A) (A.map (row l)) ∧ Sound (A.map (row l))) ∧
      (Draws (p.part B) (B.map (row l)) ∧ Sound (B.map (row l))) ∧ (A ++ B).Perm (List.range l.length) := by
  have mA {k : ℕ} : k ∈ A ↔ k < l.length ∧ k ∈ a := by simp [eA]
  have mB {k : ℕ} : k ∈ B ↔ k < l.length ∧ k ∉ a := by simp [eB]
  have nA : A.Nodup := eA ▸ List.nodup_range.filter _
  have nB : B.Nodup := eB ▸ List.nodup_range.filter _
  have pm : (A ++ B).Perm (List.range l.length) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨nA,nB,?_⟩) List.nodup_range).mpr fun k => ?_
    · rintro i j k h rfl
      exact (mB.mp h).2 (mA.mp j).2
    · rw [List.mem_append,mA,mB,List.mem_range]; tauto
  have cA (u) (hu : u ∈ p.vs) (v) (hv : v ∈ p.vs) (e : p.mate u = some v) (h : p.root u ∈ A) :
      p.root v ∈ A := mA.mpr ⟨d.low hv,(closed_links c hu e).mp (mA.mp h).2⟩
  have cB (u) (hu : u ∈ p.vs) (v) (hv : v ∈ p.vs) (e : p.mate u = some v) (h : p.root u ∈ B) :
      p.root v ∈ B := mB.mpr ⟨d.low hv,fun o => (mB.mp h).2 ((closed_links c hu e).mpr o)⟩
  obtain ⟨F,f⟩ := d.drawn
  obtain ⟨⟨name,r⟩,_⟩ := so
  have pl : l.Perm (A.map (row l) ++ B.map (row l)) := by
    have := (pm.map (row l)).symm
    rwa [row_all,List.map_append] at this
  have r₁ : Raw name (live (A.map (row l)) ++ live (B.map (row l))) := by
    rw [← live_app]; exact r.perm (pl.filterMap _)
  have r₂ := r₁.perm List.perm_append_comm
  have pr : ∀ x ∈ ends l, (name x.1).isSome → flip x ∈ ends l := r.paired
  have some' {I : List ℕ} (h : ∃ u ∈ p.vs, p.root u ∈ I) : live (I.map (row l)) ≠ [] := by
    obtain ⟨u,m,h⟩ := h
    have e := over_root f ⟨u,m⟩ (row_get (d.low m))
    exact live_of ⟨_,(ends_row I).mpr ⟨_,h,e⟩⟩
  refine ⟨⟨draws_part d nA (fun i m => (mA.mp m).1) fun u hu v e => cA u hu v (d.closed u hu v e).1 e,
    ⟨name,r₂.mixTail (paired_part f pr cB)⟩,some' ?_⟩,
    ⟨draws_part d nB (fun i m => (mB.mp m).1) fun u hu v e => cB u hu v (d.closed u hu v e).1 e,
    ⟨name,r₁.mixTail (paired_part f pr cA)⟩,some' ?_⟩,pm⟩
  · obtain ⟨u,m,h⟩ := ha
    exact ⟨u,m,mA.mpr ⟨d.low m,h⟩⟩
  · obtain ⟨u,m,h⟩ := hb
    exact ⟨u,m,mB.mpr ⟨d.low m,h⟩⟩

/-! ## A tensor -/

/-- If nothing can be opened, then a tensor root has a single copy. -/
lemma one_copy {A B : Formula} (d : Draws p l) (so : Sound l) (op : p.opening = none)
    (e : p.seq[z]? = some (.conj A B)) (h : p.hit z = true) :
    ∃ x y : Val ℕ, l[z]? = some (.hit (andVal x y)) ∧ x.1 = A ∧ y.1 = B := by
  obtain ⟨low,_⟩ := List.getElem?_eq_some_iff.mp e
  have len : l.length = p.seq.length := by rw [← d.seq]; simp [ctx]
  obtain ⟨l₁,s,l₂,rfl,rfl⟩ : ∃ l₁ s l₂, l = l₁ ++ s :: l₂ ∧ l₁.length = z := by
    refine ⟨l.take z,l[z],l.drop (z+1),?_,?_⟩
    · rw [List.getElem_cons_drop,List.take_append_drop]
    · rw [List.length_take]; omega
  have ts : s.ty = .conj A B := Option.some.inj ((seq_mid d.seq).1.symm.trans e)
  have nds : s.draw.support.Nodup := by
    have := so.nd
    rw [ends_app,ends_cons] at this
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp this).2.1).1
  have o := List.findSome?_eq_none_iff.mp op l₁.length (List.mem_range.mpr low)
  have o : p.openAt l₁.length = none := by simpa using o
  rw [Sheet.openAt,e] at o
  have o : p.separate l₁.length (.conj A B) = none := o
  unfold Sheet.separate at o
  obtain ⟨F,f⟩ := d.drawn
  split at o
  · rename_i hu
    obtain ⟨u,m,k⟩ := List.any_eq_true.mp h
    exact absurd k (List.find?_eq_none.mp hu u m)
  · rename_i u hu
    have ru : p.root u = l₁.length := by simpa using List.find?_some hu
    have hu := List.mem_of_find?_eq_some hu
    split_ifs at o with g
    have m := over_root f ⟨u,hu⟩ (x:=s) (by change _[p.root u]? = _; rw [ru]; simp)
    cases s with
    | gap => exact (Multiset.notMem_zero _ m).elim
    | hit w =>
      obtain ⟨C,E⟩ := w
      change C = _ at ts
      subst ts
      obtain ⟨w,mw,m'⟩ := PWS.LKStar.Graph.mem_support_collect.mp m
      have m₁ : F ⟨u,hu⟩ ∈ (extract (.conj A B) (Expansion.one w)).support := by
        rw [one_and]; exact m'
      by_cases one : E.terms = {w}
      · have o : E = Expansion.one w := by
          obtain ⟨T,_⟩ := E
          change T = _ at one
          subst one; rfl
        subst o
        exact ⟨⟨A,w.1⟩,⟨B,w.2⟩,by simp; rfl,rfl,rfl⟩
      · exfalso
        obtain ⟨R,rfl⟩ := cut_terms E mw one
        have hd : (Cell.hit ⟨.conj A B,Expansion.plus (Expansion.one w) R⟩ : Slot).draw =
            (extract (.conj A B) (Expansion.one w)).merge (extract (.conj A B) R) :=
          PWS.LKStar.Graph.collect_add _ _ _
        have es : (l₁ ++ .hit ⟨.conj A B,Expansion.plus (Expansion.one w) R⟩ :: l₂)[l₁.length]? =
            some (.hit ⟨.conj A B,Expansion.plus (Expansion.one w) R⟩) := by simp
        obtain ⟨t,ht⟩ := supp_live (A:=.conj A B) R
        obtain ⟨v,rfl⟩ := vertex_of f es (u:=t) (by
          rw [hd,support_merge]; exact Multiset.mem_add.mpr (.inr ht))
        have rv := root_of f es (a:=v) (by
          rw [hd,support_merge]; exact Multiset.mem_add.mpr (.inr ht))
        have no := (tensor_copy f nds hd m₁ v).2 ht
        have yes := List.all_eq_true.mp g v.1 v.2
        rw [rv,no] at yes
        simp at yes

/-- The two sides of a tensor. -/
theorem tensor_parts (d : Draws p l) (so : Sound l) (op : p.opening = none)
    (sp : splits p z a = true) {A B : List ℕ}
    (eA : A = (List.range (p.openRoot z).seq.length).filter fun k => a.contains k && k != z)
    (eB : B = (List.range (p.openRoot z).seq.length).filter fun k => !a.contains k && k != z+1) :
    ∃ x y : Val ℕ, l[z]? = some (.hit (andVal x y)) ∧
      (Draws ((p.openRoot z).part (z::A)) (.hit x :: (A.map (before z)).map (row l)) ∧
        Sound (.hit x :: (A.map (before z)).map (row l))) ∧
      (Draws ((p.openRoot z).part ((z+1)::B)) (.hit y :: (B.map (before z)).map (row l)) ∧
        Sound (.hit y :: (B.map (before z)).map (row l))) ∧
      (z :: (A.map (before z) ++ B.map (before z))).Perm (List.range l.length) := by
  unfold splits at sp
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem] at sp
  obtain ⟨⟨⟨⟨sp,hz⟩,az⟩,az'⟩,cl⟩ := sp
  have az' : z+1 ∉ a := by rw [← List.contains_iff_mem,az']; simp
  obtain ⟨C,C',e⟩ : ∃ C C', p.seq[z]? = some (.conj C C') := by
    cases k : p.seq[z]? with
    | none => rw [k] at sp; cases sp
    | some E =>
      rw [k] at sp
      cases E with
      | conj C C' => exact ⟨_,_,rfl⟩
      | _ => cases sp
  obtain ⟨x,y,hl,-,-⟩ := one_copy d so op e hz
  refine ⟨x,y,hl,?_⟩
  obtain ⟨low,_⟩ := List.getElem?_eq_some_iff.mp hl
  obtain ⟨l₁,l₂,rfl,rfl⟩ : ∃ l₁ l₂, l = l₁ ++ .hit (andVal x y) :: l₂ ∧ l₁.length = z := by
    refine ⟨l.take z,l.drop (z+1),?_,?_⟩
    · have : l[z] = .hit (andVal x y) := (List.getElem?_eq_some_iff.mp hl).2
      rw [← this,List.getElem_cons_drop,List.take_append_drop]
    · rw [List.length_take]; omega
  have d' : Draws (p.openRoot l₁.length) (l₁ ++ .hit x :: .hit y :: l₂) :=
    draws_open (b:=true) d (graph_and x y) (.inl rfl)
  obtain ⟨rx,ry,rs,rk⟩ := row_two (x:=.hit x) (y:=.hit y) (s:=.hit (andVal x y)) (l₁:=l₁) (l₂:=l₂)
  have up : (l₁ ++ .hit x :: .hit y :: l₂ : Rows).length =
      (l₁ ++ .hit (andVal x y) :: l₂ : Rows).length + 1 := by simp; omega
  have len : (p.openRoot l₁.length).seq.length = (l₁ ++ .hit x :: .hit y :: l₂ : Rows).length := by
    rw [← d'.seq]; simp [ctx]
  have ink (t : Token ℕ) : t ∈ ends (l₁ ++ .hit x :: .hit y :: l₂ : Rows) ↔
      t ∈ ends (l₁ ++ .hit (andVal x y) :: l₂ : Rows) := by
    rw [← inks_ends,← inks_ends]
    refine (inks_split (fun u => ?_) t).symm
    change u ∈ (graph (andVal x y)).support ↔ _
    rw [graph_and,support_fork]; exact Multiset.mem_add
  rw [len] at eA eB
  generalize hL : (l₁ ++ .hit (andVal x y) :: l₂ : Rows) = L at *
  generalize hL' : (l₁ ++ .hit x :: .hit y :: l₂ : Rows) = L' at *
  generalize l₁.length = z at *
  rw [up] at eA eB
  have mA {k : ℕ} : k ∈ A ↔ k < L.length + 1 ∧ k ∈ a ∧ k ≠ z := by simp [eA]
  have mB {k : ℕ} : k ∈ B ↔ k < L.length + 1 ∧ k ∉ a ∧ k ≠ z+1 := by simp [eB]
  have nA : A.Nodup := eA ▸ List.nodup_range.filter _
  have nB : B.Nodup := eB ▸ List.nodup_range.filter _
  have nea {k : ℕ} (h : k ∈ A) : k ≠ z ∧ k ≠ z+1 :=
    ⟨(mA.mp h).2.2,by rintro rfl; exact az' (mA.mp h).2.1⟩
  have neb {k : ℕ} (h : k ∈ B) : k ≠ z ∧ k ≠ z+1 :=
    ⟨by rintro rfl; exact (mB.mp h).2.1 az,(mB.mp h).2.2⟩
  have bn {k : ℕ} (h : k ≠ z ∧ k ≠ z+1) : before z k ≠ z := fun e => (before_cases e).elim h.1 h.2
  have bl {k : ℕ} (h : k < L.length + 1) (h' : k ≠ z ∧ k ≠ z+1) : before z k < L.length := by
    have := h'.1; have := h'.2
    unfold before; split_ifs <;> omega
  have rows (I : List ℕ) (h : ∀ k ∈ I, k < L.length + 1 ∧ k ≠ z ∧ k ≠ z+1) :
      I.map (row L') = (I.map (before z)).map (row L) := by
    rw [List.map_map]
    refine List.map_congr_left fun k m => ?_
    obtain ⟨a,b⟩ := h k m
    have := rk _ (bn b) (bl a b)
    rw [lift_before b.1 b.2] at this
    exact this
  have rA := rows A fun k m => ⟨(mA.mp m).1,nea m⟩
  have rB := rows B fun k m => ⟨(mB.mp m).1,neb m⟩
  have pm : (z :: (A.map (before z) ++ B.map (before z))).Perm (List.range L.length) := by
    refine List.Perm.trans (List.Perm.cons z ?_) (rest_perm low)
    have inj {i j : ℕ} (hi : i ≠ z ∧ i ≠ z+1) (hj : j ≠ z ∧ j ≠ z+1) (e : before z i = before z j) :
        i = j := by rw [← lift_before hi.1 hi.2,e,lift_before hj.1 hj.2]
    have nd : (A.map (before z) ++ B.map (before z)).Nodup := by
      refine List.nodup_append.mpr ⟨(List.nodup_map_iff_inj_on nA).mpr fun i hi j hj => inj (nea hi) (nea hj),
        (List.nodup_map_iff_inj_on nB).mpr fun i hi j hj => inj (neb hi) (neb hj),?_⟩
      intro i hi j hj e
      obtain ⟨i',hi',rfl⟩ := List.mem_map.mp hi
      obtain ⟨j',hj',rfl⟩ := List.mem_map.mp hj
      obtain rfl := inj (nea hi') (neb hj') e
      exact (mB.mp hj').2.1 (mA.mp hi').2.1
    refine (List.perm_ext_iff_of_nodup nd (List.nodup_range.filter _)).mpr fun k => ?_
    rw [List.mem_append,List.mem_map,List.mem_map]
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro (⟨i,m,rfl⟩|⟨i,m,rfl⟩)
      · exact ⟨bl (mA.mp m).1 (nea m),bn (nea m)⟩
      · exact ⟨bl (mB.mp m).1 (neb m),bn (neb m)⟩
    · rintro ⟨a',b⟩
      have ln := lift_ne (z:=z) b
      have lo : lift z k < L.length + 1 := by unfold lift; split_ifs <;> omega
      by_cases q : lift z k ∈ a
      · exact .inl ⟨_,mA.mpr ⟨lo,q,ln.1⟩,before_lift b⟩
      · exact .inr ⟨_,mB.mpr ⟨lo,q,ln.2⟩,before_lift b⟩
  obtain ⟨F,f⟩ := d'.drawn
  have cA (u) (hu : u ∈ (p.openRoot z).vs) (v) (hv : v ∈ (p.openRoot z).vs)
      (e : (p.openRoot z).mate u = some v) (h : (p.openRoot z).root u ∈ z :: A) :
      (p.openRoot z).root v ∈ z :: A := by
    have w := closed_links cl hu e
    have lv := d'.low hv
    have h : (p.openRoot z).root u ∈ a := by
      rcases List.mem_cons.mp h with h|h
      · rw [h]; exact az
      · exact (mA.mp h).2.1
    by_cases o : (p.openRoot z).root v = z
    · rw [o]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mA.mpr ⟨by omega,w.mp h,o⟩)
  have cB (u) (hu : u ∈ (p.openRoot z).vs) (v) (hv : v ∈ (p.openRoot z).vs)
      (e : (p.openRoot z).mate u = some v) (h : (p.openRoot z).root u ∈ (z+1) :: B) :
      (p.openRoot z).root v ∈ (z+1) :: B := by
    have w := closed_links cl hu e
    have lv := d'.low hv
    have h : (p.openRoot z).root u ∉ a := by
      rcases List.mem_cons.mp h with h|h
      · rw [h]; exact az'
      · exact (mB.mp h).2.1
    by_cases o : (p.openRoot z).root v = z+1
    · rw [o]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mB.mpr ⟨by omega,fun i => h (w.mpr i),o⟩)
  have hA : (z :: A).map (row L') = .hit x :: (A.map (before z)).map (row L) := by
    rw [List.map_cons,rx,rA]
  have hB : ((z+1) :: B).map (row L') = .hit y :: (B.map (before z)).map (row L) := by
    rw [List.map_cons,ry,rB]
  obtain ⟨⟨name,r⟩,_⟩ := so
  have pl : L.Perm (.hit (andVal x y) :: ((A.map (before z)).map (row L) ++ (B.map (before z)).map (row L))) := by
    have := (pm.map (row L)).symm
    rwa [row_all,List.map_cons,List.map_append,rs] at this
  have r₁ : Raw name (andVal x y :: (live ((A.map (before z)).map (row L)) ++
      live ((B.map (before z)).map (row L)))) := by
    have := r.perm (pl.filterMap Cell.val)
    change Raw name (live (.hit (andVal x y) :: _)) at this
    rwa [live_hit,live_app] at this
  have pr : ∀ x ∈ ends L', (name x.1).isSome → flip x ∈ ends L' :=
    fun t m n => (ink _).mpr (r.paired t ((ink t).mp m) n)
  have pA := paired_part f pr cA
  have pB := paired_part f pr cB
  rw [hA,live_hit] at pA
  rw [hB,live_hit] at pB
  obtain ⟨r₂,r₃⟩ := r₁.cut pA pB
  refine ⟨⟨?_,⟨name,r₂⟩,by simp⟩,⟨?_,⟨name,r₃⟩,by simp⟩,pm⟩
  · rw [← hA]
    refine draws_part d' (List.nodup_cons.mpr ⟨fun h => (nea h).1 rfl,nA⟩) (fun i m => ?_)
      fun u hu v e => cA u hu v (d'.closed u hu v e).1 e
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := (mA.mp m).1; omega
  · rw [← hB]
    refine draws_part d' (List.nodup_cons.mpr ⟨fun h => (neb h).2 rfl,nB⟩) (fun i m => ?_)
      fun u hu v e => cB u hu v (d'.closed u hu v e).1 e
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := (mB.mp m).1; omega

end PWS.LKStar.Units.Structural.Program.Check
