import ProofsWithoutSyntax.LKStarMcKinleyTrees
import ProofsWithoutSyntax.LKStarMcKinleyRuns
import ProofsWithoutSyntax.LKStarMcKinleyCorrect
import ProofsWithoutSyntax.LKStarCompoundSlots

/-!
# The four reductions on lists of trees

Each theorem starts from a list of typed trees that satisfies `Raw`, with the cut as
a conjunctive witness at its head, and shows `Raw` for the reduced list. In particular
the reductions preserve AC-correctness.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val andVal)
open Ports (flip)

variable {ι κ : Type} {A B : Formula} {u v : Token ι} {P Q : Arm ι} {S : Set ι}
  {name : ι → ℕ} {l m : List (Val ι)} {x y : Val ι}

/-- The list form of the tests. Absence of links between the two ends of a wire
follows from correctness. -/
lemma raw_of (d : (bag l).Nodup) (h : ∀ v ∈ l, Named name v.1 v.2) (p : Paired l)
    (n : NoMatching l) : Raw name l :=
  ⟨d,fun v m => (labelled_iff v.2).mpr (h v m),p,fun _ _ => proper_of_nice d p n,n⟩

lemma _root_.PWS.LKStar.Image.Raw.named (h : Raw name l) (m : x ∈ l) : Named name x.1 x.2 :=
  (labelled_iff x.2).mp (h.labels x m)

lemma arms_and : Arms (andVal x y).1 (andVal x y).2 P ↔
    P = (x.toks,y.toks) ∨ Arms x.1 x.2 P ∨ Arms y.1 y.2 P := by
  constructor
  · rintro ⟨w,m,h⟩
    obtain rfl := Multiset.mem_singleton.mp m
    exact h
  · exact fun h => ⟨_,Multiset.mem_singleton_self _,h⟩

lemma named_and : Named name (andVal x y).1 (andVal x y).2 ↔
    Named name x.1 x.2 ∧ Named name y.1 y.2 := by
  constructor
  · exact fun h => h _ (Multiset.mem_singleton_self _)
  · intro h w m
    obtain rfl := Multiset.mem_singleton.mp m
    exact h

@[simp] lemma tens_cons : Tens (x :: l) P ↔ Arms x.1 x.2 P ∨ Tens l P := by simp [Tens]

lemma arms_ctr (c : Contractible A) (s t : Tree ι A) :
    Arms A (contract c s t) P ↔ Arms A s P ∨ Arms A t P := by
  cases c with
  | atom => simp [Arms]
  | tensor =>
    constructor
    · rintro ⟨w,m,h⟩
      exact (Multiset.mem_add.mp m).imp (⟨w,·,h⟩) (⟨w,·,h⟩)
    · rintro (⟨w,m,h⟩|⟨w,m,h⟩)
      · exact ⟨w,Multiset.mem_add.mpr (.inl m),h⟩
      · exact ⟨w,Multiset.mem_add.mpr (.inr m),h⟩

lemma supp_ctr (c : Contractible A) (s t : Tree ι A) :
    supp A (contract c s t) = supp A s + supp A t := toks_ctr c s t

lemma named_ctr (c : Contractible A) (s t : Tree ι A) :
    Named name A (contract c s t) ↔ Named name A s ∧ Named name A t := by
  cases c <;>
  exact ⟨fun h => ⟨fun w m => h w (Multiset.mem_add.mpr (.inl m)),
    fun w m => h w (Multiset.mem_add.mpr (.inr m))⟩,
    fun h w m => (Multiset.mem_add.mp m).elim (h.1 w) (h.2 w)⟩

/-! ## Order and sides of a cut -/

theorem turn_raw (h : Raw name (andVal x y :: l)) : Raw name (andVal y x :: l) := by
  have b : bag (andVal y x :: l) = bag (andVal x y :: l) := by simp [add_comm]
  refine raw_of (b ▸ h.distinct) ?_ (by have := h.paired; unfold Paired at this ⊢; rwa [b]) ?_
  · intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact named_and.mpr (named_and.mp (h.named (by simp))).symm
    · exact h.named (by simp [m])
  · have e u v : Link (andVal y x :: l) u v ↔ Link (andVal x y :: l) u v := by
      have go {x y : Val ι} (k : Link (andVal y x :: l) u v) : Link (andVal x y :: l) u v := by
        obtain ⟨P,t,k⟩ := link_iff_side.mp k
        rw [tens_cons,arms_and] at t
        have old (h : Arms x.1 x.2 P ∨ Arms y.1 y.2 P ∨ Tens l P) :
            Link (andVal x y :: l) u v :=
          link_iff_side.mpr ⟨P,by rw [tens_cons,arms_and]; tauto,k⟩
        rcases t with (rfl|t|t)|t
        · exact link_iff_side.mpr ⟨(x.toks,y.toks),by rw [tens_cons,arms_and]; tauto,k.symm⟩
        · exact old (.inr (.inl t))
        · exact old (.inl t)
        · exact old (.inr (.inr t))
      exact ⟨go,go⟩
    have := h.nice
    unfold NoMatching at this ⊢
    simpa only [e] using this

/-! ## Proposition 56. A witness against a disjunction with two successors -/

section Logical
variable {a b c d : Val ι}

lemma toks_logical : bag (andVal a c :: andVal b d :: l) =
    bag (andVal (andVal a b) (both c d) :: l) := by
  simp only [bag_cons,toks_and,toks_both]
  rw [← add_assoc,add_add_add_comm]

lemma arms_both : Arms (both c d).1 (both c d).2 P ↔ Arms c.1 c.2 P ∨ Arms d.1 d.2 P := Iff.rfl

theorem logical_raw (h : Raw name (andVal (andVal a b) (both c d) :: l)) :
    Raw name (andVal a c :: andVal b d :: l) := by
  have d' : (bag (andVal a c :: andVal b d :: l)).Nodup := by
    rw [toks_logical]; exact h.distinct
  refine raw_of d' ?_ (by have := h.paired; unfold Paired at this ⊢; rwa [toks_logical]) ?_
  · have k := named_and.mp (h.named List.mem_cons_self)
    have ab := named_and.mp k.1
    have cd : Named name c.1 c.2 ∧ Named name d.1 d.2 := k.2
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact named_and.mpr ⟨ab.1,cd.1⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact named_and.mpr ⟨ab.2,cd.2⟩
    · exact h.named (by simp [m])
  have oc := sides (ι:=ι) h.distinct
  have oc' := sides (ι:=ι) d'
  rw [nice_iff_cycle d']
  have nice := (nice_iff_cycle h.distinct).mp h.nice
  intro r al
  set L := andVal (andVal a b) (both c d) :: l with hL
  let C : Arm ι := ((andVal a b).toks,(both c d).toks)
  let W : Arm ι := (a.toks,b.toks)
  let X : Arm ι := (a.toks,c.toks)
  let Y : Arm ι := (b.toks,d.toks)
  have tC : Tens L C := by rw [hL,tens_cons,arms_and]; exact .inl (.inl rfl)
  have tW : Tens L W := by rw [hL,tens_cons,arms_and,arms_and]; exact .inl (.inr (.inl (.inl rfl)))
  -- every other tensor is an old tensor
  have old {P} (t : Tens (andVal a c :: andVal b d :: l) P) (n : P ≠ X) (k : P ≠ Y) :
      Tens L P ∧ P ≠ C ∧ P ≠ W := by
    have nd := h.distinct
    rw [hL,bag_cons,toks_and,toks_and,toks_both] at nd
    have low {M : Multiset (Token ι)} (hM : P.1 + P.2 ≤ M)
        (z : ∀ u ∈ M, u ∈ a.toks → u ∈ b.toks → False)
        (z₁ : (∀ u ∈ M, u ∉ a.toks) ∨ ∀ u ∈ M, u ∉ b.toks) : P ≠ C ∧ P ≠ W := by
      constructor
      · rintro rfl
        obtain ⟨p,hp⟩ := supp_nonempty a.2
        obtain ⟨q,hq⟩ := supp_nonempty b.2
        have hp : p ∈ a.toks := hp
        have hq : q ∈ b.toks := hq
        rcases z₁ with z|z
        · exact z p (Multiset.mem_of_le hM (by simp [C,hp])) hp
        · exact z q (Multiset.mem_of_le hM (by simp [C,hq])) hq
      · rintro rfl
        obtain ⟨p,hp⟩ := supp_nonempty a.2
        obtain ⟨q,hq⟩ := supp_nonempty b.2
        have hp : p ∈ a.toks := hp
        have hq : q ∈ b.toks := hq
        rcases z₁ with z|z
        · exact z p (Multiset.mem_of_le hM (by simp [W,hp])) hp
        · exact z q (Multiset.mem_of_le hM (by simp [W,hq])) hq
    have ap : ∀ u, u ∈ a.toks → u ∈ b.toks → False := by
      intro u p q
      exact add_apart (Multiset.nodup_of_le (by rw [add_assoc]; exact Multiset.le_add_right _ _) nd) p q
    have ab : ∀ {M N : Multiset (Token ι)}, a.toks + b.toks ≤ M → (M + N).Nodup →
        ∀ u ∈ N, u ∉ a.toks := fun le nd u p q =>
      add_apart nd (Multiset.mem_of_le le (Multiset.mem_add.mpr (.inl q))) p
    rw [tens_cons,tens_cons,arms_and,arms_and] at t
    rcases t with (e|t|t)|(e|t|t)|t
    · exact (n e).elim
    · exact ⟨by rw [hL,tens_cons,arms_and,arms_and]; tauto,
        low t.le (fun u _ p q => ap u p q) (.inr fun u p q => ap u p q)⟩
    · refine ⟨by rw [hL,tens_cons,arms_and,arms_both]; tauto,
        low t.le (fun u _ p q => ap u p q) (.inl ?_)⟩
      have nd := Multiset.nodup_of_le (Multiset.le_add_right _ _) nd
      exact fun u p => ab le_rfl nd u (Multiset.mem_add.mpr (.inl p))
    · exact (k e).elim
    · exact ⟨by rw [hL,tens_cons,arms_and,arms_and]; tauto,
        low t.le (fun u _ p q => ap u p q) (.inl fun u p q => ap u q p)⟩
    · refine ⟨by rw [hL,tens_cons,arms_and,arms_both]; tauto,
        low t.le (fun u _ p q => ap u p q) (.inl ?_)⟩
      have nd := Multiset.nodup_of_le (Multiset.le_add_right _ _) nd
      exact fun u p => ab le_rfl nd u (Multiset.mem_add.mpr (.inr p))
    · exact ⟨by rw [hL,tens_cons]; exact .inr t,
        low t.le (fun u _ p q => ap u p q) (.inl (ab (Multiset.le_add_right _ _) nd))⟩
  -- a segment without the new tensors
  have seg {s : List (Item (Arm ι) (Token ι))}
      (g : Good (Side (andVal a c :: andVal b d :: l)) s)
      (nX : X ∉ s.map Item.at_) (nY : Y ∉ s.map Item.at_) :
      Good (Side L) s ∧ C ∉ s.map Item.at_ ∧ W ∉ s.map Item.at_ := by
    have k (e) (m : e ∈ s) := old (g.1 e m).1 (fun h => nX (h ▸ List.mem_map_of_mem m))
      (fun h => nY (h ▸ List.mem_map_of_mem m))
    refine ⟨⟨fun e m => ⟨(k e m).1,(g.1 e m).2⟩,g.2⟩,?_,?_⟩ <;>
    · intro m
      obtain ⟨e,m,q⟩ := List.mem_map.mp m
      first | exact (k e m).2.1 q | exact (k e m).2.2 q
  have cX {u v} (k : Side (andVal a c :: andVal b d :: l) X u v) :
      u ∈ a.toks ∧ v ∈ c.toks ∨ u ∈ c.toks ∧ v ∈ a.toks := k.2
  have cY {u v} (k : Side (andVal a c :: andVal b d :: l) Y u v) :
      u ∈ b.toks ∧ v ∈ d.toks ∨ u ∈ d.toks ∧ v ∈ b.toks := k.2
  have CX {u v} (k : Side (andVal a c :: andVal b d :: l) X u v) : Side L C u v := by
    refine ⟨tC,?_⟩
    have := cX k
    simp only [C,toks_and,toks_both,Multiset.mem_add]; tauto
  have CY {u v} (k : Side (andVal a c :: andVal b d :: l) Y u v) : Side L C u v := by
    refine ⟨tC,?_⟩
    have := cY k
    simp only [C,toks_and,toks_both,Multiset.mem_add]; tauto
  have rot {e : Item (Arm ι) (Token ι)} (m : e ∈ r) :
      ∃ t, Alternating (Side (andVal a c :: andVal b d :: l)) (flip (α:=ι)) (e :: t) ∧
        ∀ f, f ∈ r ↔ f ∈ e :: t := by
    obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp m
    refine ⟨y ++ x,?_,fun f => by simp; tauto⟩
    rcases x with _|⟨x,xs⟩
    · simpa using al
    · simpa using al.rotate
  -- one of the two new tensors
  have single {T : Arm ι} (hT : T = X ∨ T = Y) (m : T ∈ r.map Item.at_)
      (n : ∀ T', T' = X ∨ T' = Y → T' ≠ T → T' ∉ r.map Item.at_) : False := by
    obtain ⟨e,m',rfl⟩ := List.mem_map.mp m
    obtain ⟨t,at',mem⟩ := rot m'
    have g := at'.good
    have nd := g.2
    rw [List.map_cons,List.nodup_cons] at nd
    have no {T'} (h : T' = X ∨ T' = Y) : T' ∉ t.map Item.at_ := by
      by_cases q : T' = e.at_
      · rw [q]; exact nd.1
      · intro k
        obtain ⟨f,k',rfl⟩ := List.mem_map.mp k
        exact n _ h q (List.mem_map_of_mem ((mem f).mpr (List.mem_cons_of_mem _ k')))
    obtain ⟨gt,nC,-⟩ := seg (g.sub (List.sublist_cons_self _ _)) (no (.inl rfl)) (no (.inr rfl))
    have k := g.1 e (by simp)
    have kC : Side L C e.a e.b := by
      rcases hT with q|q <;> rw [q] at k
      · exact CX k
      · exact CY k
    refine nice (⟨C,e.a,e.b⟩ :: t) ⟨by simp,⟨?_,?_⟩,?_⟩
    · intro f m
      rcases List.mem_cons.mp m with rfl|m
      · exact kC
      · exact gt.1 f m
    · exact List.nodup_cons.mpr ⟨nC,gt.2⟩
    · have c := at'.closed
      rw [Cycle.chain_coe_cons] at c ⊢
      cases t with
      | nil => simpa [Next] using c
      | cons f t =>
        rw [List.cons_append] at c ⊢
        obtain ⟨p,q⟩ := List.isChain_cons_cons.mp c
        refine List.isChain_cons_cons.mpr ⟨p,?_⟩
        rw [← List.cons_append,List.isChain_append] at q ⊢
        exact ⟨q.1,List.isChain_singleton _,by simpa [Next] using q.2.2⟩
  by_cases mX : X ∈ r.map Item.at_ <;> by_cases mY : Y ∈ r.map Item.at_
  · obtain ⟨e,m,he⟩ := List.mem_map.mp mX
    obtain ⟨f,n,hf⟩ := List.mem_map.mp mY
    obtain ⟨t,at',mem⟩ := rot m
    have XY : X ≠ Y := by
      intro q
      obtain ⟨p,hp⟩ := supp_nonempty a.2
      have hp : p ∈ a.toks := hp
      have : p ∈ b.toks := by
        have e : a.toks = b.toks := congrArg Prod.fst q
        rw [← e]; exact hp
      have nd := h.distinct
      rw [hL,bag_cons,toks_and,toks_and,add_assoc] at nd
      exact add_apart (Multiset.nodup_of_le (Multiset.le_add_right _ _) nd) hp this
    have nt : f ∈ t := ((List.mem_cons.mp ((mem f).mp n)).resolve_left
      (fun q => XY (he.symm.trans ((congrArg Item.at_ q).symm.trans hf))))
    obtain ⟨s,q,rfl⟩ := List.mem_iff_append.mp nt
    have g := at'.good
    have nd := g.2
    simp only [List.map_cons,List.map_append,List.nodup_cons,List.nodup_append,List.mem_append,
      List.mem_cons,he,hf] at nd
    have gs := g.sub ((List.sublist_append_left s (f :: q)).trans (List.sublist_cons_self _ _))
    have gq := g.sub (((List.sublist_cons_self f q).trans (List.sublist_append_right s _)).trans
      (List.sublist_cons_self _ _))
    obtain ⟨Gs,sC,sW⟩ := seg gs (by tauto) (by
      intro k; exact nd.2.2.2 _ k _ (.inl rfl) rfl)
    obtain ⟨Gq,qC,qW⟩ := seg gq (by tauto) (by tauto)
    have ke := cX (he ▸ g.1 e (by simp))
    have kf := cY (hf ▸ g.1 f (by simp))
    have at' : Alternating (Side (andVal a c :: andVal b d :: l)) flip (e :: s ++ f :: q) := at'
    have s₁ := at'.segment
    have s₂ := at'.rotate.segment
    have mk {u v} (k : u ∈ a.toks + b.toks ∧ v ∈ c.toks + d.toks ∨
        u ∈ c.toks + d.toks ∧ v ∈ a.toks + b.toks) : Side L C u v :=
      ⟨tC,by simpa only [C,toks_and,toks_both] using k⟩
    simp only [Multiset.mem_add] at mk
    rcases ke with ⟨e₁,e₂⟩|⟨e₁,e₂⟩ <;> rcases kf with ⟨f₁,f₂⟩|⟨f₁,f₂⟩
    · exact nice _ (close s₁ Gs (mk (.inl ⟨.inr f₁,.inl e₂⟩)) sC)
    · exact nice _ (close s₂ Gq (n:=W) ⟨tW,.inl ⟨e₁,f₂⟩⟩ qW)
    · exact nice _ (close s₁ Gs (n:=W) ⟨tW,.inr ⟨f₁,e₂⟩⟩ sW)
    · exact nice _ (close s₁ Gs (mk (.inr ⟨.inr f₁,.inl e₂⟩)) sC)
  · exact single (.inl rfl) mX (fun T h n => by
      rcases h with rfl|rfl
      · exact (n rfl).elim
      · exact mY)
  · exact single (.inr rfl) mY (fun T h n => by
      rcases h with rfl|rfl
      · exact mX
      · exact (n rfl).elim)
  · exact nice r ⟨al.ne,(seg al.good mX mY).1,al.closed⟩

end Logical

/-! ## Proposition 59. Deletion -/

/-- A list that arises by deleting the wires of S. -/
theorem delete_raw (h : Raw name l) (b : bag m = keep S (bag l))
    (t : ∀ Q, Tens m Q → ∃ P, Tens l P ∧ Q = (keep S P.1,keep S P.2))
    (n : ∀ v ∈ m, Named name v.1 v.2) : Raw name m := by
  have d : (bag m).Nodup := by rw [b]; exact h.distinct.filter _
  refine raw_of d n ?_ ?_
  · intro u k
    rw [b] at k ⊢
    obtain ⟨k,o⟩ := Multiset.mem_filter.mp k
    exact Multiset.mem_filter.mpr ⟨h.paired u k,o⟩
  rw [nice_iff_cycle d]
  intro r al
  choose! π hπ using t
  have g := al.good
  refine (nice_iff_cycle h.distinct).mp h.nice (r.map fun e => ⟨π e.at_,e.a,e.b⟩)
    ⟨by simpa using al.ne,⟨?_,?_⟩,?_⟩
  · intro e n
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp n
    have k := g.1 f m
    obtain ⟨p,q⟩ := hπ _ k.1
    refine ⟨p,?_⟩
    have k := k.2
    rw [q] at k
    simp only [keep,Multiset.mem_filter] at k
    tauto
  · rw [List.map_map]
    refine List.Nodup.map_on ?_ (List.Nodup.of_map _ g.2)
    intro e m f n q
    apply List.inj_on_of_nodup_map g.2 m n
    have q : π e.at_ = π f.at_ := q
    rw [(hπ _ (g.1 e m).1).2,(hπ _ (g.1 f n).1).2,q]
  · rw [← Cycle.map_coe,Cycle.chain_map]
    exact al.closed

/-! ## Proposition 57. An atomic cut with one witness -/

section Yank
variable {x : ι} {s : Bool} {T : Expansion ι}

/-- The other end of x becomes the sum T. -/
def put (x : ι) (s : Bool) (T : Expansion ι) (u : Token ι) : Expansion ι :=
  if u = (x,!s) then T else .one u.1

lemma put_cases {y : ι} (k : y ∈ (put x s T u).terms) : u = (x,!s) ∧ y ∈ T.terms ∨ y = u.1 := by
  unfold put at k
  split_ifs at k with e
  · exact .inl ⟨e,k⟩
  · exact .inr (Multiset.mem_singleton.mp k)

lemma mem_put {M : Multiset (Token ι)} : u ∈ spread (put x s T) M ↔
    u ∈ M ∧ u ≠ (x,!s) ∨ (x,!s) ∈ M ∧ u.2 = !s ∧ u.1 ∈ T.terms := by
  obtain ⟨y,r⟩ := u
  rw [mem_spread]
  constructor
  · rintro ⟨z,m,k⟩
    unfold put at k
    split_ifs at k with e
    · cases e
      exact .inr ⟨m,rfl,k⟩
    · obtain rfl := Multiset.mem_singleton.mp k
      exact .inl ⟨m,e⟩
  · rintro (⟨m,n⟩|⟨m,e,k⟩)
    · exact ⟨y,m,by rw [put,ite_eq_right n]; exact Multiset.mem_singleton_self _⟩
    · have e : r = !s := e
      rw [e]
      exact ⟨x,m,by rw [put,ite_eq_left rfl]; exact k⟩

lemma nodup_spread {f : Token ι → Expansion κ} {M : Multiset (Token ι)} (d : M.Nodup)
    (one : ∀ u ∈ M, (f u).terms.Nodup)
    (two : ∀ u ∈ M, ∀ v ∈ M, u.2 = v.2 → ∀ y, y ∈ (f u).terms → y ∈ (f v).terms → u = v) :
    (spread f M).Nodup := by
  refine Multiset.nodup_bind.mpr ⟨fun u m => (one u m).map fun a b e => congrArg Prod.fst e,?_⟩
  have key : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → Disjoint ((f u).terms.map (·,u.2)) ((f v).terms.map (·,v.2)) := ?_
  · induction M using Quotient.inductionOn with
    | _ l =>
      refine ⟨l,rfl,?_⟩
      exact (Multiset.coe_nodup.mp d).imp_of_mem fun a b ne => key _ a _ b ne
  intro u hu v hv ne
  refine Multiset.disjoint_left.mpr fun {y} p q => ne ?_
  obtain ⟨a,m,rfl⟩ := Multiset.mem_map.mp p
  obtain ⟨b,n,e⟩ := Multiset.mem_map.mp q
  cases congrArg Prod.fst e
  exact two u hu v hv (congrArg Prod.snd e).symm _ m n

/-- The cut with one witness x of the sign s against the sum T. -/
abbrev wireCut (a : ℕ) (s : Bool) (x : ι) (T : Expansion ι) : Val ι :=
  andVal ⟨lit a s,(Expansion.one x : Expansion ι)⟩ ⟨lit a (!s),T⟩

lemma toks_wire {a : ℕ} : (wireCut a s x T).toks = {(x,s)} + T.terms.map (·,!s) := by
  rw [wireCut,toks_and,toks_supp,toks_supp]
  congr 1
  rw [supp_lit]

lemma wire_tens {a : ℕ} : Tens (wireCut a s x T :: l) ({(x,s)},T.terms.map (·,!s)) := by
  rw [tens_cons,arms_and]
  refine .inl (.inl (Prod.ext ?_ ?_))
  · exact (supp_lit (a:=a) (s:=s) (Expansion.one x : Expansion ι)).symm
  · exact (supp_lit (a:=a) (s:=!s) T).symm

lemma wire_apart {a : ℕ} (h : Raw name (wireCut a s x T :: l)) : x ∉ T.terms := by
  intro k
  refine h.proper (u:=(x,s)) (v:=(x,!s)) (link_iff_side.mpr ⟨_,wire_tens,.inl ⟨by simp,?_⟩⟩) rfl
  exact Multiset.mem_map_of_mem _ k

/-- The other end of x lies outside the cut. -/
lemma other_end {a : ℕ} (h : Raw name (wireCut a s x T :: l)) : (x,!s) ∈ bag l := by
  have := h.paired (x,s) (by rw [bag_cons,toks_wire]; simp)
  rw [bag_cons,toks_wire] at this
  rcases Multiset.mem_add.mp this with k|k
  · rcases Multiset.mem_add.mp k with k|k
    · exact absurd (congrArg Prod.snd (show (x,!s) = (x,s) from Multiset.mem_singleton.mp k)) (by simp)
    · obtain ⟨y,k',e⟩ := Multiset.mem_map.mp k
      cases congrArg Prod.fst e
      exact (wire_apart h k').elim
  · exact k

theorem yank_raw {a : ℕ} (h : Raw name (wireCut a s x T :: l)) (b : bag m = spread (put x s T) (bag l))
    (t : ∀ Q, Tens m Q ↔ ∃ P, Tens l P ∧ Q = (spread (put x s T) P.1,spread (put x s T) P.2))
    (n : ∀ v ∈ m, Named name v.1 v.2) : Raw name m := by
  have nd := h.distinct
  rw [bag_cons,toks_wire] at nd
  have nd' := (Multiset.nodup_add.mp nd).2.1
  have x₀ : (x,s) ∈ bag (wireCut a s x T :: l) := by
    rw [bag_cons,toks_wire]; simp
  have f₁ : Ports.flip (x,s) = (x,!s) := rfl
  have f₂ : Ports.flip (x,!s) = (x,s) := by simp [Ports.flip]
  have cutL {u} (k : u.1 ∈ T.terms) (e : u.2 = !s) : u ∉ bag l := fun q =>
    add_apart nd (by
      obtain ⟨y,r⟩ := u; cases e
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ k))) q
  have xl : (x,s) ∉ bag l := fun q => add_apart nd (by simp) q
  have xT := wire_apart h
  have xb := other_end h
  have d : (bag m).Nodup := by
    rw [b]
    refine nodup_spread nd' ?_ ?_
    · intro u _
      unfold put
      split_ifs
      · have := (Multiset.nodup_add.mp (Multiset.nodup_add.mp nd).1).2.1
        exact Multiset.Nodup.of_map _ this
      · exact Multiset.nodup_singleton _
    · intro u hu v hv e y p q
      unfold put at p q
      split_ifs at p q with i j j
      · rw [i,j]
      · have := Multiset.mem_singleton.mp q
        exact (cutL (u:=v) (this ▸ p) (by rw [← e,i]) hv).elim
      · have := Multiset.mem_singleton.mp p
        exact (cutL (u:=u) (this ▸ q) (by rw [e,j]) hu).elim
      · exact Prod.ext ((Multiset.mem_singleton.mp p).symm.trans (Multiset.mem_singleton.mp q)) e
  have mm {u} : u ∈ bag m ↔ u ∈ bag l ∧ u ≠ (x,!s) ∨ u.2 = !s ∧ u.1 ∈ T.terms := by
    rw [b,mem_put]; tauto
  have big {u} : u ∈ bag (wireCut a s x T :: l) ↔
      u = (x,s) ∨ (u.1 ∈ T.terms ∧ u.2 = !s) ∨ u ∈ bag l := by
    rw [bag_cons,toks_wire,Multiset.mem_add,Multiset.mem_add,Multiset.mem_singleton,or_assoc]
    refine or_congr_right (or_congr_left ⟨?_,?_⟩)
    · intro k
      obtain ⟨y,k',rfl⟩ := Multiset.mem_map.mp k
      exact ⟨k',rfl⟩
    · obtain ⟨y,r⟩ := u
      rintro ⟨k,e⟩
      cases e
      exact Multiset.mem_map_of_mem _ k
  refine raw_of d n ?_ ?_
  · intro u k
    have old : flip u ∈ bag (wireCut a s x T :: l) := by
      apply h.paired
      rw [big]
      rcases mm.mp k with k|k <;> tauto
    rw [mm]
    rcases big.mp old with e|⟨p,q⟩|k'
    · -- u is the replaced end
      have e : u = (x,!s) := by rw [← Ports.flip_flip u,e]; rfl
      rcases mm.mp k with k|k
      · exact (k.2 e).elim
      · rw [e] at k; exact (xT k.2).elim
    · exact .inr ⟨q,p⟩
    · refine .inl ⟨k',fun e => ?_⟩
      have e : u = (x,s) := by rw [← Ports.flip_flip u,e,f₂]
      rcases mm.mp k with k|k
      · exact xl (e ▸ k.1)
      · rw [e] at k; exact absurd k.1 (by simp)
  -- links before and after
  have low {P} (t : Tens l P) {u} (k : u ∈ P.1 ∨ u ∈ P.2) : u ∈ bag l :=
    Multiset.mem_of_le t.le (by simpa using k)
  have mput {P} (t : Tens l P) {u} : (u ∈ spread (put x s T) P.1 ↔
      u ∈ P.1 ∧ u ≠ (x,!s) ∨ (x,!s) ∈ P.1 ∧ u.2 = !s ∧ u.1 ∈ T.terms) ∧
      (u ∈ spread (put x s T) P.2 ↔
      u ∈ P.2 ∧ u ≠ (x,!s) ∨ (x,!s) ∈ P.2 ∧ u.2 = !s ∧ u.1 ∈ T.terms) := ⟨mem_put,mem_put⟩
  let New (u : Token ι) := u.2 = !s ∧ u.1 ∈ T.terms
  have nx : ¬ New (x,!s) := fun k => xT k.2
  have newl {u} (k : New u) : u ∉ bag l := cutL k.2 k.1
  have linkm {u v} : Link m u v ↔ (Link l u v ∧ u ≠ (x,!s) ∧ v ≠ (x,!s)) ∨
      (New u ∧ Link l (x,!s) v ∧ v ≠ (x,!s)) ∨ (New v ∧ Link l u (x,!s) ∧ u ≠ (x,!s)) ∨
      (New u ∧ New v ∧ Link l (x,!s) (x,!s)) := by
    simp only [link_iff_side,Side,t]
    constructor
    · rintro ⟨_,⟨P,tP,rfl⟩,k⟩
      simp only [(mput tP).1,(mput tP).2] at k
      rcases k with ⟨p|p,q|q⟩|⟨p|p,q|q⟩
      · exact .inl ⟨⟨P,tP,.inl ⟨p.1,q.1⟩⟩,p.2,q.2⟩
      · exact .inr (.inr (.inl ⟨q.2,⟨P,tP,.inl ⟨p.1,q.1⟩⟩,p.2⟩))
      · exact .inr (.inl ⟨p.2,⟨P,tP,.inl ⟨p.1,q.1⟩⟩,q.2⟩)
      · exact .inr (.inr (.inr ⟨p.2,q.2,⟨P,tP,.inl ⟨p.1,q.1⟩⟩⟩))
      · exact .inl ⟨⟨P,tP,.inr ⟨p.1,q.1⟩⟩,p.2,q.2⟩
      · exact .inr (.inr (.inl ⟨q.2,⟨P,tP,.inr ⟨p.1,q.1⟩⟩,p.2⟩))
      · exact .inr (.inl ⟨p.2,⟨P,tP,.inr ⟨p.1,q.1⟩⟩,q.2⟩)
      · exact .inr (.inr (.inr ⟨p.2,q.2,⟨P,tP,.inr ⟨p.1,q.1⟩⟩⟩))
    · rintro (⟨⟨P,tP,k⟩,a,b⟩|⟨a,⟨P,tP,k⟩,b⟩|⟨a,⟨P,tP,k⟩,b⟩|⟨a,b,⟨P,tP,k⟩⟩) <;>
      refine ⟨_,⟨P,tP,rfl⟩,?_⟩ <;> simp only [(mput tP).1,(mput tP).2] <;>
      rcases k with k|k <;> [left;right;left;right;left;right;left;right] <;> constructor <;> tauto
  have linkL {u v} : Link (wireCut a s x T :: l) u v ↔
      (u = (x,s) ∧ New v) ∨ (New u ∧ v = (x,s)) ∨ Link l u v := by
    simp only [link_iff_side,Side,tens_cons,arms_and]
    have e₁ : Perm.Val.toks (⟨lit a s,(Expansion.one x : Expansion ι)⟩ : Val ι) = {(x,s)} :=
      supp_lit _
    have e₂ : Perm.Val.toks (⟨lit a (!s),T⟩ : Val ι) = T.terms.map (·,!s) := supp_lit _
    have mT {u : Token ι} : u ∈ T.terms.map (·,!s) ↔ New u := by
      obtain ⟨y,r⟩ := u
      constructor
      · intro k
        obtain ⟨z,k',e⟩ := Multiset.mem_map.mp k
        cases e
        exact ⟨rfl,k'⟩
      · rintro ⟨e,k⟩
        cases e
        exact Multiset.mem_map_of_mem _ k
    rw [e₁,e₂]
    constructor
    · rintro ⟨P,(rfl|k|k)|tP,q⟩
      · simp only [Multiset.mem_singleton,mT] at q
        tauto
      · exact k.elim
      · exact k.elim
      · exact .inr (.inr ⟨P,tP,q⟩)
    · rintro (⟨p,q⟩|⟨p,q⟩|⟨P,tP,q⟩)
      · exact ⟨_,.inl (.inl rfl),.inl ⟨Multiset.mem_singleton.mpr p,mT.mpr q⟩⟩
      · exact ⟨_,.inl (.inl rfl),.inr ⟨mT.mpr p,Multiset.mem_singleton.mpr q⟩⟩
      · exact ⟨P,.inr tP,q⟩
  have irr : ¬ Link l (x,!s) (x,!s) := fun k =>
    h.proper (link_cons.mpr (.inr k)) rfl
  have lin {u v} (k : Link l u v) : u ∈ bag l ∧ v ∈ bag l := Link.mem k
  intro U ne cl k
  have inm {u} (hu : u ∈ U) : u ∈ bag m := by
    obtain ⟨v,⟨-,q⟩,-⟩ := k u hu
    exact (Link.mem q).1
  have nxs : (x,s) ∉ U := fun q => (mm.mp (inm q)).elim (fun q => xl q.1) fun q =>
    absurd q.1 (by simp)
  have nxb : (x,!s) ∉ U := fun q => nxs (f₂ ▸ cl _ q)
  by_cases e : ∃ y ∈ U, New y
  · obtain ⟨y,yU,hy⟩ := e
    have uniq {z} (zU : z ∈ U) (hz : New z) : z = y := by
      obtain ⟨p,⟨pU,lp⟩,-⟩ := k y yU
      obtain ⟨q,-,uq⟩ := k p pU
      have sy : Link m p y := by obtain ⟨a,b,c⟩ := lp; exact ⟨a,b,c.symm⟩
      have sz : Link m p z := by
        rw [linkm] at sy ⊢
        rcases sy with q|q|q|q
        · exact (newl hy (lin q.1).2).elim
        · exact (newl hy (lin q.2.1).2).elim
        · exact .inr (.inr (.inl ⟨hz,q.2⟩))
        · exact (irr q.2.2).elim
      exact (uq z ⟨zU,sz⟩).trans (uq y ⟨yU,sy⟩).symm
    refine h.nice (insert (x,s) (insert (x,!s) U)) ⟨(x,s),.inl rfl⟩ ?_ ?_
    · rintro u (rfl|rfl|u')
      · right; left; rfl
      · left; exact f₂
      · right; right; exact cl u u'
    rintro u (rfl|rfl|u')
    · refine ⟨y,⟨by right; right; exact yU,linkL.mpr (.inl ⟨rfl,hy⟩)⟩,?_⟩
      rintro v ⟨v',q⟩
      rcases linkL.mp q with q|q|q
      · rcases v' with rfl|rfl|v'
        · exact absurd q.2.1 (by simp)
        · exact (nx q.2).elim
        · exact uniq v' q.2
      · exact absurd q.1.1 (by simp)
      · exact (xl (lin q).1).elim
    · obtain ⟨p,⟨pU,lp⟩,up⟩ := k y yU
      have lx : Link l (x,!s) p := by
        rcases linkm.mp lp with q|q|q|q
        · exact (newl hy (lin q.1).1).elim
        · exact q.2.1
        · exact (newl hy (lin q.2.1).1).elim
        · exact (irr q.2.2).elim
      refine ⟨p,⟨by right; right; exact pU,linkL.mpr (.inr (.inr lx))⟩,?_⟩
      rintro v ⟨v',q⟩
      rcases linkL.mp q with q|q|q
      · exact absurd (congrArg Prod.snd q.1) (by simp)
      · exact (nx q.1).elim
      · rcases v' with rfl|rfl|v'
        · exact (xl (lin q).2).elim
        · exact (irr q).elim
        · refine up v ⟨v',linkm.mpr (.inr (.inl ⟨hy,q,fun e => nxb (e ▸ v')⟩))⟩
    · by_cases uy : New u
      · obtain rfl := uniq u' uy
        refine ⟨(x,s),⟨by left; rfl,linkL.mpr (.inr (.inl ⟨uy,rfl⟩))⟩,?_⟩
        rintro v ⟨v',q⟩
        rcases linkL.mp q with q|q|q
        · exact (nxs (q.1 ▸ u')).elim
        · exact q.2
        · exact (newl uy (lin q).1).elim
      obtain ⟨p,⟨pU,lp⟩,up⟩ := k u u'
      have ux : u ≠ (x,!s) := fun e => nxb (e ▸ u')
      by_cases py : New p
      · obtain rfl := uniq pU py
        have lx : Link l u (x,!s) := by
          rcases linkm.mp lp with q|q|q|q
          · exact (newl py (lin q.1).2).elim
          · exact (uy q.1).elim
          · exact q.2.1
          · exact (uy q.1).elim
        refine ⟨(x,!s),⟨by right; left; rfl,linkL.mpr (.inr (.inr lx))⟩,?_⟩
        rintro v ⟨v',q⟩
        rcases linkL.mp q with q|q|q
        · exact (nxs (q.1 ▸ u')).elim
        · exact (uy q.1).elim
        · rcases v' with rfl|rfl|v'
          · exact (xl (lin q).2).elim
          · rfl
          · have := up v ⟨v',linkm.mpr (.inl ⟨q,ux,fun e => nxb (e ▸ v')⟩)⟩
            rw [this] at q
            exact (newl py (lin q).2).elim
      · have lx : Link l u p := by
          rcases linkm.mp lp with q|q|q|q
          · exact q.1
          · exact (uy q.1).elim
          · exact (py q.1).elim
          · exact (uy q.1).elim
        refine ⟨p,⟨by right; right; exact pU,linkL.mpr (.inr (.inr lx))⟩,?_⟩
        rintro v ⟨v',q⟩
        rcases linkL.mp q with q|q|q
        · exact (nxs (q.1 ▸ u')).elim
        · exact (uy q.1).elim
        · rcases v' with rfl|rfl|v'
          · exact (xl (lin q).2).elim
          · have := up y ⟨yU,linkm.mpr (.inr (.inr (.inl ⟨hy,q,ux⟩)))⟩
            exact (py (this ▸ hy)).elim
          · exact up v ⟨v',linkm.mpr (.inl ⟨q,ux,fun e => nxb (e ▸ v')⟩)⟩
  · push Not at e
    refine h.nice U ne cl fun u hu => ?_
    obtain ⟨p,⟨pU,lp⟩,up⟩ := k u hu
    have ux : u ≠ (x,!s) := fun e => nxb (e ▸ hu)
    have eqv {v} (hv : v ∈ U) : Link (wireCut a s x T :: l) u v ↔ Link m u v := by
      have vx : v ≠ (x,!s) := fun e => nxb (e ▸ hv)
      have u₁ : u ≠ (x,s) := fun e => nxs (e ▸ hu)
      have v₁ : v ≠ (x,s) := fun e => nxs (e ▸ hv)
      have nu := e u hu
      have nv := e v hv
      rw [linkL,linkm]
      constructor
      · rintro (q|q|q)
        · exact (u₁ q.1).elim
        · exact (nu q.1).elim
        · exact .inl ⟨q,ux,vx⟩
      · rintro (q|q|q|q)
        · exact .inr (.inr q.1)
        · exact (nu q.1).elim
        · exact (nv q.1).elim
        · exact (nu q.1).elim
    exact ⟨p,⟨pU,(eqv pU).mpr lp⟩,fun v q => up v ⟨q.1,(eqv q.1).mp q.2⟩⟩

end Yank

/-! ## Proposition 58. Duplication of a subnet -/

section Contraction
variable {s₁ s₂ : Tree ι A} {t : Val ι} {m : List (Val (ι × Bool))}

/-- A substructure on the wires of S that no alternating path leaves and enters again.
This is McKinley's condition that a substructure is a subnet. -/
def Subnet (S : Set ι) (l : List (Val ι)) : Prop :=
  Convex (Side l) (flip (α:=ι)) (fun u => u.1 ∈ S) (fun P => Within S (P.1 + P.2))

/-- The substitution on a typed tree. -/
def subV (f : Token ι → Expansion κ) (v : Val ι) : Val κ := ⟨v.1,sub f v.1 v.2⟩

lemma mem_copy {b c : Bool} {M : Multiset (Token ι)} {y : ι} {r : Bool} :
    ((y,c),r) ∈ spread (copy b) M ↔ (y,r) ∈ M ∧ c = b := by
  rw [mem_spread]
  constructor
  · rintro ⟨z,m,k⟩
    cases Multiset.mem_singleton.mp k
    exact ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩
    exact ⟨y,m,Multiset.mem_singleton_self _⟩

lemma mem_twice {c : Bool} {M : Multiset (Token ι)} {y : ι} {r : Bool} :
    ((y,c),r) ∈ spread (twice S) M ↔ (y,r) ∈ M ∧ (y ∈ S ∨ c = false) := by
  rw [mem_spread]
  constructor
  · rintro ⟨z,m,k⟩
    unfold twice at k
    split_ifs at k with q
    · rcases Multiset.mem_add.mp k with k|k <;> cases Multiset.mem_singleton.mp k <;>
      exact ⟨m,.inl q⟩
    · cases Multiset.mem_singleton.mp k
      exact ⟨m,.inr rfl⟩
  · rintro ⟨m,h⟩
    refine ⟨y,m,?_⟩
    unfold twice
    split_ifs with q
    · cases c
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))
      · exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
    · obtain rfl := h.resolve_left q
      exact Multiset.mem_singleton_self _

lemma spread_away {M : Multiset (Token ι)} (h : ∀ u ∈ M, u.1 ∉ S) :
    spread (twice S) M = spread (copy false) M :=
  spread_congr fun u m => ite_eq_right (h u m)

theorem contraction_raw (c : Contractible A)
    (h : Raw name (andVal ⟨A,contract c s₁ s₂⟩ t :: l)) (tS : Within S t.toks)
    (sS : ∀ u ∈ supp A s₁ + supp A s₂, u.1 ∉ S)
    (V : Subnet S (andVal ⟨A,contract c s₁ s₂⟩ t :: l))
    (b : bag m = spread (twice S) (bag l))
    (lift : ∀ Q, Tens m Q → ∃ P, Tens l P ∧ Lifted S P Q)
    (n : ∀ v ∈ m, Named (name ∘ Prod.fst) v.1 v.2) :
    Raw (name ∘ Prod.fst) (andVal (subV (copy false) ⟨A,s₁⟩) (subV (copy false) t) ::
      andVal (subV (copy false) ⟨A,s₂⟩) (subV (copy true) t) :: m) := by
  set L := andVal ⟨A,contract c s₁ s₂⟩ t :: l with hL
  set L' := andVal (subV (copy false) ⟨A,s₁⟩) (subV (copy false) t) ::
      andVal (subV (copy false) ⟨A,s₂⟩) (subV (copy true) t) :: m with hL'
  have ts (b : Bool) (v : Val ι) : (subV (copy b) v).toks = spread (copy b) v.toks := supp_sub _
  have e₁ : Perm.Val.toks (⟨A,s₁⟩ : Val ι) = supp A s₁ := rfl
  have e₂ : Perm.Val.toks (⟨A,s₂⟩ : Val ι) = supp A s₂ := rfl
  have e₃ : Perm.Val.toks (⟨A,contract c s₁ s₂⟩ : Val ι) = supp A s₁ + supp A s₂ := supp_ctr c _ _
  have bL : bag L = supp A s₁ + supp A s₂ + t.toks + bag l := by
    rw [hL,bag_cons,toks_and,e₃]
  have bL' : bag L' = spread (twice S) (bag L) := by
    rw [hL',bL,bag_cons,bag_cons,toks_and,toks_and,ts,ts,ts,ts,b,spread_add,spread_add,
      spread_away sS,spread_twice tS,spread_add,e₁,e₂,← add_assoc]
    congr 1
    exact add_add_add_comm _ _ _ _
  have nd := h.distinct
  rw [bL] at nd
  have d : (bag L').Nodup := by
    rw [bL']
    refine nodup_spread h.distinct ?_ ?_
    · intro u _
      unfold twice
      split_ifs
      · exact Multiset.nodup_add.mpr ⟨Multiset.nodup_singleton _,Multiset.nodup_singleton _,
          Multiset.disjoint_left.mpr fun {a} p q => by
            have := (Multiset.mem_singleton.mp p).symm.trans (Multiset.mem_singleton.mp q)
            exact absurd (congrArg Prod.snd this) (by simp)⟩
      · exact Multiset.nodup_singleton _
    · have fst {u : Token ι} {y : ι × Bool} (k : y ∈ (twice S u).terms) : y.1 = u.1 := by
        unfold twice at k
        split_ifs at k
        · rcases Multiset.mem_add.mp k with k|k <;> rw [Multiset.mem_singleton.mp k]
        · rw [Multiset.mem_singleton.mp k]
      exact fun u _ v _ e y p q => Prod.ext ((fst p).symm.trans (fst q)) e
  refine raw_of d ?_ ?_ ?_
  · have k := named_and.mp (h.named List.mem_cons_self)
    have k₁ := (named_ctr c s₁ s₂).mp k.1
    intro v q
    rcases List.mem_cons.mp q with rfl|q
    · exact named_and.mpr ⟨named_copy k₁.1 _,named_copy k.2 _⟩
    rcases List.mem_cons.mp q with rfl|q
    · exact named_and.mpr ⟨named_copy k₁.2 _,named_copy k.2 _⟩
    · exact n v q
  · rintro ⟨⟨y,c⟩,r⟩ q
    rw [bL'] at q ⊢
    obtain ⟨q,o⟩ := mem_twice.mp q
    exact mem_twice.mpr ⟨h.paired _ q,o⟩
  rw [nice_iff_cycle d]
  -- the data of the projection
  let C : Arm ι := (supp A s₁ + supp A s₂,t.toks)
  let C₁ : Arm (ι × Bool) := (spread (copy false) (supp A s₁),spread (copy false) t.toks)
  let C₂ : Arm (ι × Bool) := (spread (copy false) (supp A s₂),spread (copy true) t.toks)
  obtain ⟨v₁,hv₁⟩ := supp_nonempty s₁
  obtain ⟨vt,hvt⟩ := supp_nonempty t.2
  have hvt : vt ∈ t.toks := hvt
  have oC : ¬ Within S (C.1 + C.2) := fun k =>
    sS v₁ (Multiset.mem_add.mpr (.inl hv₁)) (k v₁ (by simp [C,hv₁]))
  have tC : Tens L C := by rw [hL,tens_cons,arms_and,e₃]; exact .inl (.inl rfl)
  let Rel (P : Arm ι) (Q : Arm (ι × Bool)) : Prop :=
    Tens L P ∧ P ≠ C ∧ Lifted S P Q ∨ P = C ∧ (Q = C₁ ∨ Q = C₂)
  have ex (Q) (q : Tens L' Q) : ∃ P, Rel P Q := by
    have fromS {P} (k : Arms A (contract c s₁ s₂) P)
        (e : Q = (spread (copy false) P.1,spread (copy false) P.2)) : ∃ P, Rel P Q := by
      have le := k.le
      rw [supp_ctr] at le
      have aw (u) (m : u ∈ P.1 + P.2) : u.1 ∉ S := sS u (Multiset.mem_of_le le m)
      refine ⟨P,.inl ⟨by rw [hL,tens_cons,arms_and]; exact .inl (.inr (.inl k)),?_,.inr ⟨?_,?_⟩⟩⟩
      · rintro rfl
        refine add_apart (Multiset.nodup_of_le (Multiset.le_add_right _ _) nd)
          (Multiset.mem_of_le le ?_) hvt
        simp [C,hvt]
      · obtain ⟨u,hu⟩ := k.ne.1
        exact fun k => aw u (by simp [hu]) (k u (by simp [hu]))
      · rw [e,spread_away fun u m => aw u (by simp [m]),spread_away fun u m => aw u (by simp [m])]
    have fromT {P} {b : Bool} (k : Arms t.1 t.2 P)
        (e : Q = (spread (copy b) P.1,spread (copy b) P.2)) : ∃ P, Rel P Q := by
      refine ⟨P,.inl ⟨by rw [hL,tens_cons,arms_and]; exact .inl (.inr (.inr k)),?_,
        .inl ⟨b,tS.mono k.le,e⟩⟩⟩
      rintro rfl
      exact oC (tS.mono k.le)
    rw [hL',tens_cons,tens_cons,arms_and,arms_and,ts,ts,ts,ts] at q
    rcases q with (q|q|q)|(q|q|q)|q
    · exact ⟨C,.inr ⟨rfl,.inl q⟩⟩
    · obtain ⟨P,k,e⟩ := arms_sub.mp q
      exact fromS ((arms_ctr c _ _).mpr (.inl k)) e
    · obtain ⟨P,k,e⟩ := arms_sub.mp q
      exact fromT k e
    · exact ⟨C,.inr ⟨rfl,.inr q⟩⟩
    · obtain ⟨P,k,e⟩ := arms_sub.mp q
      exact fromS ((arms_ctr c _ _).mpr (.inr k)) e
    · obtain ⟨P,k,e⟩ := arms_sub.mp q
      exact fromT k e
    · obtain ⟨P,k,e⟩ := lift Q q
      refine ⟨P,.inl ⟨by rw [hL,tens_cons]; exact .inr k,?_,e⟩⟩
      rintro rfl
      exact add_apart nd (by simp [hvt]) (Multiset.mem_of_le k.le (by simp [C,hvt] : vt ∈ C.1 + C.2))
  choose! π hπ using ex
  let ρ (u : Token (ι × Bool)) : Token ι := (u.1.1,u.2)
  have dC {u} (p : u ∈ C.1) (q : u ∈ C.2) : False := tC.apart h.distinct p q
  have D : Doubling (Side L) (flip (α:=ι)) (Side L') (flip (α:=ι × Bool)) (fun u => u.1 ∈ S)
      (fun P => Within S (P.1 + P.2)) π ρ (fun u => u.1.2) C₁ C₂ := by
    refine ⟨?_,fun _ => rfl,fun _ => rfl,fun _ => Iff.rfl,?_,?_,?_,?_,?_⟩
    · rintro Q ⟨⟨a,ca⟩,ra⟩ ⟨⟨b,cb⟩,rb⟩ ⟨q,k⟩
      rcases hπ Q q with ⟨tP,-,⟨c,-,e⟩|⟨-,e⟩⟩|⟨p,e⟩
      · refine ⟨tP,?_⟩
        rw [e] at k
        simp only [mem_copy] at k
        simp only [ρ]; tauto
      · refine ⟨tP,?_⟩
        rw [e] at k
        simp only [mem_twice] at k
        simp only [ρ]; tauto
      · rw [p]
        refine ⟨tC,?_⟩
        rcases e with e|e <;> rw [e] at k <;> simp only [C₁,C₂,mem_copy] at k <;>
        simp only [ρ,C,Multiset.mem_add] <;> tauto
    · rintro Q ⟨⟨a,ca⟩,ra⟩ ⟨⟨b,cb⟩,rb⟩ p ⟨q,k⟩
      rcases hπ Q q with ⟨tP,-,⟨c,-,e⟩|⟨o,e⟩⟩|⟨r,e⟩
      · rw [e] at k
        simp only [mem_copy] at k
        have p' := fun u m => p u (Multiset.mem_add.mpr m)
        rcases k with ⟨x,y⟩|⟨x,y⟩
        · exact ⟨p' _ (.inl x.1),p' _ (.inr y.1),x.2.trans y.2.symm⟩
        · exact ⟨p' _ (.inr x.1),p' _ (.inl y.1),x.2.trans y.2.symm⟩
      · exact (o p).elim
      · rw [r] at p; exact (oC p).elim
    · rintro Q R ⟨⟨a,ca⟩,ra⟩ ⟨⟨b,cb⟩,rb⟩ ⟨⟨x,cx⟩,rx⟩ ⟨⟨y,cy⟩,ry⟩ p e ⟨q,k⟩ ⟨r,k'⟩ s
      rcases hπ Q q with ⟨-,-,⟨c,-,f⟩|⟨o,f⟩⟩|⟨o,f⟩
      rotate_left
      · exact (o p).elim
      · rw [o] at p; exact (oC p).elim
      rw [e] at p f
      rcases hπ R r with ⟨-,-,⟨c',-,g⟩|⟨o,g⟩⟩|⟨o,g⟩
      rotate_left
      · exact (o p).elim
      · rw [o] at p; exact (oC p).elim
      rw [f] at k
      rw [g] at k'
      simp only [mem_copy] at k k'
      have : c = c' := by
        have s : ca = cx := s
        rcases k with k|k <;> rcases k' with k'|k' <;> exact k.1.2.symm.trans (s.trans k'.1.2)
      rw [← this] at g
      exact f.trans g.symm
    · rintro Q R a b x y p e ⟨q,-⟩ ⟨r,-⟩
      rcases hπ Q q with ⟨-,o,⟨c,w,f⟩|⟨-,f⟩⟩|⟨o,f⟩
      · exact (p w).elim
      · rcases hπ R r with ⟨-,-,⟨c,w,g⟩|⟨-,g⟩⟩|⟨o',g⟩
        · exact (p (e ▸ w)).elim
        · rw [← e] at g
          exact .inl (f.trans g.symm)
        · exact (o (e.trans o')).elim
      · rcases hπ R r with ⟨-,o',-⟩|⟨-,g⟩
        · exact (o' (e.symm.trans o)).elim
        · rcases f with f|f <;> rcases g with g|g
          · exact .inl (f.trans g.symm)
          · exact .inr (.inl ⟨f,g⟩)
          · exact .inr (.inr ⟨f,g⟩)
          · exact .inl (f.trans g.symm)
    · rintro ⟨⟨a,ca⟩,ra⟩ ⟨⟨b,cb⟩,rb⟩ ⟨-,k⟩
      simp only [C₁,mem_copy] at k
      rcases k with ⟨x,y⟩|⟨x,y⟩
      · exact .inr ⟨tS _ y.1,y.2,sS _ (Multiset.mem_add.mpr (.inl x.1))⟩
      · exact .inl ⟨tS _ x.1,x.2,sS _ (Multiset.mem_add.mpr (.inl y.1))⟩
    · rintro ⟨⟨a,ca⟩,ra⟩ ⟨⟨b,cb⟩,rb⟩ ⟨-,k⟩
      simp only [C₂,mem_copy] at k
      rcases k with ⟨x,y⟩|⟨x,y⟩
      · exact .inr ⟨tS _ y.1,y.2,sS _ (Multiset.mem_add.mpr (.inr x.1))⟩
      · exact .inl ⟨tS _ x.1,x.2,sS _ (Multiset.mem_add.mpr (.inr y.1))⟩
  exact D.no_cycle V ((nice_iff_cycle h.distinct).mp h.nice)

end Contraction

end PWS.LKStar.McKinley
