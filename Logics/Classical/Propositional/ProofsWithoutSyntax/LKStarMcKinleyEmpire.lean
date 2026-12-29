import ProofsWithoutSyntax.LKStarMcKinleyKingdom

/-!
# Kingdoms and deletable subnets

The kingdom of a set of wires is the smallest subnet around it. For the subtree against
a default weakening there is a subnet as in McKinley's Proposition 59.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Image PWS.LKStar.Graph
open Perm (Val andVal)

variable {ι : Type} {l m k : List (Val ι)} {P Q c : Arm ι} {S : Set ι} {name : ι → ℕ}

/-! ## Kingdoms -/

/-- A path between two places of a subnet does not use any tensor outside it. -/
lemma Subnet.stays (V : Subnet S l) : ∀ r : List (Item (Arm ι) (Token ι)),
    Good (Side l) r → List.IsChain (Next (Ports.flip (α:=ι))) r →
    (∃ e, r.head? = some e ∧ e.a.1 ∈ S) → (∃ e, r.getLast? = some e ∧ e.b.1 ∈ S) →
    ∀ e ∈ r, Within S (e.at_.1 + e.at_.2) := by
  intro r
  induction r with
  | nil => simp
  | cons f r ih =>
    rintro g ch ⟨_,he,ia⟩ ⟨z,hz,iz⟩
    cases he
    have inn : Within S (f.at_.1 + f.at_.2) := by
      by_contra no
      obtain ⟨q,rest,eq,hq,⟨y,hy,iy⟩,cq⟩ := first_run (w:=Ports.flip (α:=ι))
        (I:=fun u : Token ι => u.1 ∈ S) r f ch
        (fun z' hz' => by rw [hz] at hz'; cases hz'; exact iz)
      rw [eq] at g
      have gq : Good (Side l) q := g.sub (List.sublist_append_left _ _)
      refine V q gq cq ?_ ⟨f,hq,ia⟩ ⟨y,hy,iy⟩
      intro e m w
      obtain ⟨x,t,rfl⟩ := List.mem_iff_append.mp m
      have side := (gq.1 e (by simp))
      have ea : e.a.1 ∈ S := w _ (by
        rcases side.2 with h|h
        · exact Multiset.mem_add.mpr (.inl h.1)
        · exact Multiset.mem_add.mpr (.inr h.1))
      cases k : x.getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff.mp k] at hq
        cases hq; exact no w
      | some d =>
        have n := (List.isChain_append.mp cq).2.2 d k e rfl
        exact n.2 (by have q := congrArg Prod.fst n.1; exact (show d.b.1 = e.a.1 from q) ▸ ea)
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact inn
    cases r with
    | nil => cases m
    | cons h r =>
      obtain ⟨n,c⟩ := List.isChain_cons_cons.mp ch
      refine ih (g.sub (List.sublist_cons_self _ _)) c ⟨h,rfl,?_⟩ ⟨z,by simpa using hz,iz⟩ e m
      have side := (g.1 f (by simp)).2
      have q : f.b.1 = h.a.1 := by have q := congrArg Prod.fst n; exact q
      rw [← q]
      refine inn _ ?_
      rcases side with h|h
      · exact Multiset.mem_add.mpr (.inr h.2)
      · exact Multiset.mem_add.mpr (.inl h.2)

/-- McKinley's Lemma 37, for any family of subnets. -/
theorem subnet_inter (F : Set (Set ι)) (h : ∀ S ∈ F, Subnet S l) : Subnet (⋂₀ F) l := by
  rintro r g ch o ⟨e,he,ie⟩ ⟨f,hf,jf⟩
  have m := List.mem_of_head? he
  refine o e m fun u n S hS => ?_
  exact (h S hS).stays r g (ch.imp fun _ _ h => h.1) ⟨e,he,ie S hS⟩ ⟨f,hf,jf S hS⟩ e m u n

/-- The smallest subnet around a set of wire ends. -/
def kingdom (l : List (Val ι)) (M : Multiset (Token ι)) : Set ι := ⋂₀ {S | Subnet S l ∧ Within S M}

lemma kingdom_subnet (M : Multiset (Token ι)) : Subnet (kingdom l M) l :=
  subnet_inter _ fun _ h => h.1

lemma within_kingdom (M : Multiset (Token ι)) : Within (kingdom l M) M :=
  fun u m _ h => h.2 u m

lemma kingdom_le {M : Multiset (Token ι)} (V : Subnet S l) (h : Within S M) : kingdom l M ⊆ S :=
  fun _ m => m S ⟨V,h⟩

/-! ## Deletion -/

lemma arms_in {l : List (Val ι)} {P : Arm ι} (h : Tens l P ∨ Tens l P.swap) :
    (∀ u ∈ P.1, u ∈ bag l) ∧ ∀ u ∈ P.2, u ∈ bag l := by
  rcases h with h|h <;>
  exact ⟨fun u m => Multiset.mem_of_le h.le (by simp [m]),fun u m => Multiset.mem_of_le h.le (by simp [m])⟩

lemma arms_ne {l : List (Val ι)} {P : Arm ι} (h : Tens l P ∨ Tens l P.swap) :
    (∃ u, u ∈ P.1) ∧ ∃ u, u ∈ P.2 := by
  rcases h with ⟨_,-,h⟩|⟨_,-,h⟩
  · exact h.ne
  · exact h.ne.symm

/-- The set S can be deleted together with the second arm of P. -/
structure Deletes (l : List (Val ι)) (P : Arm ι) (S : Set ι) : Prop where
  subnet : Subnet S l
  sub : S ⊆ wires l
  gone : Within S P.2
  stays : ∀ u ∈ P.1, u.1 ∉ S
  clean : ∀ Q, Tens l Q → Q ≠ P → Q ≠ P.swap → Clean S Q
  above : ∀ Q, Tens l Q ∨ Tens l Q.swap → (∀ u ∈ P.1 + P.2, u ∈ Q.1) → ∀ u ∈ Q.2, u.1 ∉ S

lemma Joined.far {new : Prop} (j : Joined l m k new c) (b : Bool) {u v : Token ι}
    (h : u ∈ bag (cond b l m)) (k : v ∈ bag (cond b m l)) : u.1 ≠ v.1 := by
  cases b
  · exact (j.apart _ k _ h).symm
  · exact j.apart _ h _ k

lemma Joined.part {new : Prop} (j : Joined l m k new c) (b : Bool) (Q : Arm ι) :
    Tens k Q ↔ Tens (cond b l m) Q ∨ Tens (cond b m l) Q ∨ new ∧ Q = c := by
  rw [j.tens]
  cases b
  · exact or_left_comm
  · exact Iff.rfl

lemma Joined.arm {new : Prop} (j : Joined l m k new c) (n : new) (b : Bool) :
    (∀ u ∈ cond b c.1 c.2, u ∈ bag (cond b l m)) ∧ ∀ u ∈ cond b c.2 c.1, u ∈ bag (cond b m l) := by
  cases b
  · exact (j.arms n).symm
  · exact j.arms n

lemma delete_step {new : Prop} (j : Joined l m k new c) (b : Bool) {P : Arm ι} {S : Set ι}
    (t : Tens (cond b l m) P ∨ Tens (cond b l m) P.swap) (D : Deletes (cond b l m) P S)
    (cn : new → (∃ u, u ∈ c.1) ∧ ∃ u, u ∈ c.2) : ∃ S, Deletes k P S := by
  obtain ⟨V,w,g,s,cl,ab⟩ := D
  have pl := arms_in t
  have one (u : Token ι) (h : u ∈ bag (cond b m l)) : u.1 ∉ S := by
    intro i
    obtain ⟨s,z⟩ := w i
    exact j.far b z h rfl
  have only {M : Multiset (Token ι)} (h : ∀ u ∈ M, u ∈ bag (cond b l m)) :
      Within (S ∪ wires (cond b m l)) M ↔ Within S M := by
    refine ⟨fun k u m => (k u m).resolve_right ?_,fun k u m => .inl (k u m)⟩
    rintro ⟨t,z⟩
    exact j.far b (h u m) z rfl
  -- a tensor above P in the other part does not exist
  have none {Q : Arm ι} (h : Tens (cond b m l) Q ∨ Tens (cond b m l) Q.swap)
      (q : ∀ u ∈ P.1 + P.2, u ∈ Q.1) : False := by
    obtain ⟨u,hu⟩ := (arms_ne t).1
    exact j.far b (pl.1 u hu) ((arms_in h).1 u (q u (by simp [hu]))) rfl
  have old {Q : Arm ι} (h : Tens k Q ∨ Tens k Q.swap) :
      (Tens (cond b l m) Q ∨ Tens (cond b l m) Q.swap) ∨
      (Tens (cond b m l) Q ∨ Tens (cond b m l) Q.swap) ∨ new ∧ (Q = c ∨ Q.swap = c) := by
    rcases h with h|h <;> rcases (j.part b _).mp h with h|h|h <;> tauto
  by_cases up : new ∧ Within S (cond b c.1 c.2)
  · -- the other part disappears as well
    obtain ⟨n,up⟩ := up
    have cw : Within (S ∪ wires (cond b m l)) c.1 ∧ Within (S ∪ wires (cond b m l)) c.2 := by
      have a : Within (S ∪ wires (cond b m l)) (cond b c.1 c.2) := fun u h => .inl (up u h)
      have b' : Within (S ∪ wires (cond b m l)) (cond b c.2 c.1) :=
        fun u h => .inr ⟨u.2,(j.arm n b).2 u h⟩
      cases b
      · exact ⟨b',a⟩
      · exact ⟨a,b'⟩
    refine ⟨S ∪ wires (cond b m l),⟨?_,?_,fun u h => .inl (g u h),?_,?_,?_⟩⟩
    · rintro r gr ch o ⟨e,he,ie⟩ ⟨f,hf,jf⟩
      have tl : ∀ e ∈ r, Tens (cond b l m) e.at_ := by
        intro e m'
        rcases (j.part b _).mp (gr.1 e m').1 with h|h|⟨-,h⟩
        · exact h
        · exact (o e m' fun u n => .inr ⟨u.2,Multiset.mem_of_le h.le n⟩).elim
        · refine (o e m' ?_).elim
          rw [h]
          exact fun u n => (Multiset.mem_add.mp n).elim (cw.1 u) (cw.2 u)
      have gd : Good (Side (cond b l m)) r := ⟨fun e m' => ⟨tl e m',(gr.1 e m').2⟩,gr.2⟩
      have back {u : Token ι} (h : u ∈ bag (cond b l m)) (i : u.1 ∈ S ∪ wires (cond b m l)) : u.1 ∈ S :=
        i.resolve_right fun ⟨s,z⟩ => j.far b h z rfl
      refine V r gd (ch.imp fun _ _ h => ⟨h.1,fun k => h.2 (.inl k)⟩)
        (fun e m' h => o e m' fun u n => .inl (h u n)) ⟨e,he,?_⟩ ⟨f,hf,?_⟩
      · exact back (gd.1 e (List.mem_of_head? he)).mem.1 ie
      · exact back (gd.1 f (List.mem_of_getLast? hf)).mem.2 jf
    · rintro i (h|h)
      · exact j.keeps b (w h)
      · have := j.keeps (!b)
        cases b <;> exact this h
    · rintro u hu (h|⟨s',z⟩)
      · exact s u hu h
      · exact j.far b (pl.1 u hu) z rfl
    · intro Q hQ n₁ n₂
      rcases (j.part b _).mp hQ with h|h|⟨-,rfl⟩
      · have a := arms_in (.inl h)
        rw [Clean,only a.1,only a.2]
        exact cl Q h n₁ n₂
      · have a := arms_in (.inl h)
        exact ⟨fun _ u m => .inr ⟨u.2,a.2 u m⟩,fun _ u m => .inr ⟨u.2,a.1 u m⟩⟩
      · exact ⟨fun _ => cw.2,fun _ => cw.1⟩
    · intro Q hQ q u hu
      rcases old hQ with h|h|⟨-,h⟩
      · rintro (z|⟨s',z⟩)
        · exact ab Q h q u hu z
        · exact j.far b ((arms_in h).2 u hu) z rfl
      · exact (none h q).elim
      · exfalso
        -- the first arm of Q lies in the part of P
        obtain ⟨v,hv⟩ := (arms_ne t).1
        have vQ := q v (by simp [hv])
        have arm : Q.1 = cond b c.1 c.2 := by
          have a := (j.arm n b).2
          rcases h with rfl|h
          · cases b
            · exact (j.far false (pl.1 v hv) (a v vQ) rfl).elim
            · rfl
          · subst h
            cases b
            · rfl
            · exact (j.far true (pl.1 v hv) (a v vQ) rfl).elim
        exact s v hv (up v (arm ▸ vQ))
  · refine ⟨S,⟨j.subnet V w,w.trans (j.keeps b),g,s,?_,?_⟩⟩
    · intro Q hQ n₁ n₂
      rcases (j.part b _).mp hQ with h|h|⟨n,rfl⟩
      · exact cl Q h n₁ n₂
      · have a := arms_in (.inl h)
        obtain ⟨⟨u,hu⟩,v,hv⟩ := arms_ne (.inl h)
        exact ⟨fun k => (one u (a.1 u hu) (k u hu)).elim,fun k => (one v (a.2 v hv) (k v hv)).elim⟩
      · have no : ¬ Within S (cond b Q.1 Q.2) := fun k => up ⟨n,k⟩
        have no' : ¬ Within S (cond b Q.2 Q.1) := by
          intro k
          obtain ⟨u,hu⟩ : ∃ u, u ∈ cond b Q.2 Q.1 := by
            cases b
            · exact (cn n).1
            · exact (cn n).2
          exact one u ((j.arm n b).2 u hu) (k u hu)
        cases b
        · exact ⟨fun k => (no' k).elim,fun k => (no k).elim⟩
        · exact ⟨fun k => (no k).elim,fun k => (no' k).elim⟩
    · intro Q hQ q u hu
      rcases old hQ with h|h|⟨n,h⟩
      · exact ab Q h q u hu
      · exact (none h q).elim
      · obtain ⟨v,hv⟩ := (arms_ne t).1
        have vQ := q v (by simp [hv])
        have a := (j.arm n b).2
        have arm : Q.2 = cond b c.2 c.1 := by
          rcases h with rfl|h
          · cases b
            · exact (j.far false (pl.1 v hv) (a v vQ) rfl).elim
            · rfl
          · subst h
            cases b
            · rfl
            · exact (j.far true (pl.1 v hv) (a v vQ) rfl).elim
        exact one u (a u (arm ▸ hu))

theorem exists_delete (h : Raw name l) (P : Arm ι) (t : Tens l P ∨ Tens l P.swap) :
    ∃ S, Deletes l P S := by
  have nl : l ≠ [] := by
    rintro rfl
    rcases t with ⟨_,m,_⟩|⟨_,m,_⟩ <;> cases m
  revert P
  refine raw_induction (p:=fun l => ∀ P : Arm ι, Tens l P ∨ Tens l P.swap → ∃ S, Deletes l P S)
    ?_ ?_ ?_ h nl
  · rintro a i P t
    rcases t with ⟨_,m,k⟩|⟨_,m,k⟩ <;> simp at m <;> rcases m with rfl|rfl <;> exact k.elim
  · intro l m b e ih P t
    obtain ⟨S,V,w,x,y,z,a⟩ := ih P (by rwa [e,e])
    exact ⟨S,⟨(subnet_congr e).mp V,by unfold wires at w ⊢; rwa [← b],x,y,
      fun Q q => z Q ((e Q).mpr q),fun Q q => a Q (by rwa [e,e])⟩⟩
  · intro l m k new c j ih ik P t
    by_cases x : Tens l P ∨ Tens l P.swap
    · by_cases n : new
      · obtain ⟨S,D⟩ := ih P x
        exact delete_step j true x D fun _ => arms_ne (.inl ((j.tens c).mpr (.inr (.inr ⟨n,rfl⟩))))
      · obtain ⟨S,D⟩ := ih P x
        exact delete_step j true x D fun h => (n h).elim
    by_cases y : Tens m P ∨ Tens m P.swap
    · obtain ⟨S,D⟩ := ik P y
      exact delete_step j false y D fun n => arms_ne (.inl ((j.tens c).mpr (.inr (.inr ⟨n,rfl⟩))))
    obtain ⟨n,e⟩ : new ∧ (P = c ∨ P.swap = c) := by
      rcases t with h|h <;> rcases (j.tens _).mp h with h|h|h <;> tauto
    have ne := arms_ne t
    obtain ⟨b,a₁,a₂⟩ : ∃ b : Bool, (∀ u ∈ P.1, u ∈ bag (cond b m l)) ∧
        ∀ u ∈ P.2, u ∈ bag (cond b l m) := by
      rcases e with rfl|rfl
      · exact ⟨false,j.arms n⟩
      · exact ⟨true,(j.arms n).symm⟩
    refine ⟨wires (cond b l m),⟨j.subnet (subnet_all subset_rfl) subset_rfl,j.keeps b,
      fun u h => ⟨u.2,a₂ u h⟩,fun u h ⟨s,z⟩ => j.far b z (a₁ u h) rfl,?_,?_⟩⟩
    · intro Q hQ n₁ n₂
      rcases (j.part b _).mp hQ with h|h|⟨-,rfl⟩
      · have a := arms_in (.inl h)
        exact ⟨fun _ u m => ⟨u.2,a.2 u m⟩,fun _ u m => ⟨u.2,a.1 u m⟩⟩
      · have a := arms_in (.inl h)
        obtain ⟨⟨u,hu⟩,v,hv⟩ := arms_ne (.inl h)
        have no (u) (h : u ∈ bag (cond b m l)) : u.1 ∉ wires (cond b l m) :=
          fun ⟨s,z⟩ => j.far b z h rfl
        exact ⟨fun k => (no u (a.1 u hu) (k u hu)).elim,fun k => (no v (a.2 v hv) (k v hv)).elim⟩
      · rcases e with e|e
        · exact (n₁ e.symm).elim
        · exact (n₂ e.symm).elim
    · intro Q hQ q
      exfalso
      obtain ⟨⟨u,hu⟩,v,hv⟩ := ne
      have qu := q u (by simp [hu])
      have qv := q v (by simp [hv])
      have hQ' : (Tens (cond b l m) Q ∨ Tens (cond b l m) Q.swap) ∨
          (Tens (cond b m l) Q ∨ Tens (cond b m l) Q.swap) ∨ Q = c ∨ Q.swap = c := by
        rcases hQ with h|h <;> rcases (j.part b _).mp h with h|h|h <;> tauto
      rcases hQ' with h|h|h
      · exact j.far b ((arms_in h).1 u qu) (a₁ u hu) rfl
      · exact j.far b (a₂ v hv) ((arms_in h).1 v qv) rfl
      · obtain ⟨b₁,b₂⟩ := j.arms n
        rcases h with rfl|rfl
        · cases b
          · exact j.far false (a₂ v hv) (b₁ v qv) rfl
          · exact j.far true (b₁ u qu) (a₁ u hu) rfl
        · cases b
          · exact j.far false (b₂ u qu) (a₁ u hu) rfl
          · exact j.far true (a₂ v hv) (b₂ v qv) rfl

end PWS.LKStar.McKinley
