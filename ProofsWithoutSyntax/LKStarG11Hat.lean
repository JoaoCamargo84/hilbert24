import ProofsWithoutSyntax.LKStarG11Live

/-! # G11-b: marks on axioms only, and the redundancy of M3

`hat` moves all marks to the axioms and is the identity on ordinary proofs. Every step of the
kept family becomes a path without M3 between the images (`sim`). So M3 is not needed between
ordinary proofs, although it is not derivable for marked ones. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked.Slim

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree
open PWS.LKStar.Weak.Marked.Free
open PWS.LKStar.Weak.Marked.Small (Plain Nrm kill hat kill_kill kill_congr kill_none occurs_kill
  concl_kill nrm_hat SRule SStep)

variable {b : Bool} {p q s t u v : MPT} {x y z w : Addr} {A B C D E F : Formula}
  {r : URule} {f g : Addr → Prop} {n m d c : ℕ} {σ : Addr → Addr}

/-! ## Goodness -/

lemma wf_kill : (kill f p).WF ↔ p.WF := by
  induction p with
  | ax a c n =>
    simp only [kill]; split_ifs
    · exact ⟨fun h => h.1,fun h => ⟨h,by simp [MPT.concl,axOp]⟩⟩
    · rfl
  | star | mark => rfl
  | wk _ _ _ i | un _ _ _ i => simp only [kill,MPT.WF,i,concl_kill]
  | and _ _ _ i j | mix _ _ i j => simp only [kill,MPT.WF,i,j,concl_kill]

lemma good_kill : MGood (kill f p) ↔ MGood p := by
  simp only [MGood,wf_kill,concl_kill]

lemma concl_hat (k : Plain p) (h : MGood p) : (hat p).concl = p.concl :=
  (Small.near_hat (E := .lit 0 false) (F := .lit 0 false) k h).1.symm

lemma good_hat (k : Plain p) (h : MGood p) : MGood (hat p) :=
  (Small.near_hat (E := .lit 0 false) (F := .lit 0 false) k h).good h

lemma hat_embed (a : WPT) : hat (embed a) = embed a := by
  induction a with
  | ax => rfl
  | wk _ _ _ i | un _ _ _ i => simp only [embed,hat,i]
  | and _ _ _ i j | mix _ _ i j => simp only [embed,hat,i,j]

/-! ## New addresses -/

/-- The new addresses separate the roots and follow the rules. -/
def Sep (σ : Addr → Addr) (p : MPT) : Prop :=
  (∀ y, p.Principals y → ∀ d, σ (d::y) = d :: σ y) ∧
    ∀ y z, p.concl y ≠ none → p.concl z ≠ none → σ y <:+ σ z → y = z

/-- An occurrence is a root, or an input of a rule. -/
lemma chain (h : p.WF) : ∀ z, p.Occurs z →
    p.concl z ≠ none ∨ ∃ d w, z = d::w ∧ p.Principals w := by
  induction p with
  | star => intro z o; exact o.elim
  | ax a c n =>
    intro z o
    rcases o with rfl | rfl
    · exact .inl (by simp [MPT.concl,axOp])
    · exact .inl (by simp only [MPT.concl,axOp]; split_ifs <;> simp)
  | wk x A p i =>
    intro z o
    by_cases k : z = x
    · exact .inl (by simp [MPT.concl,addRoot,k])
    rcases o with rfl | o
    · exact (k rfl).elim
    rcases i h.1 z o with l | ⟨d,w,l,m⟩
    · exact .inl (by rwa [concl_wk_ne k])
    · exact .inr ⟨d,w,l,m⟩
  | mark x p i => intro z o; exact i h.1 z o
  | un r x p i =>
    intro z o
    by_cases k : z = x
    · subst z
      left
      simpa only [MPT.concl,unOp_self] using h.2.1
    rcases o with rfl | o
    · exact (k rfl).elim
    rcases i h.1 z o with l | ⟨d,w,l,m⟩
    · by_cases inp : z ∈ Inputs r x
      · obtain ⟨d,-,rfl⟩ := List.mem_map.mp inp
        exact .inr ⟨d,x,rfl,.inl rfl⟩
      · exact .inl (by simpa only [MPT.concl,unOp_of_ne _ _ k inp] using l)
    · exact .inr ⟨d,w,l,.inr m⟩
  | and x p q i j =>
    intro z o
    by_cases k : z = x
    · subst z
      left
      simpa [MPT.concl] using andSeq_live h.2.2.1 h.2.2.2.1
    by_cases k₀ : z = 0::x
    · exact .inr ⟨0,x,k₀,.inl rfl⟩
    by_cases k₁ : z = 1::x
    · exact .inr ⟨1,x,k₁,.inl rfl⟩
    rcases o with rfl | o | o
    · exact (k rfl).elim
    · rcases i h.1 z o with l | ⟨d,w,l,m⟩
      · left; rw [and_concl_of_ne k k₀ k₁]; exact or_ne_none_left l
      · exact .inr ⟨d,w,l,.inr (.inl m)⟩
    · rcases j h.2.1 z o with l | ⟨d,w,l,m⟩
      · left; rw [and_concl_of_ne k k₀ k₁]; cases hh : p.concl z <;> simp_all
      · exact .inr ⟨d,w,l,.inr (.inr m)⟩
  | mix p q i j =>
    intro z o
    rcases o with o | o
    · rcases i h.1 z o with l | ⟨d,w,l,m⟩
      · exact .inl (mix_ne_none_left l)
      · exact .inr ⟨d,w,l,.inl m⟩
    · rcases j h.2.1 z o with l | ⟨d,w,l,m⟩
      · exact .inl (mix_ne_none_right l)
      · exact .inr ⟨d,w,l,.inr m⟩

/-- An occurrence above a root is reached by rules. -/
lemma sep_up (h : MGood p) (e : Sep σ p) (m : p.concl y ≠ none) (o : p.Occurs z) (s : y <:+ z) :
    σ y <:+ σ z := by
  have ch := chain h.1
  obtain ⟨l,rfl⟩ := s
  induction l with
  | nil => exact List.suffix_refl _
  | cons a l i =>
    rcases ch _ o with k | ⟨d,w,k,m'⟩
    · have := h.2 y _ m k (List.suffix_append (a::l) y)
      rw [← this]
    · obtain ⟨rfl,rfl⟩ := List.cons.inj k
      have q := e.1 _ m' a
      change σ y <:+ σ (a :: l.append y)
      rw [q]
      exact (i (MPT.occurs_of_principals m')).trans (List.suffix_cons _ _)

lemma sep_iff (h : MGood p) (e : Sep σ p) (m : p.concl y ≠ none) (o : p.Occurs z) :
    σ y <:+ σ z ↔ y <:+ z := by
  refine ⟨fun s => ?_,sep_up h e m o⟩
  obtain ⟨c,hc,k⟩ := MPT.exists_root h.1 o
  have k' := sep_up h e hc o k
  rcases List.suffix_or_suffix_of_suffix s k' with i | i
  · rw [e.2 _ _ m hc i]; exact k
  · rw [← e.2 _ _ hc m i]; exact k

lemma Sep.wk (h : MGood (.wk x A p)) (e : Sep σ (.wk x A p)) : Sep σ p :=
  ⟨e.1,fun y z m n => e.2 y z (by rwa [concl_wk_ne (by rintro rfl; exact m h.1.2)])
    (by rwa [concl_wk_ne (by rintro rfl; exact n h.1.2)])⟩

lemma Sep.un (h : MGood (.un r x p)) (e : Sep σ (.un r x p)) : Sep σ p := by
  have up (d) := e.1 x (.inl rfl) d
  have root {y} (m : p.concl y ≠ none) (n : y ∉ Inputs r x) : (MPT.un r x p).concl y ≠ none := by
    have k : y ≠ x := by rintro rfl; exact m h.1.2.2
    simpa only [MPT.concl,unOp_of_ne _ _ k n] using m
  have nx {y} (m : p.concl y ≠ none) : y ≠ x := by rintro rfl; exact m h.1.2.2
  refine ⟨fun y m => e.1 y (.inr m),fun y z m n s => ?_⟩
  by_cases i : y ∈ Inputs r x
  · obtain ⟨d,-,rfl⟩ := List.mem_map.mp i
    rw [up] at s
    by_cases j : z ∈ Inputs r x
    · obtain ⟨d',-,rfl⟩ := List.mem_map.mp j
      rw [up] at s
      rw [(List.cons.inj (s.eq_of_length (by simp))).1]
    · exact (nx n (e.2 _ _ h.un_seq (root n j) ((List.suffix_cons _ _).trans s)).symm).elim
  · by_cases j : z ∈ Inputs r x
    · obtain ⟨d',-,rfl⟩ := List.mem_map.mp j
      rw [up] at s
      rcases List.suffix_cons_iff.mp s with s | s
      · exact (nx m (e.2 _ _ h.un_seq (root m i) (s ▸ List.suffix_cons _ _)).symm).elim
      · exact (nx m (e.2 _ _ (root m i) h.un_seq s)).elim
    · exact e.2 _ _ (root m i) (root n j) s

lemma Sep.and (h : MGood (.and x p q)) (e : Sep σ (.and x p q)) : Sep σ p ∧ Sep σ q := by
  have up (d) := e.1 x (.inl rfl) d
  have side {u : MPT} {i : ℕ} (dr : ∀ y, u.concl y ≠ none → y = i::x ∨
      (y ≠ x ∧ (MPT.and x p q).concl y ≠ none)) (y z) (m : u.concl y ≠ none)
      (n : u.concl z ≠ none) (s : σ y <:+ σ z) : y = z := by
    rcases dr y m with rfl | ⟨a,a'⟩ <;> rcases dr z n with rfl | ⟨c,c'⟩
    · rfl
    · rw [up] at s
      exact (c (e.2 _ _ h.and_self c' ((List.suffix_cons _ _).trans s)).symm).elim
    · rw [up] at s
      rcases List.suffix_cons_iff.mp s with s | s
      · exact (a (e.2 _ _ h.and_self a' (s ▸ List.suffix_cons _ _)).symm).elim
      · exact (a (e.2 _ _ a' h.and_self s)).elim
    · exact e.2 _ _ a' c' s
  exact ⟨⟨fun y m => e.1 y (.inr (.inl m)),side (i := 0) fun y m => (Small.rootsL h m).imp_right
      fun k => ⟨by rintro rfl; exact m h.1.2.2.2.2.1,k.2⟩⟩,
    ⟨fun y m => e.1 y (.inr (.inr m)),side (i := 1) fun y m => (Small.rootsR h m).imp_right
      fun k => ⟨by rintro rfl; exact m h.1.2.2.2.2.2.1,k.2⟩⟩⟩

lemma kill_readdress : kill f (p.readdress σ) = (kill (f ∘ σ) p).readdress σ := by
  induction p with
  | ax a c n =>
    simp only [MPT.readdress,kill,Function.comp]
    split_ifs <;> rfl
  | star | mark => rfl
  | wk _ _ _ i | un _ _ _ i => simp only [MPT.readdress,kill,i]
  | and _ _ _ i j | mix _ _ i j => simp only [MPT.readdress,kill,i,j]

lemma occurs_hat (o : (hat p).Occurs z) : p.Occurs z := by
  induction p with
  | ax | star => exact o
  | wk _ _ _ i | un _ _ _ i => exact o.imp_right i
  | mark _ _ i => exact i (occurs_kill.mp o)
  | and _ _ _ i j => exact o.imp_right (Or.imp i j)
  | mix _ _ i j => exact o.imp i j

theorem hat_readdress (h : MGood p) (k : Plain p) (e : Sep σ p) :
    hat (p.readdress σ) = (hat p).readdress σ := by
  induction p with
  | ax | star => rfl
  | wk _ _ _ i => simp only [MPT.readdress,hat]; rw [i h.wk k (e.wk h)]
  | un _ _ _ i => simp only [MPT.readdress,hat]; rw [i h.un k (e.un h)]
  | mark y p i =>
    simp only [MPT.readdress,hat]
    rw [i h.mark k e,kill_readdress]
    congr 1
    exact kill_congr fun z o => sep_iff h.mark e h.1.2 (occurs_hat o)
  | and _ _ _ i j =>
    obtain ⟨a,c⟩ := Nat.add_eq_zero_iff.mp k.2
    simp only [MPT.readdress,hat]
    rw [i h.and.1 ⟨k.1.1,a⟩ (e.and h).1,j h.and.2 ⟨k.1.2,c⟩ (e.and h).2]
  | mix => exact absurd k.2 (by simp [mMixes])

/-! ## Sets of cones -/

/-- `f` is constant above each root. -/
def Cone (f : Addr → Prop) (p : MPT) : Prop :=
  ∀ y, p.concl y ≠ none → ∀ z, y <:+ z → (f z ↔ f y)

lemma Cone.un (h : MGood (.un r x p)) (e : Cone f (.un r x p)) : Cone f p := by
  intro y m z s
  by_cases i : y ∈ Inputs r x
  · obtain ⟨d,-,rfl⟩ := List.mem_map.mp i
    have a := List.suffix_cons d x
    exact (e x h.un_seq z (a.trans s)).trans (e x h.un_seq _ a).symm
  · have k : y ≠ x := by rintro rfl; exact m h.1.2.2
    exact e y (by simpa only [MPT.concl,unOp_of_ne _ _ k i] using m) z s

lemma Cone.wk (h : MGood (.wk x A p)) (e : Cone f (.wk x A p)) : Cone f p :=
  fun y m => e y (by rwa [concl_wk_ne (by rintro rfl; exact m h.1.2)])

lemma Cone.and (h : MGood (.and x p q)) (e : Cone f (.and x p q)) : Cone f p ∧ Cone f q := by
  have up {z} (d : ℕ) (s : d::x <:+ z) : f z ↔ f (d::x) := by
    have a := List.suffix_cons d x
    exact (e x h.and_self z (a.trans s)).trans (e x h.and_self _ a).symm
  constructor
  · intro y m z s
    rcases Small.rootsL h m with rfl | ⟨-,k⟩
    · exact up 0 s
    · exact e y k z s
  · intro y m z s
    rcases Small.rootsR h m with rfl | ⟨-,k⟩
    · exact up 1 s
    · exact e y k z s

lemma Cone.mark (h : MGood (.mark w p)) (e : Cone f (.mark w p)) :
    Cone (fun z => f z ∨ w <:+ z) p := by
  intro y m z s
  refine or_congr (e y m z s) ⟨fun a => ?_,fun a => a.trans s⟩
  rcases List.suffix_or_suffix_of_suffix a s with i | i
  · exact i
  · exact (h.2 _ _ m h.1.2 i) ▸ List.suffix_refl _

/-- Moving addresses inside the cone of a root does not change the marks. -/
lemma kill_move (h : MGood (.un r x p)) (e : Cone f (.un r x p)) (i : ∀ z, x <:+ z → x <:+ σ z)
    (j : ∀ z, ¬ x <:+ z → σ z = z) (a : hat (p.readdress σ) = (hat p).readdress σ) :
    kill f (hat (p.readdress σ)) = (kill f (hat p)).readdress σ := by
  rw [a,kill_readdress]
  congr 1
  refine kill_congr fun z _ => ?_
  by_cases s : x <:+ z
  · exact (e x h.un_seq _ (i z s)).trans (e x h.un_seq z s).symm
  · simp only [Function.comp,j z s]

end PWS.LKStar.Weak.Marked.Slim
