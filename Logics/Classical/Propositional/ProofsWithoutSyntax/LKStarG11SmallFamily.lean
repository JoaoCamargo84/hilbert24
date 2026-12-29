import ProofsWithoutSyntax.LKStarG11SmallCanon

/-! # G11-b: twenty-one of the 43 Mix-free schemes are redundant together

`small` keeps 22 schemes of `mixless`. `small_free_presents`: they present equality of
combinatorial proofs of Mix-free proofs of LK*W without units, by paths on which neither Mix nor
`∗` occurs. The fixed moves are the 24 rotations (`Edge.perm`). -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked (MPT MGood MProves mMixes)
open PWS.LKStar.Weak.Marked.Small (SRule SStep Two)

/-! ## Redundant schemes -/

/-- `S` can be left out: some part of the family without `S` has the property. For sound
families this is the same as deleting only `S`. -/
def Redundant {α : Type*} (P : List α → Prop) (𝓜 : List α) (S : α) : Prop :=
  ∃ 𝓝, 𝓝 ⊆ 𝓜 ∧ S ∉ 𝓝 ∧ P 𝓝

/-- No part of the family without `S` has the property. -/
def Needed {α : Type*} (P : List α → Prop) (𝓜 : List α) (S : α) : Prop :=
  ∀ 𝓝, 𝓝 ⊆ 𝓜 → S ∉ 𝓝 → ¬ P 𝓝

theorem not_redundant_iff {α : Type*} {P : List α → Prop} {𝓜 : List α} {S : α} :
    ¬ Redundant P 𝓜 S ↔ Needed P 𝓜 S := by
  simp [Redundant,Needed]

/-- Needed in a family implies needed in every part of it. -/
theorem Needed.mono {α : Type*} {P : List α → Prop} {𝓜 𝓝 : List α} {S : α}
    (h : Needed P 𝓜 S) (k : 𝓝 ⊆ 𝓜) : Needed P 𝓝 S := fun _ l n => h _ (fun _ m => k (l m)) n

/-! ## The family -/

def small : List Schema :=
  [s_drop, s_o2b, s_ww, s_wun_or2, s_wun_ctr, s_wandL, s_wandR, s_o3a, s_o3b, s_o3d,
    s_m2un_or2, s_m2un_ctr, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2andL, s_m2andR,
    s_m3, s_flip, s_m6R, s_m6L]

theorem small_length : small.length = 22 := rfl

theorem small_subset : small ⊆ mixless := by
  simp [small,mixless,linear]

variable {V : Val} {θ : ℕ → MPT} {p q : MPT}

lemma root_small {S : Schema} (V : Val) (θ : ℕ → MPT) (m : S ∈ small) (k : S.Legal V θ)
    (g : MGood (S.lhs.fill V θ)) : Edge small (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  have l := (mixless_step S (small_subset m) V θ k g).law g
  exact .scheme m ⟨.hole,_,_,⟨V,θ,k,rfl,rfl,g,⟨l.1,by rw [l.2.1]; exact g.2⟩,l.2.1.symm⟩,rfl,rfl⟩

theorem srule_edge (m : SRule p q) (h : MGood p) : Edge small p q := by
  have leg {S : Schema} {V : Val} {θ : ℕ → MPT} (a : S.conds = []) (b : S.holes = free) :
      S.Legal V θ := ⟨by simp [a],fun _ _ => by rw [b]; exact fits_free⟩
  have one {b d : Addr} {f : Prop} (e : f ∨ b ∈ [d]) : f ∨ b = d := by simpa using e
  cases m with
  | @o2 x A p =>
    exact root_small (S:=s_o2b) (mk [x] [A] []) (fil [p]) (by simp [small]) (leg rfl rfl) h
  | @ww x y A B p =>
    exact root_small (S:=s_ww) (mk [x,y] [A,B] []) (fil [p]) (by simp [small]) (leg rfl rfl) h
  | @wun x y A r p d b =>
    rcases d with rfl | rfl
    · exact root_small (S:=s_wun_or2) (mk [x,y] [A] []) (fil [p]) (by simp [small]) ⟨fun _ k => by
        rcases List.mem_cons.mp k with rfl | k
        · exact fun e => b (List.mem_cons.mpr (.inl e))
        · obtain rfl := List.mem_singleton.mp k
          exact fun e => b (List.mem_cons_of_mem _ (List.mem_singleton.mpr e)),
        fun _ _ => fits_free⟩ h
    · exact root_small (S:=s_wun_ctr) (mk [x,y] [A] []) (fil [p]) (by simp [small]) ⟨fun _ k => by
        rcases List.mem_cons.mp k with rfl | k
        · exact fun e => b (List.mem_cons.mpr (.inl e))
        · obtain rfl := List.mem_singleton.mp k
          exact fun e => b (List.mem_cons_of_mem _ (List.mem_singleton.mpr e)),
        fun _ _ => fits_free⟩ h
  | @wandL x y A p q b =>
    exact root_small (S:=s_wandL) (mk [x,y] [A] []) (fil [p,q]) (by simp [small])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact b,fun _ _ => fits_free⟩ h
  | @wandR x y A p q b =>
    exact root_small (S:=s_wandR) (mk [x,y] [A] []) (fil [p,q]) (by simp [small])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact b,fun _ _ => fits_free⟩ h
  | @o3a x A p =>
    exact root_small (S:=s_o3a) (mk [x] [A] []) (fil [p]) (by simp [small]) (leg rfl rfl) h
  | @o3b x A p =>
    exact root_small (S:=s_o3b) (mk [x] [A] []) (fil [p]) (by simp [small]) (leg rfl rfl) h
  | @o3d x A B p =>
    exact root_small (S:=s_o3d) (mk [x] [A,B] []) (fil [p]) (by simp [small]) (leg rfl rfl) h
  | @m2un x r p d =>
    rcases d with rfl | rfl
    · exact root_small (S:=s_m2un_or2) (mk [x] [] []) (fil [p]) (by simp [small]) (leg rfl rfl) h
    · exact root_small (S:=s_m2un_ctr) (mk [x] [] []) (fil [p]) (by simp [small]) (leg rfl rfl) h
  | @m2side x y r p d n =>
    rcases d with rfl | rfl
    · exact root_small (S:=s_m2side_or2) (mk [x,y] [] []) (fil [p]) (by simp [small])
        ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,fun _ _ => fits_free⟩ h
    · exact root_small (S:=s_m2side_ctr) (mk [x,y] [] []) (fil [p]) (by simp [small])
        ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,fun _ _ => fits_free⟩ h
  | @m2wk x y A p n =>
    exact root_small (S:=s_m2wk) (mk [x,y] [A] []) (fil [p]) (by simp [small])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,fun _ _ => fits_free⟩ h
  | @m2and x p q =>
    exact root_small (S:=s_m2and) (mk [x] [] []) (fil [p,q]) (by simp [small]) (leg rfl rfl) h
  | @m2andL x y p q a n =>
    obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_small (S:=s_m2andL) (mk [x,y] [F,F,F] []) (fil [p,q]) (by simp [small])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,
        fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m2andR x y p q a n =>
    obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_small (S:=s_m2andR) (mk [x,y] [F,F,F] []) (fil [p,q]) (by simp [small])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,
        fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m3 x A p =>
    exact root_small (S:=s_m3) (mk [x] [A] []) (fil [p]) (by simp [small]) (leg rfl rfl) h
  | @flip x y n =>
    exact root_small (S:=s_flip) (mk [x,y] [] [n]) (fil []) (by simp [small]) (leg rfl rfl) h
  | @m6R x p q =>
    exact root_small (S:=s_m6R) (mk [x] [] []) (fil [p,q]) (by simp [small]) (leg rfl rfl) h
  | @m6L x p q =>
    exact root_small (S:=s_m6L) (mk [x] [] []) (fil [p,q]) (by simp [small]) (leg rfl rfl) h
  | @drop x a b A B n p =>
    exact root_small (S:=s_drop) (mk [x,a,b] [A,B] [n]) (fil [p]) (by simp [small]) (leg rfl rfl) h

lemma sstep_edge (m : SStep p q) : MGood p → Edge small p q := by
  induction m with
  | rule m h => exact fun _ => srule_edge m h
  | perm m => exact fun _ => .perm .hole m
  | ctx C _ i => exact fun h => (i (Weak.Marked.Context.good h)).context C

/-- Every path without Mix and `∗` of a smaller sound family is a path of a larger one. -/
theorem FreePresents.mono {𝓜 𝓝 : List Schema} (h : FreePresents 𝓜) (k : 𝓜 ⊆ 𝓝)
    (l : 𝓝 ⊆ mixless) : FreePresents 𝓝 := by
  intro Γ p q hp hq mp mq
  refine ⟨fun e => ((h Γ p q hp hq mp mq).mp e).map _root_.id (fun _ h => h) fun m => m.mono k,
    fun e => ?_⟩
  exact (path_sound (fun _ h => h.1.1.good)
    (e.map _root_.id (fun _ h => h) fun m => m.mono l)).ordinary hp.good hq.good

/-- **Twenty-two schemes present equality of Mix-free proofs by Mix-free paths.** -/
theorem small_free_presents : FreePresents small := by
  intro Γ p q hp hq mp mq
  have a := Weak.Marked.embed_proves.mpr hp
  have b := Weak.Marked.embed_proves.mpr hq
  refine ⟨fun e => ?_,fun k => ?_⟩
  · have m := (Weak.Marked.mMixes_embed p).trans mp
    have i := ((Weak.Marked.theoremC hp hq).mp e).sound a.good
    have w := Weak.Marked.Small.walk_of_iso a.good b.good (a.2.1.trans b.2.1.symm) i m
      ((Weak.Marked.mMixes_embed q).trans mq)
    have inv {a b : MPT} (s : SStep a b) : MixlessVertex Γ a ↔ MixlessVertex Γ b := by
      obtain ⟨w,c⟩ := s.old.structural
      simp only [MixlessVertex,Weak.Marked.Free.FreeVertex,MProves,w,c,s.mixes,s.old.starFree]
    have h : MixlessVertex Γ (Weak.Marked.embed p) := ⟨⟨a,Weak.Marked.embed_starFree _⟩,m⟩
    obtain ⟨ha,hb,k⟩ := MixFree.PathIn.of_eqvGen w (fun {_ _} s => inv s) h
    refine ⟨ha,hb,?_⟩
    generalize (⟨_,ha⟩ : Subtype (MixlessVertex Γ)) = a at k
    generalize (⟨_,hb⟩ : Subtype (MixlessVertex Γ)) = b at k
    induction k with
    | rel a _ m => exact .rel _ _ (sstep_edge m a.2.1.1.good)
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  · exact (path_sound (fun _ h => h.1.1.good)
      (k.map _root_.id (fun _ h => h) fun m => m.mono small_subset)).ordinary hp.good hq.good

/-- The schemes of `mixless` outside `small`. -/
def spare : List Schema :=
  [s_exchange, s_swap, s_o2a, s_wun_or0, s_wun_or1, s_wmixL, s_wmixR, s_o4, s_o3c, s_m2un_or0,
    s_m2un_or1, s_m2side_or0, s_m2side_or1, s_m2mixL, s_m2mixR, s_m2comm, s_m2idem, s_m1R, s_m1L,
    s_exch, s_absorb]

theorem spare_length : spare.length = 21 := rfl

lemma spare_not_small : ∀ S ∈ spare, S ∉ small := by
  simp [spare,small,s_exchange,s_swap,s_drop,s_o2a,s_o2b,s_ww,s_wun_or0,s_wun_or1,s_wun_or2,
    s_wun_ctr,s_wmixL,s_wmixR,s_wandL,s_wandR,s_o4,s_o3a,s_o3b,s_o3c,s_o3d,s_m2un_or0,s_m2un_or1,
    s_m2un_or2,s_m2un_ctr,s_m2side_or0,s_m2side_or1,s_m2side_or2,s_m2side_ctr,s_m2wk,s_m2and,
    s_m2mixL,s_m2mixR,s_m2andL,s_m2andR,s_m2comm,s_m2idem,s_m3,s_m1R,s_m1L,s_flip,s_exch,
    s_absorb,s_m6R,s_m6L]

/-- **Each of the twenty-one schemes is redundant**, and they can be deleted together. -/
theorem spare_redundant : ∀ S ∈ spare, Redundant FreePresents mixless S :=
  fun S m => ⟨small,small_subset,spare_not_small S m,small_free_presents⟩

end PWS.LKStar.Syn
