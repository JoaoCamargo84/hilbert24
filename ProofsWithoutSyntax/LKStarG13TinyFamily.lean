import ProofsWithoutSyntax.LKStarG13TinyCanon
import ProofsWithoutSyntax.LKStarG13Least
import ProofsWithoutSyntax.LKStarG11LiveMark
import ProofsWithoutSyntax.LKStarG12Erase

/-! # G13 A1, setting L2: the least number of schemes is 21

`tiny` has 21 of the 43 schemes `mixless`. It presents equality of Mix-free proofs by Mix-free paths
(`tiny_free_presents`). Every presenting part of `mixless` contains 17 needed schemes and one of each
of the pairs `o2a`/`o2b`, `o3c`/`o3d`, `m1R`/`m6R` and `m1L`/`m6L`, so it has at least 21 members. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked (MPT MGood MProves mMixes)
open PWS.LKStar.Weak.Marked.Tiny (TRule TStep)

/-- The family without M3 and M6. -/
def tiny : List Schema :=
  [s_drop, s_o2b, s_ww, s_wun_or2, s_wun_ctr, s_wandL, s_wandR, s_o3a, s_o3b, s_o3d,
    s_m2un_or2, s_m2un_ctr, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2andL, s_m2andR,
    s_m1R, s_m1L, s_flip]

theorem tiny_length : tiny.length = 21 := rfl

theorem tiny_subset : tiny ⊆ mixless := by simp [tiny,mixless,linear]

variable {p q : MPT}

lemma root_tiny {S : Schema} (V : Val) (θ : ℕ → MPT) (m : S ∈ tiny) (k : S.Legal V θ)
    (g : MGood (S.lhs.fill V θ)) : Edge tiny (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  have l := (mixless_step S (tiny_subset m) V θ k g).law g
  exact .scheme m ⟨.hole,_,_,⟨V,θ,k,rfl,rfl,g,⟨l.1,by rw [l.2.1]; exact g.2⟩,l.2.1.symm⟩,rfl,rfl⟩

theorem trule_edge (m : TRule p q) (h : MGood p) : Edge tiny p q := by
  have leg {S : Schema} {V : Val} {θ : ℕ → MPT} (a : S.conds = []) (b : S.holes = free) :
      S.Legal V θ := ⟨by simp [a],fun _ _ => by rw [b]; exact fits_free⟩
  have two {b d e : Addr} {l : List Addr} (o : b ∉ l) (i : l = [d,e]) : ∀ c, c = d ∨ c = e → b ≠ c := by
    rintro c (rfl | rfl) rfl <;> exact o (by simp [i])
  cases m with
  | @o2 x A p =>
    exact root_tiny (S:=s_o2b) (mk [x] [A] []) (fil [p]) (by simp [tiny]) (leg rfl rfl) h
  | @ww x y A B p =>
    exact root_tiny (S:=s_ww) (mk [x,y] [A,B] []) (fil [p]) (by simp [tiny]) (leg rfl rfl) h
  | @wun x y A r p d b =>
    rcases d with rfl | rfl
    · exact root_tiny (S:=s_wun_or2) (mk [x,y] [A] []) (fil [p]) (by simp [tiny]) ⟨fun _ k => by
        rcases List.mem_cons.mp k with rfl | k
        · exact fun e => b (List.mem_cons.mpr (.inl e))
        · obtain rfl := List.mem_singleton.mp k
          exact fun e => b (List.mem_cons_of_mem _ (List.mem_singleton.mpr e)),
        fun _ _ => fits_free⟩ h
    · exact root_tiny (S:=s_wun_ctr) (mk [x,y] [A] []) (fil [p]) (by simp [tiny]) ⟨fun _ k => by
        rcases List.mem_cons.mp k with rfl | k
        · exact fun e => b (List.mem_cons.mpr (.inl e))
        · obtain rfl := List.mem_singleton.mp k
          exact fun e => b (List.mem_cons_of_mem _ (List.mem_singleton.mpr e)),
        fun _ _ => fits_free⟩ h
  | @wandL x y A p q b =>
    exact root_tiny (S:=s_wandL) (mk [x,y] [A] []) (fil [p,q]) (by simp [tiny])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact b,fun _ _ => fits_free⟩ h
  | @wandR x y A p q b =>
    exact root_tiny (S:=s_wandR) (mk [x,y] [A] []) (fil [p,q]) (by simp [tiny])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact b,fun _ _ => fits_free⟩ h
  | @o3a x A p =>
    exact root_tiny (S:=s_o3a) (mk [x] [A] []) (fil [p]) (by simp [tiny]) (leg rfl rfl) h
  | @o3b x A p =>
    exact root_tiny (S:=s_o3b) (mk [x] [A] []) (fil [p]) (by simp [tiny]) (leg rfl rfl) h
  | @o3d x A B p =>
    exact root_tiny (S:=s_o3d) (mk [x] [A,B] []) (fil [p]) (by simp [tiny]) (leg rfl rfl) h
  | @m2un x r p d =>
    rcases d with rfl | rfl
    · exact root_tiny (S:=s_m2un_or2) (mk [x] [] []) (fil [p]) (by simp [tiny]) (leg rfl rfl) h
    · exact root_tiny (S:=s_m2un_ctr) (mk [x] [] []) (fil [p]) (by simp [tiny]) (leg rfl rfl) h
  | @m2side x y r p d n =>
    rcases d with rfl | rfl
    · exact root_tiny (S:=s_m2side_or2) (mk [x,y] [] []) (fil [p]) (by simp [tiny])
        ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,fun _ _ => fits_free⟩ h
    · exact root_tiny (S:=s_m2side_ctr) (mk [x,y] [] []) (fil [p]) (by simp [tiny])
        ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,fun _ _ => fits_free⟩ h
  | @m2wk x y A p n =>
    exact root_tiny (S:=s_m2wk) (mk [x,y] [A] []) (fil [p]) (by simp [tiny])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,fun _ _ => fits_free⟩ h
  | @m2and x p q =>
    exact root_tiny (S:=s_m2and) (mk [x] [] []) (fil [p,q]) (by simp [tiny]) (leg rfl rfl) h
  | @m2andL x y p q a n =>
    obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_tiny (S:=s_m2andL) (mk [x,y] [F,F,F] []) (fil [p,q]) (by simp [tiny])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,
        fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m2andR x y p q a n =>
    obtain ⟨F,hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_tiny (S:=s_m2andR) (mk [x,y] [F,F,F] []) (fil [p,q]) (by simp [tiny])
      ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n,
        fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m1R x A p q =>
    exact root_tiny (S:=s_m1R) (mk [x] [A] []) (fil [p,q]) (by simp [tiny]) (leg rfl rfl) h
  | @m1L x B p q =>
    exact root_tiny (S:=s_m1L) (mk [x] [B] []) (fil [p,q]) (by simp [tiny]) (leg rfl rfl) h
  | @flip x y n =>
    exact root_tiny (S:=s_flip) (mk [x,y] [] [n]) (fil []) (by simp [tiny]) (leg rfl rfl) h
  | @drop x a b A B n p =>
    exact root_tiny (S:=s_drop) (mk [x,a,b] [A,B] [n]) (fil [p]) (by simp [tiny]) (leg rfl rfl) h

lemma tstep_edge (m : TStep p q) : MGood p → Edge tiny p q := by
  induction m with
  | rule m h => exact fun _ => trule_edge m h
  | perm m => exact fun _ => .perm .hole m
  | ctx C _ i => exact fun h => (i (Weak.Marked.Context.good h)).context C

/-- **Twenty-one schemes present equality of Mix-free proofs by Mix-free paths.** -/
theorem tiny_free_presents : FreePresents tiny := by
  intro Γ p q hp hq mp mq
  have a := Weak.Marked.embed_proves.mpr hp
  have b := Weak.Marked.embed_proves.mpr hq
  refine ⟨fun e => ?_,fun k => ?_⟩
  · have m := (Weak.Marked.mMixes_embed p).trans mp
    have i := ((Weak.Marked.theoremC hp hq).mp e).sound a.good
    have w := Weak.Marked.Tiny.walk_of_iso a.good b.good (a.2.1.trans b.2.1.symm) i m
      ((Weak.Marked.mMixes_embed q).trans mq)
    have inv {a b : MPT} (s : TStep a b) : MixlessVertex Γ a ↔ MixlessVertex Γ b := by
      obtain ⟨w,c⟩ := s.old.structural
      simp only [MixlessVertex,Weak.Marked.Free.FreeVertex,MProves,w,c,s.mixes,s.old.starFree]
    have h : MixlessVertex Γ (Weak.Marked.embed p) := ⟨⟨a,Weak.Marked.embed_starFree _⟩,m⟩
    obtain ⟨ha,hb,k⟩ := MixFree.PathIn.of_eqvGen w (fun {_ _} s => inv s) h
    refine ⟨ha,hb,?_⟩
    generalize (⟨_,ha⟩ : Subtype (MixlessVertex Γ)) = a at k
    generalize (⟨_,hb⟩ : Subtype (MixlessVertex Γ)) = b at k
    induction k with
    | rel a _ m => exact .rel _ _ (tstep_edge m a.2.1.1.good)
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  · exact (path_sound (fun _ h => h.1.1.good)
      (k.map _root_.id (fun _ h => h) fun m => m.mono tiny_subset)).ordinary hp.good hq.good

/-! ## The least number -/

open Need (Nm sch)

/-- The schemes that every presenting part contains. -/
def seventeen : List Nm :=
  [.drop,.ww,.wun_or2,.wun_ctr,.wandL,.wandR,.o3a,.o3b,.m2un_or2,.m2un_ctr,.m2side_or2,
    .m2side_ctr,.m2wk,.m2and,.m2andL,.m2andR,.flip]

lemma seventeen_needed : ∀ n ∈ seventeen, Needed FreePresents mixless (sch n) := by
  intro n m
  simp only [seventeen,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  exacts [Need.Direct.drop_needed,Need.Direct.ww_needed,Need.OrWeak.wun_or2_needed,Need.Barrier.wun_ctr_needed,Need.Direct.wandL_needed,
    Need.Direct.wandR_needed,Need.Act.o3a_needed,Need.Act.o3b_needed,Need.Act.m2un_or2_needed,Need.Act.m2un_ctr_needed,
    Need.SideMark.m2side_or2_needed,Need.SideMark.m2side_ctr_needed,Need.WeakMark.m2wk_needed,Need.Act.m2and_needed,
    Need.AndMark.m2andL_needed,Need.AndMark.m2andR_needed,Need.Act.flip_needed]

/-- A presenting part of `mixless` has at least 21 members. -/
theorem mixless_bound {𝓝 : List Schema} (sub : 𝓝 ⊆ mixless) (P : FreePresents 𝓝) :
    21 ≤ 𝓝.length := by
  have one {a b : Nm} (h : sch a ∉ 𝓝 → sch b ∉ 𝓝 → ¬ FreePresents 𝓝) :
      ∃ n, (n = a ∨ n = b) ∧ sch n ∈ 𝓝 := by
    by_contra k
    push Not at k
    exact h (k a (.inl rfl)) (k b (.inr rfl)) P
  obtain ⟨a,ha,ma⟩ := one (a := .o2a) (b := .o2b) (Need.Act.o2_needed 𝓝 sub)
  obtain ⟨b,hb,mb⟩ := one (a := .o3c) (b := .o3d) (Need.Act.o3cd_needed 𝓝 sub)
  obtain ⟨c,hc,mc⟩ := one (a := .m1R) (b := .m6R) (Need.Act.right_needed 𝓝 sub)
  obtain ⟨d,hd,md⟩ := one (a := .m1L) (b := .m6L) (Need.Act.left_needed 𝓝 sub)
  refine G13.length_le (f := sch) (l := a::b::c::d::seventeen) ?_
    (fun _ _ _ _ e => G12.Erase.sch_injective e) ?_
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hd with rfl | rfl <;> simp [seventeen]
  · intro n m
    simp only [List.mem_cons] at m
    rcases m with rfl | rfl | rfl | rfl | m
    · exact ma
    · exact mb
    · exact mc
    · exact md
    · by_contra k
      exact seventeen_needed n m 𝓝 sub k P

/-- **A1, setting L2**: the least number of the 43 schemes that present is 21. -/
theorem mixless_least : G13.Least FreePresents mixless 21 :=
  ⟨⟨tiny,tiny_subset,tiny_length,tiny_free_presents⟩,fun _ => mixless_bound⟩

end PWS.LKStar.Syn
