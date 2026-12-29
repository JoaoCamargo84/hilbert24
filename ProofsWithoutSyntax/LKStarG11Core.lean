import ProofsWithoutSyntax.LKStarG11NoM6

/-! # G11-b: M3, M6R and M6L are redundant in the family of 43 schemes

`fam true` has M6 and not M3, and `fam false` has M3 and neither rule M6. Both present equality of
Mix-free proofs by Mix-free paths. So each of the three schemes can be left out of `mixless`.
With M6 the family `small` needs all three: there M1 is missing. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Syn

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm
open PWS.LKStar.Weak.Marked (MPT MGood MProves mMixes)
open PWS.LKStar.Weak.Marked.Slim (LRule LStep)

/-- The schemes used for both families. -/
def core : List Schema :=
  [s_exchange, s_swap, s_drop, s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr,
    s_wandL, s_wandR, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr,
    s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2andL, s_m2andR,
    s_m2comm, s_m2idem, s_m1R, s_m1L, s_flip, s_exch]

theorem core_length : core.length = 34 := rfl

def fam (b : Bool) : List Schema := (if b then [s_m6R,s_m6L] else [s_m3]) ++ core

lemma core_subset : core ⊆ mixless := by
  simp only [core,mixless,linear,List.cons_subset,List.mem_cons,true_or,or_true,true_and]
  simp

theorem fam_subset (b : Bool) : fam b ⊆ mixless := by
  refine List.append_subset.mpr ⟨?_,core_subset⟩
  cases b <;> simp [mixless,linear]

variable {b : Bool} {p q : MPT}

lemma root_slim {S : Schema} (V : Val) (θ : ℕ → MPT) (m : S ∈ fam b) (k : S.Legal V θ)
    (g : MGood (S.lhs.fill V θ)) : Edge (fam b) (S.lhs.fill V θ) (S.rhs.fill V θ) := by
  have l := (mixless_step S (fam_subset b m) V θ k g).law g
  exact .scheme m ⟨.hole,_,_,⟨V,θ,k,rfl,rfl,g,⟨l.1,by rw [l.2.1]; exact g.2⟩,l.2.1.symm⟩,rfl,rfl⟩

theorem lrule_edge (m : LRule b p q) (h : MGood p) : Edge (fam b) p q := by
  cases m with
  | @o2 x A p d e o =>
    rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact root_slim (b := b) (S := s_o2a) (mk [x] [A] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
    · exact root_slim (b := b) (S := s_o2b) (mk [x] [A] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @ww x y A B p => exact root_slim (b := b) (S := s_ww) (mk [x, y] [A, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @wun x y A r p o =>
    cases r with
    | or₀ B => exact root_slim (b := b) (S := s_wun_or0) (mk [x, y] [A, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact fun e => o (List.mem_singleton.mpr e), fun _ _ => fits_free⟩ h
    | or₁ B => exact root_slim (b := b) (S := s_wun_or1) (mk [x, y] [A, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact fun e => o (List.mem_singleton.mpr e), fun _ _ => fits_free⟩ h
    | or₂ => exact root_slim (b := b) (S := s_wun_or2) (mk [x, y] [A] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by
        rcases List.mem_cons.mp k with rfl | k
        · exact fun e => o (List.mem_cons.mpr (.inl e))
        · obtain rfl := List.mem_singleton.mp k
          exact fun e => o (List.mem_cons_of_mem _ (List.mem_singleton.mpr e)), fun _ _ => fits_free⟩ h
    | ctr => exact root_slim (b := b) (S := s_wun_ctr) (mk [x, y] [A] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by
        rcases List.mem_cons.mp k with rfl | k
        · exact fun e => o (List.mem_cons.mpr (.inl e))
        · obtain rfl := List.mem_singleton.mp k
          exact fun e => o (List.mem_cons_of_mem _ (List.mem_singleton.mpr e)), fun _ _ => fits_free⟩ h
  | @wandL x y A p q o => exact root_slim (b := b) (S := s_wandL) (mk [x, y] [A] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact o, fun _ _ => fits_free⟩ h
  | @wandR x y A p q o => exact root_slim (b := b) (S := s_wandR) (mk [x, y] [A] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact o, fun _ _ => fits_free⟩ h
  | @o3a x A p => exact root_slim (b := b) (S := s_o3a) (mk [x] [A] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @o3b x A p => exact root_slim (b := b) (S := s_o3b) (mk [x] [A] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @o3c x A B p => exact root_slim (b := b) (S := s_o3c) (mk [x] [A, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @o3d x A B p => exact root_slim (b := b) (S := s_o3d) (mk [x] [A, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m2un x r p =>
    cases r with
    | or₀ B => exact root_slim (b := b) (S := s_m2un_or0) (mk [x] [B, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
    | or₁ B => exact root_slim (b := b) (S := s_m2un_or1) (mk [x] [B, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
    | or₂ => exact root_slim (b := b) (S := s_m2un_or2) (mk [x] [] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
    | ctr => exact root_slim (b := b) (S := s_m2un_ctr) (mk [x] [] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m2side x y r p n =>
    cases r with
    | or₀ B => exact root_slim (b := b) (S := s_m2side_or0) (mk [x, y] [B, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
    | or₁ B => exact root_slim (b := b) (S := s_m2side_or1) (mk [x, y] [B, B] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
    | or₂ => exact root_slim (b := b) (S := s_m2side_or2) (mk [x, y] [] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
    | ctr => exact root_slim (b := b) (S := s_m2side_ctr) (mk [x, y] [] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
  | @m2wk x y A p n => exact root_slim (b := b) (S := s_m2wk) (mk [x, y] [A] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun _ _ => fits_free⟩ h
  | @m2and x p q => exact root_slim (b := b) (S := s_m2and) (mk [x] [] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m2andL x y p q a n =>
    obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_slim (b := b) (S := s_m2andL) (mk [x, y] [F, F, F] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m2andR x y p q a n =>
    obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.mp a
    exact root_slim (b := b) (S := s_m2andR) (mk [x, y] [F, F, F] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => by obtain rfl := List.mem_singleton.mp k; exact n, fun i _ => fits_occ fun e => by subst e; exact hF⟩ h
  | @m2comm x y p => exact root_slim (b := b) (S := s_m2comm) (mk [x, y] [] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m2idem x p => exact root_slim (b := b) (S := s_m2idem) (mk [x] [] []) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m3 x A p e => subst e; exact root_slim (b := false) (S := s_m3) (mk [x] [A] []) (fil [p]) (by simp [fam]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m1R x A p q => exact root_slim (b := b) (S := s_m1R) (mk [x] [A] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m1L x B p q => exact root_slim (b := b) (S := s_m1L) (mk [x] [B] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @flip x y n => exact root_slim (b := b) (S := s_flip) (mk [x, y] [] [n]) (fil []) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @exch a c x y m n => exact root_slim (b := b) (S := s_exch) (mk [a, c, x, y] [] [m, n]) (fil []) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m6R x p q e => subst e; exact root_slim (b := true) (S := s_m6R) (mk [x] [] []) (fil [p, q]) (by simp [fam]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @m6L x p q e => subst e; exact root_slim (b := true) (S := s_m6L) (mk [x] [] []) (fil [p, q]) (by simp [fam]) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @exchange x y A B D E p q => exact root_slim (b := b) (S := s_exchange) (mk [x, y] [A, B, D, E] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @swap x A B p q => exact root_slim (b := b) (S := s_swap) (mk [x] [A, B] []) (fil [p, q]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h
  | @drop x a c A B n p => exact root_slim (b := b) (S := s_drop) (mk [x, a, c] [A, B] [n]) (fil [p]) (List.mem_append_right _ (by simp [core])) ⟨fun _ k => (nomatch k), fun _ _ => fits_free⟩ h

lemma lstep_edge (m : LStep b p q) : MGood p → Edge (fam b) p q := by
  induction m with
  | rule m h => exact fun _ => lrule_edge m h
  | perm m => exact fun _ => .perm .hole m
  | ctx C _ i => exact fun h => (i (Weak.Marked.Context.good h)).context C

/-- **Both families present equality of Mix-free proofs by Mix-free paths.** -/
theorem fam_free_presents (b : Bool) : FreePresents (fam b) := by
  intro Γ p q hp hq mp mq
  have a := Weak.Marked.embed_proves.mpr hp
  have c := Weak.Marked.embed_proves.mpr hq
  refine ⟨fun e => ?_,fun k => ?_⟩
  · have m := (Weak.Marked.mMixes_embed p).trans mp
    have m' := (Weak.Marked.mMixes_embed q).trans mq
    have i := ((Weak.Marked.theoremC hp hq).mp e).sound a.good
    have w : Weak.Marked.Slim.Walk b (Weak.Marked.embed p) (Weak.Marked.embed q) := by
      cases b
      · exact Weak.Marked.Slim.walk_of_iso a.good c.good (a.2.1.trans c.2.1.symm) i m m'
      · exact Weak.Marked.Slim.walk_of_iso' a.good c.good (a.2.1.trans c.2.1.symm) i m m'
    have inv {a b' : MPT} (s : LStep b a b') : MixlessVertex Γ a ↔ MixlessVertex Γ b' := by
      obtain ⟨w,c⟩ := s.old.structural
      simp only [MixlessVertex,Weak.Marked.Free.FreeVertex,MProves,w,c,s.mixes,s.old.starFree]
    have h : MixlessVertex Γ (Weak.Marked.embed p) := ⟨⟨a,Weak.Marked.embed_starFree _⟩,m⟩
    obtain ⟨ha,hb,k⟩ := MixFree.PathIn.of_eqvGen w (fun {_ _} s => inv s) h
    refine ⟨ha,hb,?_⟩
    generalize (⟨_,ha⟩ : Subtype (MixlessVertex Γ)) = a at k
    generalize (⟨_,hb⟩ : Subtype (MixlessVertex Γ)) = b' at k
    induction k with
    | rel a _ m => exact .rel _ _ (lstep_edge m a.2.1.1.good)
    | refl => exact .refl _
    | symm _ _ _ i => exact .symm _ _ i
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  · exact (path_sound (fun _ h => h.1.1.good)
      (k.map _root_.id (fun _ h => h) fun m => m.mono (fam_subset b))).ordinary hp.good hq.good

lemma m3_absent : s_m3 ∉ fam true := by
  simp [fam,core,s_m3,s_m6R,s_m6L,s_exchange, s_swap, s_drop, s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr,
    s_wandL, s_wandR, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr,
    s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2andL, s_m2andR,
    s_m2comm, s_m2idem, s_m1R, s_m1L, s_flip, s_exch]

lemma m6R_absent : s_m6R ∉ fam false := by
  simp [fam,core,s_m3,s_m6R,s_exchange, s_swap, s_drop, s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr,
    s_wandL, s_wandR, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr,
    s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2andL, s_m2andR,
    s_m2comm, s_m2idem, s_m1R, s_m1L, s_flip, s_exch]

lemma m6L_absent : s_m6L ∉ fam false := by
  simp [fam,core,s_m3,s_m6L,s_exchange, s_swap, s_drop, s_o2a, s_o2b, s_ww, s_wun_or0, s_wun_or1, s_wun_or2, s_wun_ctr,
    s_wandL, s_wandR, s_o3a, s_o3b, s_o3c, s_o3d, s_m2un_or0, s_m2un_or1, s_m2un_or2, s_m2un_ctr,
    s_m2side_or0, s_m2side_or1, s_m2side_or2, s_m2side_ctr, s_m2wk, s_m2and, s_m2andL, s_m2andR,
    s_m2comm, s_m2idem, s_m1R, s_m1L, s_flip, s_exch]

/-- **M3 can be left out of the 43 schemes.** -/
theorem m3_redundant : Redundant FreePresents mixless s_m3 :=
  ⟨fam true,fam_subset _,m3_absent,fam_free_presents _⟩

/-- **M6R can be left out of the 43 schemes.** -/
theorem m6R_redundant : Redundant FreePresents mixless s_m6R :=
  ⟨fam false,fam_subset _,m6R_absent,fam_free_presents _⟩

/-- **M6L can be left out of the 43 schemes.** -/
theorem m6L_redundant : Redundant FreePresents mixless s_m6L :=
  ⟨fam false,fam_subset _,m6L_absent,fam_free_presents _⟩

end PWS.LKStar.Syn
