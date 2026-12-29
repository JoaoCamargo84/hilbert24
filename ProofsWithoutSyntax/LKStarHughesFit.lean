import ProofsWithoutSyntax.LKStarHughesOptions
import ProofsWithoutSyntax.LKStarHughesVerdict

/-!
# Proofs up to the names of the roots

Two Annals proofs with a chosen root are similar if a renaming of the roots takes one to the
other, up to isomorphism. The kernel decides this for the tables of two proofs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals strongProof)
open Perm (Addr ASeq PT)

/-- X and Y agree up to isomorphism and a renaming of the roots that sends i to j. -/
def Similar {Γ Δ : ASeq} (X : Annals Γ) (i : Addr) (Y : Annals Δ) (j : Addr) : Prop :=
  ∃ ρ : Equiv.Perm Addr, ρ i = j ∧ (∀ z, Δ (ρ z) = Γ z) ∧ (ofAnnals X).Renames ρ (ofAnnals Y)

namespace Eval

variable {Γ Δ : ASeq} {X : Linking Γ} {Y : Linking Δ} {G H : Ctx} {T U : Tab} {A : Formula}
  {c d : ℕ} {i j : Addr} {σ τ : Addr → Addr}

/-! ## Contexts without repeated codes -/

/-- The codes of the roots are different. -/
def single (G : Ctx) : Bool :=
  List.rec true (fun r G k => Option.rec k (fun _ => false) (find r.1 G)) G

lemma mem_ctx (g : Distinct G) : (c,A) ∈ G ↔ find c G = some A :=
  ⟨find_of_mem g,fun h => find_some h⟩

lemma find_none : find c G = none ↔ c ∉ G.map Prod.fst := by
  constructor
  · intro h m
    induction G with
    | nil => exact List.not_mem_nil m
    | cons s G ih =>
      rw [find_cons] at h
      split_ifs at h with e
      exact (List.mem_cons.mp m).elim (fun k => e k.symm) (ih h)
  · intro h
    by_contra k
    obtain ⟨r,m,rfl⟩ := find_mem k
    exact h (List.mem_map_of_mem m)

lemma single_iff : single G = true ↔ Distinct G := by
  induction G with
  | nil => exact iff_of_true rfl List.nodup_nil
  | cons r G ih =>
    refine Iff.trans ?_ List.nodup_cons.symm
    rw [← find_none]
    change Option.rec (single G) (fun _ => false) (find r.1 G) = true ↔ _
    cases find r.1 G with
    | none => exact ih.trans (by simp [Distinct])
    | some B => simp

lemma mem_drop {r : ℕ × Formula} : r ∈ drop c G ↔ r ∈ G ∧ r.1 ≠ c := by
  unfold drop
  rw [sift_eq,List.mem_filter]
  refine and_congr_right fun _ => ?_
  by_cases h : r.1 = c
  · rw [beq_iff.mpr h]; simp [h]
  · rw [beq_false.mpr h]; simp [h]

lemma Distinct.drop (g : Distinct G) (c : ℕ) : Distinct (drop c G) := by
  unfold Eval.drop
  rw [sift_eq]
  exact g.sublist (List.filter_sublist.map _)

/-! ## The new root of a matching -/

lemma send_of_mem {q : List (ℕ × ℕ)} (n : (q.map Prod.fst).Nodup) {r : ℕ × ℕ} (m : r ∈ q) :
    send q r.1 = r.2 := by
  induction q with
  | nil => exact (List.not_mem_nil m).elim
  | cons s q ih =>
    obtain ⟨a,n⟩ := List.nodup_cons.mp n
    change cond (Nat.beq s.1 r.1) s.2 (send q r.1) = r.2
    rcases List.mem_cons.mp m with rfl|m
    · rw [beq_iff.mpr rfl]; rfl
    · rw [beq_false.mpr fun e : s.1 = r.1 => a (by rw [e]; exact List.mem_map_of_mem m)]
      exact ih n m

/-- T over G and U over H are the same after a renaming of the roots that fixes c. -/
def fits (c : ℕ) (G : Ctx) (T : Tab) (H : Ctx) (U : Tab) : Bool :=
  someOf (fun q => twin (move ((c,c) :: q) T) U) (assign (drop c G) (drop c H))

/-- The renamed table. -/
def Moves (c : ℕ) (G : Ctx) (T : Tab) (H : Ctx) (U : Tab) : Prop :=
  ∃ τ : Equiv.Perm Addr, τ (dec c) = dec c ∧ (∀ z, seqOf H (τ z) = seqOf G z) ∧
    Same ⟨fun u => ren τ (T.table.loc u),T.table.adj⟩ U.table

/-- The test is exact. -/
theorem fits_iff (g : Distinct G) (h : Distinct H) (a : find c G = some A)
    (b : find c H = some A) (live : ∀ u, seqOf G (T.table.loc u).1 ≠ none) :
    fits c G T H U = true ↔ Moves c G T H U := by
  unfold fits
  rw [someOf_eq]
  constructor
  · rintro ⟨q,m,k⟩
    obtain ⟨f,s,p⟩ := assign_sound m
    have nf : (((c,c) :: q).map Prod.fst).Nodup := by
      rw [List.map_cons,f]
      exact List.nodup_cons.mpr ⟨fun k => by
        obtain ⟨r,k,e⟩ := List.mem_map.mp k
        exact (mem_drop.mp k).2 e,g.drop c⟩
    have ns : (((c,c) :: q).map Prod.snd).Nodup := by
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨fun k => ?_,s.nodup_iff.mpr (h.drop c)⟩
      obtain ⟨r,k,e⟩ := List.mem_map.mp (s.subset k)
      exact (mem_drop.mp k).2 e
    obtain ⟨τ,t⟩ := exists_perm (l:=(((c,c) :: q).map Prod.fst).map dec)
      (l':=(((c,c) :: q).map Prod.snd).map dec) (nf.map fun _ _ e => dec_inj.mp e)
      (ns.map fun _ _ e => dec_inj.mp e) (by simp)
    simp only [List.map_map] at t
    have t (r) (m : r ∈ (c,c) :: q) : τ (dec r.1) = dec r.2 := List.map_inj_left.mp t r m
    have both (r) (m : r ∈ (c,c) :: q) : ∃ B, find r.1 G = some B ∧ find r.2 H = some B := by
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨A,a,b⟩
      · obtain ⟨B,u,v⟩ := p r m
        exact ⟨B,find_of_mem g (mem_drop.mp u).1,find_of_mem h (mem_drop.mp v).1⟩
    have from_ {z} (n : seqOf G z ≠ none) : ∃ r ∈ (c,c) :: q, r.1 = code z := by
      obtain ⟨r,m,e⟩ := find_mem n
      by_cases k : r.1 = c
      · exact ⟨_,List.mem_cons_self ..,k.symm.trans e⟩
      · have := List.mem_map_of_mem (f:=Prod.fst) (mem_drop.mpr ⟨m,k⟩)
        rw [← f] at this
        obtain ⟨s,m,l⟩ := List.mem_map.mp this
        exact ⟨s,List.mem_cons_of_mem _ m,l.trans e⟩
    have onto {z} (n : seqOf H z ≠ none) : ∃ r ∈ (c,c) :: q, r.2 = code z := by
      obtain ⟨r,m,e⟩ := find_mem n
      by_cases k : r.1 = c
      · exact ⟨_,List.mem_cons_self ..,k.symm.trans e⟩
      · have := s.symm.subset (List.mem_map_of_mem (f:=Prod.fst) (mem_drop.mpr ⟨m,k⟩))
        obtain ⟨s,m,l⟩ := List.mem_map.mp this
        exact ⟨s,List.mem_cons_of_mem _ m,l.trans e⟩
    refine ⟨τ,t _ (List.mem_cons_self ..),fun z => ?_,(move_same fun u => ?_).trans
      (twin_iff.mp k)⟩
    · by_cases n : seqOf G z = none
      · rw [n]
        by_contra n'
        obtain ⟨r,m,e⟩ := onto n'
        have : τ (dec r.1) = τ z := (t r m).trans (by rw [e,dec_code])
        obtain ⟨B,u,_⟩ := both r m
        rw [← τ.injective this,seqOf_dec,u] at n
        cases n
      · obtain ⟨r,m,e⟩ := from_ n
        obtain ⟨B,u,v⟩ := both r m
        have ez : z = dec r.1 := by rw [e,dec_code]
        rw [ez,t r m,seqOf_dec,seqOf_dec,u,v]
    · obtain ⟨r,m,e⟩ := from_ (live u)
      rw [← e,send_of_mem nf m,← t r m,e,dec_code]
  · rintro ⟨τ,fix,e,k⟩
    let t (n : ℕ) : ℕ := code (τ (dec n))
    have ti : Function.Injective t := fun x y h => dec_inj.mp (τ.injective (code_iff.mp h))
    have tc : t c = c := by
      change code (τ (dec c)) = c
      rw [fix,code_dec]
    have get (n : ℕ) : find (t n) H = find n G := by
      rw [← seqOf_dec,← seqOf_dec]
      change seqOf H (dec (code _)) = _
      rw [dec_code,e]
    have perm : ((drop c G).map fun r => (t r.1,r.2)).Perm (drop c H) := by
      refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun ⟨x,B⟩ => ?_
      · refine (List.Nodup.of_map _ (g.drop c)).map fun r s h => ?_
        obtain ⟨u,v⟩ := Prod.mk.inj h
        exact Prod.ext (ti u) v
      · exact List.Nodup.of_map _ (h.drop c)
      · rw [List.mem_map,mem_drop,mem_ctx h]
        constructor
        · rintro ⟨⟨y,B'⟩,m,k⟩
          cases k
          obtain ⟨m,n⟩ := mem_drop.mp m
          exact ⟨(get y).trans ((mem_ctx g).mp m),fun k => n (ti (k.trans tc.symm))⟩
        · rintro ⟨m,n⟩
          have back : t (code (τ.symm (dec x))) = x := by
            change code (τ (dec (code _))) = x
            rw [dec_code,τ.apply_symm_apply,code_dec]
          refine ⟨(code (τ.symm (dec x)),B),mem_drop.mpr ⟨(mem_ctx g).mpr ?_,fun k => n ?_⟩,
            Prod.ext back rfl⟩
          · rw [← get,back]; exact m
          · rw [← back]
            change t (code (τ.symm (dec x))) = c
            rw [show code (τ.symm (dec x)) = c from k,tc]
    refine ⟨_,assign_complete perm,twin_iff.mpr (Same.trans (Same.symm (move_same (τ:=τ)
      fun u => ?_)) k)⟩
    have nf : (((c,c) :: (drop c G).map fun r => (r.1,t r.1)).map Prod.fst).Nodup := by
      rw [List.map_cons,List.map_map]
      exact List.nodup_cons.mpr ⟨fun k => by
        obtain ⟨r,k,e⟩ := List.mem_map.mp k
        exact (mem_drop.mp k).2 e,g.drop c⟩
    have key : send ((c,c) :: (drop c G).map fun r => (r.1,t r.1)) (code (T.table.loc u).1) =
        t (code (T.table.loc u).1) := by
      obtain ⟨r,m,e⟩ := find_mem (live u)
      by_cases k : r.1 = c
      · rw [← e,k,tc]
        exact send_of_mem nf (List.mem_cons_self ..)
      · rw [← e]
        exact send_of_mem nf (List.mem_cons_of_mem _ (List.mem_map_of_mem
          (f:=fun r => (r.1,t r.1)) (mem_drop.mpr ⟨m,k⟩)))
    rw [key]
    change dec (code (τ (dec (code _)))) = _
    rw [dec_code,dec_code]

/-! ## Similar proofs -/

lemma ren_inj {σ : Equiv.Perm Addr} {l m : Loc} (h : ren σ l = ren σ m) : l = m := by
  obtain ⟨a,b⟩ := Prod.mk.inj h
  exact Prod.ext (σ.injective a) b

lemma Plotted.live (h : Plotted X i c (G,T)) (u : Token (Fin T.length)) :
    seqOf G (T.table.loc u).1 ≠ none := by
  obtain ⟨σ,_,e,f,_,b⟩ := h
  rw [← b u]
  change seqOf G (σ _) ≠ none
  rw [e]
  exact (X.leaf _).live

lemma Plotted.moves (h : Plotted X i c (G,T)) (m : Moves c G T H U) : Plotted X i c (H,U) := by
  obtain ⟨σ,a,e,f,p,q⟩ := h
  obtain ⟨τ,b,d,s⟩ := m
  refine ⟨σ.trans τ,(congrArg τ a).trans b,fun z => (d (σ z)).trans (e z),
    Fits.like (U:=⟨fun u => ren τ (T.table.loc u),T.table.adj⟩) ?_ s⟩
  exact ⟨f,p,fun u => congrArg (ren τ) (q u)⟩

end Eval

section Similar

open Eval

variable {Γ Δ : ASeq} {X : Annals Γ} {Y : Annals Δ} {G H : Ctx} {T U : Tab} {c : ℕ} {i j : Addr}

/-- Two proofs with the same drawing are similar. -/
lemma Eval.Plotted.similar (h : Plotted (ofAnnals X) i c (G,T)) (k : Plotted (ofAnnals Y) j c (G,T)) :
    Similar X i Y j := by
  obtain ⟨σ,a,e,f,p,q⟩ := h
  obtain ⟨τ,b,d,g,r,s⟩ := k
  refine ⟨σ.trans τ.symm,?_,fun z => ?_,⟨f.symm.trans g,fun u v => ?_⟩,fun u => ?_⟩
  · change τ.symm (σ i) = j
    rw [a,← b,τ.symm_apply_apply]
  · change Δ (τ.symm (σ z)) = Γ z
    rw [← d,τ.apply_symm_apply,e]
  · have := (p (f.symm u.1,u.2) (f.symm v.1,v.2)).trans (r _ _).symm
    simpa using this
  · have := (s (f.symm u.1,u.2)).trans (q _).symm
    rw [show ((f (f.symm u.1),u.2) : Token _) = u from Prod.ext (f.apply_symm_apply _) rfl] at this
    refine ren_inj (σ:=τ) (this.trans (Prod.ext ?_ rfl))
    exact (τ.apply_symm_apply _).symm

/-- The drawings of similar proofs agree. -/
lemma Similar.moves (s : Similar X i Y j) (h : Plotted (ofAnnals X) i c (G,T))
    (k : Plotted (ofAnnals Y) j c (H,U)) : Moves c G T H U := by
  obtain ⟨ρ,a,e,m,b⟩ := s
  obtain ⟨σ,a',e',f,p,q⟩ := h
  obtain ⟨τ,a'',e'',t⟩ := k
  let π : Equiv.Perm Addr := (σ.symm.trans ρ).trans τ
  have πσ (z) : π (σ z) = τ (ρ z) := by
    change τ (ρ (σ.symm (σ z))) = _
    rw [σ.symm_apply_apply]
  refine ⟨π,?_,fun z => ?_,?_⟩
  · rw [← a',πσ,a,a'',a']
  · change seqOf H (τ (ρ (σ.symm z))) = _
    rw [e'',e,← e',σ.apply_symm_apply]
  · refine Fits.same (X:=ofAnnals Y) (σ:=τ) ?_ t
    refine ⟨f.trans m.e,fun u v => ?_,fun u => ?_⟩
    · exact (m.adj _ _).symm.trans (p u v)
    · refine (congrArg (ren τ) (b (f u.1,u.2))).trans ?_
      change ren τ (ren ρ _) = ren π (T.table.loc u)
      rw [← q u]
      exact Prod.ext (πσ _).symm rfl

end Similar

namespace Eval

/-! ## Derivations -/

section Derivations

variable {Γ Δ : ASeq} {G H : Ctx} {A : Formula} {x y : PT} {xs : List PT} {c d n : ℕ} {i : Addr}

/-- The proof given by a derivation has the computed context and the computed table. -/
lemma sheet_drawn (p : Perm.Proves x Δ) (h : check x = some G) :
    Plotted (ofAnnals (strongProof p)) (dec c) c (G,table x) := by
  obtain ⟨_,b,e⟩ := check_spec h
  obtain ⟨f,u,v⟩ := strong_shows p b
  exact ⟨.refl _,rfl,fun z => congrFun (e.symm.trans p.2.1) z,f,u,v⟩

/-- At most n nested connectives over the atom 0. -/
def lowly (n : ℕ) (A : Formula) : Bool :=
  someOf (eqv A) (shallow n)

lemma lowly_iff : lowly n A = true ↔ Low n A := by
  unfold lowly
  rw [someOf_eq,← mem_shallow]
  exact ⟨fun ⟨B,m,e⟩ => eqv_iff.mp e ▸ m,fun m => ⟨A,m,eqv_iff.mpr rfl⟩⟩

/-- A correct derivation of a small context with A at the root c, in which every leaf is used. -/
def good (c : ℕ) (A : Formula) (x : PT) : Bool :=
  Option.rec false (fun G => cond (cond (isAt c G A) (single G) false)
    (cond (flat G) (cond (used G (table x)) (every (fun r => lowly 2 r.2) G) false) false) false)
      (check x)

lemma good_spec (h : good c A x = true) : ∃ G, check x = some G ∧ Distinct G ∧
    find c G = some A ∧ Perm.Proves x x.concl ∧
      ∀ p : Perm.Proves x x.concl, Tiny (strongProof p) (dec c) A := by
  unfold good at h
  cases k : check x with
  | none => rw [k] at h; cases h
  | some G =>
    rw [k] at h
    obtain ⟨a,b⟩ := cond_true_iff.mp h
    obtain ⟨a,g⟩ := cond_true_iff.mp a
    obtain ⟨f,b⟩ := cond_true_iff.mp b
    obtain ⟨u,l⟩ := cond_true_iff.mp b
    have g := single_iff.mp g
    obtain ⟨w,b,e⟩ := check_spec k
    have a := isAt_spec a
    refine ⟨G,rfl,g,seqOf_dec.symm.trans a,⟨w,rfl,by rw [e]; exact flat_incomp f⟩,fun p => ?_⟩
    have shows_ := strong_shows p b
    have free := strong_free p b
    generalize strongProof p = X at shows_ free
    clear p
    revert X
    rw [e]
    intro X shows_ free
    refine ⟨⟨flat_incomp f,seqOf_finite G⟩,a,free,used_spec (distinct_proper g) u shows_,
      fun z B k => lowly_iff.mp ((every_eq _ _).mp l (code z,B) (find_some k))⟩

/-- Every option is the table of one of the derivations. -/
def covered (c : ℕ) (A : Formula) (d n : ℕ) (xs : List PT) : Bool :=
  every (fun s => someOf (fun x => Option.rec false (fun H => fits c s.1 s.2 H (table x))
    (check x)) xs) (options c A d n)

lemma options_distinct {s : Ctx × Tab} (l : c < d) (h : s ∈ options (2 ^ c) A d n) :
    Distinct s.1 := by
  have inside {G : Ctx} {K : Bool} (h : s ∈ tabs G (2 ^ c) n K) : s.1 = G := by
    unfold tabs at h
    rw [each_eq] at h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
  unfold options optionsOf at h
  rw [spread_eq] at h
  obtain ⟨F,_,h⟩ := List.mem_flatMap.mp h
  suffices s.1 = (2 ^ c,A) :: number F d by rw [this]; exact port_distinct l
  unfold fillings at h
  revert h
  cases Nat.beq (Nat.succ (knots ((2 ^ c,A) :: number F d))) n with
  | true => exact inside
  | false =>
    cases cond (pair A) (Nat.beq (Nat.succ (Nat.succ (knots ((2 ^ c,A) :: number F d)))) n) false with
    | true => exact inside
    | false => exact fun h => (List.not_mem_nil h).elim

/-- If the test succeeds then every small proof with n links is one of the derivations. -/
theorem covered_spec {X : Annals Γ} (h : covered (2 ^ c) A d n xs = true)
    (g : ∀ x ∈ xs, good (2 ^ c) A x = true) (l : c < d) (t : Tiny X i A)
    (hn : Fintype.card (ofAnnals X).ι = n) (small : n ≤ 2 ∨ n = 3 ∧ pair A = true) :
    ∃ x ∈ xs, ∀ p : Perm.Proves x x.concl, Similar X i (strongProof p) (dec (2 ^ c)) := by
  subst hn
  obtain ⟨⟨G,T⟩,m,d'⟩ := options_spec t l small
  obtain ⟨x,mx,k⟩ := (someOf_eq _ _).mp ((every_eq _ _).mp h _ m)
  obtain ⟨H,e,gh,fh,_⟩ := good_spec (g x mx)
  rw [e] at k
  have fg : find (2 ^ c) G = some A := by
    obtain ⟨σ,a,b,_⟩ := id d'
    rw [← seqOf_dec,← a]
    exact (b i).trans t.port
  have k := (fits_iff (options_distinct l m) gh fg fh d'.live).mp k
  exact ⟨x,mx,fun p => (d'.moves k).similar (sheet_drawn p e)⟩

/-- Two derivations have the same table up to the names of the roots. -/
def alikeAt (c : ℕ) (x y : PT) : Bool :=
  Option.rec true (fun G => Option.rec true (fun H => fits c G (table x) H (table y)) (check y))
    (check x)

/-- No two of the derivations are similar. -/
def differ (c : ℕ) (xs : List PT) : Bool :=
  List.rec true (fun x l r => cond (someOf (alikeAt c x) l) false r) xs

theorem differ_spec (h : differ c xs = true) (g : ∀ x ∈ xs, good c A x = true) :
    xs.Pairwise fun x y => ∀ (p : Perm.Proves x x.concl) (q : Perm.Proves y y.concl),
      ¬ Similar (strongProof p) (dec c) (strongProof q) (dec c) := by
  induction xs with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨a,b⟩ := cond_false_iff.mp h
    refine .cons (fun y m p q s => ?_) (ih b fun y m => g y (List.mem_cons_of_mem _ m))
    refine Bool.false_ne_true (a.symm.trans ((someOf_eq _ _).mpr ⟨y,m,?_⟩))
    obtain ⟨G,e,dg,fg,_⟩ := good_spec (g x (List.mem_cons_self ..))
    obtain ⟨H,e',dh,fh,_⟩ := good_spec (g y (List.mem_cons_of_mem _ m))
    have dx := sheet_drawn (c:=c) p e
    unfold alikeAt
    rw [e,e']
    exact (fits_iff dg dh fg fh dx.live).mpr (s.moves dx (sheet_drawn q e'))

end Derivations

end Eval

end PWS.LKStar.Hughes
