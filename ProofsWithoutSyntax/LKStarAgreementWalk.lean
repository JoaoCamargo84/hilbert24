import ProofsWithoutSyntax.LKStarAgreementDrafts
import ProofsWithoutSyntax.LKStarAgreementDerive

/-!
# A list of all small Mix-free proofs

A group consists of the roots F and of derivations of F. `walk` goes through all contexts and
compares the possible tables with the groups. If it succeeds then the derivations of the groups
are all modest proofs, up to isomorphism and the names of the roots, and none occurs twice.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals strongProof)
open Perm (Addr ASeq PT)

/-- X and Y agree up to isomorphism and a renaming of the roots. -/
def Renamed {Γ Δ : ASeq} (X : Annals Γ) (Y : Annals Δ) : Prop :=
  ∃ ρ : Equiv.Perm Addr, (∀ z, Δ (ρ z) = Γ z) ∧ (ofAnnals X).Renames ρ (ofAnnals Y)

namespace Eval

variable {Γ Δ : ASeq} {G H : Ctx} {T U : Tab} {F F' : List Formula} {x y : PT} {n : ℕ}

/-! ## Renaming the roots of a context -/

/-- A renaming that takes G to H permutes the formulas. -/
lemma turned_perm (g : Distinct G) (h : Distinct H) {τ : Equiv.Perm Addr}
    (e : ∀ z, seqOf H (τ z) = seqOf G z) :
    (G.map fun r => (code (τ (dec r.1)),r.2)).Perm H := by
  let t (n : ℕ) : ℕ := code (τ (dec n))
  have ti : Function.Injective t := fun x y h => dec_inj.mp (τ.injective (code_iff.mp h))
  have get (n : ℕ) : find (t n) H = find n G := by
    rw [← seqOf_dec,← seqOf_dec]
    change seqOf H (dec (code _)) = _
    rw [dec_code,e]
  refine (List.perm_ext_iff_of_nodup ?_ (List.Nodup.of_map _ h)).mpr fun ⟨x,B⟩ => ?_
  · refine (List.Nodup.of_map _ g).map fun r s h => ?_
    obtain ⟨u,v⟩ := Prod.mk.inj h
    exact Prod.ext (ti u) v
  · rw [List.mem_map,mem_ctx h]
    constructor
    · rintro ⟨⟨y,B'⟩,m,k⟩
      cases k
      exact (get y).trans ((mem_ctx g).mp m)
    · intro m
      have back : t (code (τ.symm (dec x))) = x := by
        change code (τ (dec (code _))) = x
        rw [dec_code,τ.apply_symm_apply,code_dec]
      refine ⟨(code (τ.symm (dec x)),B),(mem_ctx g).mpr ?_,Prod.ext back rfl⟩
      rw [← get,back]; exact m

/-- T and U are the same after a renaming of the roots F. -/
def refit (F : List Formula) (T U : Tab) : Bool :=
  (fun G => someOf (fun q => twin (move q T) U) (assign G G)) (number F 0)

def Shift (F : List Formula) (T U : Tab) : Prop :=
  ∃ τ : Equiv.Perm Addr, (∀ z, seqOf (number F 0) (τ z) = seqOf (number F 0) z) ∧
    Same ⟨fun u => ren τ (T.table.loc u),T.table.adj⟩ U.table

/-- The test is exact. -/
theorem refit_iff (live : ∀ u, seqOf (number F 0) (T.table.loc u).1 ≠ none) :
    refit F T U = true ↔ Shift F T U := by
  have g : Distinct (number F 0) := number_distinct
  unfold refit
  rw [someOf_eq]
  unfold Shift
  generalize number F 0 = G at g live
  constructor
  · rintro ⟨q,m,k⟩
    obtain ⟨f,s,p⟩ := assign_sound m
    have nf : (q.map Prod.fst).Nodup := by rw [f]; exact g
    have ns : (q.map Prod.snd).Nodup := s.nodup_iff.mpr g
    obtain ⟨τ,t⟩ := exists_perm (l:=(q.map Prod.fst).map dec) (l':=(q.map Prod.snd).map dec)
      (nf.map fun _ _ e => dec_inj.mp e) (ns.map fun _ _ e => dec_inj.mp e) (by simp)
    simp only [List.map_map] at t
    have t (r) (m : r ∈ q) : τ (dec r.1) = dec r.2 := List.map_inj_left.mp t r m
    have both (r) (m : r ∈ q) : ∃ B, find r.1 G = some B ∧ find r.2 G = some B := by
      obtain ⟨B,u,v⟩ := p r m
      exact ⟨B,find_of_mem g u,find_of_mem g v⟩
    have from_ {z} (n : seqOf G z ≠ none) : ∃ r ∈ q, r.1 = code z := by
      obtain ⟨r,m,e⟩ := find_mem n
      have := List.mem_map_of_mem (f:=Prod.fst) m
      rw [← f] at this
      obtain ⟨s,m,l⟩ := List.mem_map.mp this
      exact ⟨s,m,l.trans e⟩
    have onto {z} (n : seqOf G z ≠ none) : ∃ r ∈ q, r.2 = code z := by
      obtain ⟨r,m,e⟩ := find_mem n
      have := s.symm.subset (List.mem_map_of_mem (f:=Prod.fst) m)
      obtain ⟨s,m,l⟩ := List.mem_map.mp this
      exact ⟨s,m,l.trans e⟩
    refine ⟨τ,fun z => ?_,(move_same fun u => ?_).trans (twin_iff.mp k)⟩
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
  · rintro ⟨τ,e,k⟩
    refine ⟨_,assign_complete (τ:=fun n => code (τ (dec n))) (turned_perm g g e),
      twin_iff.mpr (Same.trans (Same.symm (move_same (τ:=τ) fun u => ?_)) k)⟩
    have nf : ((G.map fun r => (r.1,code (τ (dec r.1)))).map Prod.fst).Nodup := by
      rw [List.map_map]; exact g
    have key : send (G.map fun r => (r.1,code (τ (dec r.1)))) (code (T.table.loc u).1) =
        code (τ (dec (code (T.table.loc u).1))) := by
      obtain ⟨r,m,e⟩ := find_mem (live u)
      rw [← e]
      exact send_of_mem nf (List.mem_map_of_mem (f:=fun r => (r.1,code (τ (dec r.1)))) m)
    rw [key,dec_code,dec_code]

section Placed

variable {X : Annals Γ} {Y : Annals Δ}

lemma Placed.live (h : Placed (ofAnnals X) F T) (u : Token (Fin T.length)) :
    seqOf (number F 0) (T.table.loc u).1 ≠ none := by
  obtain ⟨σ,e,f,_,b⟩ := h
  rw [← b u]
  change seqOf _ (σ _) ≠ none
  rw [e]
  exact ((ofAnnals X).leaf _).live

lemma Placed.shift (h : Placed (ofAnnals X) F T) (m : Shift F T U) : Placed (ofAnnals X) F U := by
  obtain ⟨σ,e,f,p,q⟩ := h
  obtain ⟨τ,d,s⟩ := m
  refine ⟨σ.trans τ,fun z => (d (σ z)).trans (e z),
    Fits.like (U:=⟨fun u => ren τ (T.table.loc u),T.table.adj⟩) ?_ s⟩
  exact ⟨f,p,fun u => congrArg (ren τ) (q u)⟩

lemma Placed.renamed (h : Placed (ofAnnals X) F T) (k : Placed (ofAnnals Y) F T) : Renamed X Y := by
  obtain ⟨σ,e,f,p,q⟩ := h
  obtain ⟨τ,d,g,r,s⟩ := k
  refine ⟨σ.trans τ.symm,fun z => ?_,⟨f.symm.trans g,fun u v => ?_⟩,fun u => ?_⟩
  · change Δ (τ.symm (σ z)) = Γ z
    rw [← d,τ.apply_symm_apply,e]
  · have := (p (f.symm u.1,u.2) (f.symm v.1,v.2)).trans (r _ _).symm
    simpa using this
  · have := (s (f.symm u.1,u.2)).trans (q _).symm
    rw [show ((f (f.symm u.1),u.2) : Token _) = u from Prod.ext (f.apply_symm_apply _) rfl] at this
    refine ren_inj (σ:=τ) (this.trans (Prod.ext ?_ rfl))
    exact (τ.apply_symm_apply _).symm

/-- The turn of the roots that belongs to a renaming of placed proofs. -/
lemma Renamed.turn (s : Renamed X Y) (h : Placed (ofAnnals X) F T) (k : Placed (ofAnnals Y) F' U) :
    ∃ π : Equiv.Perm Addr, (∀ z, seqOf (number F' 0) (π z) = seqOf (number F 0) z) ∧
      Same ⟨fun u => ren π (T.table.loc u),T.table.adj⟩ U.table := by
  obtain ⟨ρ,e,m,b⟩ := s
  obtain ⟨σ,e',f,p,q⟩ := h
  obtain ⟨τ,e'',t⟩ := k
  let π : Equiv.Perm Addr := (σ.symm.trans ρ).trans τ
  have πσ (z) : π (σ z) = τ (ρ z) := by
    change τ (ρ (σ.symm (σ z))) = _
    rw [σ.symm_apply_apply]
  refine ⟨π,fun z => ?_,?_⟩
  · change seqOf _ (τ (ρ (σ.symm z))) = _
    rw [e'',e,← e',σ.apply_symm_apply]
  · refine Fits.same (X:=ofAnnals Y) (σ:=τ) ?_ t
    refine ⟨f.trans m.e,fun u v => ?_,fun u => ?_⟩
    · exact (m.adj _ _).symm.trans (p u v)
    · refine (congrArg (ren τ) (b (f u.1,u.2))).trans ?_
      change ren τ (ren ρ _) = ren π (T.table.loc u)
      rw [← q u]
      exact Prod.ext (πσ _).symm rfl

lemma Renamed.perm (s : Renamed X Y) (h : Placed (ofAnnals X) F T)
    (k : Placed (ofAnnals Y) F' U) : F.Perm F' := by
  obtain ⟨π,e,_⟩ := Renamed.turn s h k
  have := (turned_perm (G:=number F 0) (H:=number F' 0) number_distinct number_distinct e).map Prod.snd
  rw [List.map_map] at this
  change ((number F 0).map Prod.snd).Perm _ at this
  rwa [number_snd,number_snd] at this

end Placed

/-! ## Derivations -/

/-- The two contexts are the same up to the order. -/
def agrees (G H : Ctx) : Bool :=
  cond (every (fun r => isAt r.1 H r.2) G) (every (fun r => isAt r.1 G r.2) H) false

lemma isAt_iff {c : ℕ} {A : Formula} (h : isAt c G A = true) : find c G = some A := by
  rw [← seqOf_dec]; exact isAt_spec h

lemma agrees_spec (h : agrees G H = true) : seqOf G = seqOf H := by
  obtain ⟨a,b⟩ := cond_true_iff.mp h
  rw [every_eq] at a b
  funext z
  change find (code z) G = find (code z) H
  cases k : find (code z) G with
  | some A => exact (isAt_iff (a _ (find_some k))).symm
  | none =>
    cases l : find (code z) H with
    | none => rfl
    | some B => exact k.symm.trans (isAt_iff (b _ (find_some l)))

/-- x is a derivation of F with n links that uses every leaf. -/
def sound (F : List Formula) (n : ℕ) (x : PT) : Bool :=
  Option.rec false (fun H => cond (agrees H (number F 0))
    (cond (Nat.beq (size (sheet x)) n) (used (number F 0) (sheet x)) false) false) (probe x)

theorem sound_spec (h : sound F n x = true) (low : ∀ A ∈ F, Low 2 A) (f : flat (number F 0) = true)
    (l : n ≤ 3) : Perm.Proves x x.concl ∧ ∀ p : Perm.Proves x x.concl,
      Modest (strongProof p) ∧ Placed (ofAnnals (strongProof p)) F (sheet x) ∧
        Fintype.card (ofAnnals (strongProof p)).ι = n := by
  unfold sound at h
  cases k : probe x with
  | none => rw [k] at h; cases h
  | some H =>
    rw [k] at h
    obtain ⟨a,h⟩ := cond_true_iff.mp h
    obtain ⟨s,u⟩ := cond_true_iff.mp h
    obtain ⟨w,b,e⟩ := probe_spec k
    have e := e.trans (agrees_spec a)
    refine ⟨⟨w,rfl,by rw [e]; exact flat_incomp f⟩,fun p => ?_⟩
    have shows_ := loose_shows p b
    have free : Atomic.StrongAt (strongProof p) 0 := ⟨x,p,b.free,Image.iso_refl _⟩
    generalize strongProof p = X at shows_ free
    clear p
    revert X
    rw [e]
    intro X shows_ free
    have card : Fintype.card (ofAnnals X).ι = n := by
      rw [shows_.card,Fintype.card_fin,← size_eq]; exact beq_iff.mp s
    refine ⟨⟨⟨flat_incomp f,seqOf_finite _⟩,free,used_spec (distinct_proper number_distinct) u shows_,
      fun z B k => low B ?_,card ▸ l⟩,⟨.refl _,fun _ => rfl,?_⟩,card⟩
    · have := List.mem_map_of_mem (f:=Prod.snd) (find_some k)
      rwa [number_snd] at this
    · obtain ⟨e,p,q⟩ := shows_
      exact ⟨e,p,q⟩

/-! ## The walk -/

/-- The roots and derivations of them. -/
abbrev Bunch := List Formula × List PT

def eqvs (F F' : List Formula) : Bool :=
  List.rec (fun F' => void F') (fun A _ r F' => List.casesOn F' false fun B F' =>
    cond (eqv A B) (r F') false) F F'

lemma eqvs_iff : eqvs F F' = true ↔ F = F' := by
  induction F generalizing F' with
  | nil => cases F' <;> simp [eqvs,void]
  | cons A F ih =>
    cases F' with
    | nil => exact iff_of_false (fun h => by cases h) (by simp)
    | cons B F' =>
      change cond (eqv A B) (eqvs F F') false = true ↔ _
      rw [cond_true_iff,ih,eqv_iff,List.cons.injEq]

/-- No two of the derivations agree. -/
def unlike (F : List Formula) (xs : List PT) : Bool :=
  List.rec true (fun x l r => cond (someOf (fun y => refit F (sheet x) (sheet y)) l) false r) xs

/-- The derivations of the bunch are correct and different, and all tables are among them. -/
def exact (n : ℕ) (Ts : List Tab) (g : Bunch) : Bool :=
  cond (cond (flat (number g.1 0)) (every (sound g.1 n) g.2) false)
    (cond (unlike g.1 g.2) (every (fun T => someOf (fun x => refit g.1 T (sheet x)) g.2) Ts) false) false

/-- The bunches belong to the contexts for which there is a table, in the same order. -/
def walk (n : ℕ) (Fs : List (List Formula)) (D : List Bunch) : Bool :=
  List.rec (fun D => void D) (fun F _ r D => (fun Ts => cond (void Ts) (r D)
    (List.casesOn D false fun g D => cond (cond (eqvs g.1 F) (exact n Ts g) false) (r D) false))
      (drafts F n)) Fs D

structure Walked (n : ℕ) (Fs : List (List Formula)) (D : List Bunch) : Prop where
  sub : (D.map Prod.fst).Sublist Fs
  fine : ∀ g ∈ D, flat (number g.1 0) = true ∧ (∀ x ∈ g.2, sound g.1 n x = true) ∧
    unlike g.1 g.2 = true
  all : ∀ F ∈ Fs, ∀ T ∈ drafts F n, ∃ g ∈ D, g.1 = F ∧ ∃ x ∈ g.2, refit F T (sheet x) = true

lemma Walked.append {Fs Fs' : List (List Formula)} {D D' : List Bunch} (h : Walked n Fs D)
    (k : Walked n Fs' D') : Walked n (Fs ++ Fs') (D ++ D') where
  sub := by rw [List.map_append]; exact h.sub.append k.sub
  fine := fun g m => (List.mem_append.mp m).elim (h.fine g) (k.fine g)
  all := fun F m T t => (List.mem_append.mp m).elim
    (fun m => let ⟨g,o,r⟩ := h.all F m T t; ⟨g,List.mem_append_left _ o,r⟩)
    fun m => let ⟨g,o,r⟩ := k.all F m T t; ⟨g,List.mem_append_right _ o,r⟩

theorem walk_spec {Fs : List (List Formula)} {D : List Bunch} (h : walk n Fs D = true) :
    Walked n Fs D := by
  induction Fs generalizing D with
  | nil =>
    cases D with
    | nil => exact ⟨List.Sublist.slnil,by simp,by simp⟩
    | cons => cases h
  | cons F Fs ih =>
    change cond (void (drafts F n)) (walk n Fs D) (List.casesOn D false fun g D =>
      cond (cond (eqvs g.1 F) (exact n (drafts F n) g) false) (walk n Fs D) false) = true at h
    cases v : void (drafts F n) with
    | true =>
      rw [v] at h
      have k := ih h
      have none_ : drafts F n = [] := by
        cases e : drafts F n with
        | nil => rfl
        | cons => rw [e] at v; cases v
      refine ⟨k.sub.cons _,k.fine,fun F' m T t => ?_⟩
      rcases List.mem_cons.mp m with rfl|m
      · rw [none_] at t; cases t
      · exact k.all F' m T t
    | false =>
      rw [v] at h
      cases D with
      | nil => cases h
      | cons g D =>
        obtain ⟨h,k⟩ := cond_true_iff.mp h
        obtain ⟨e,h⟩ := cond_true_iff.mp h
        obtain rfl := eqvs_iff.mp e
        have k := ih k
        obtain ⟨a,b⟩ := cond_true_iff.mp h
        obtain ⟨f,s⟩ := cond_true_iff.mp a
        obtain ⟨u,c⟩ := cond_true_iff.mp b
        refine ⟨k.sub.cons_cons _,List.forall_mem_cons.mpr ⟨⟨f,(every_eq _ _).mp s,u⟩,k.fine⟩,
          fun F' m T t => ?_⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨g,List.mem_cons_self ..,rfl,(someOf_eq _ _).mp ((every_eq _ _).mp c T t)⟩
        · obtain ⟨g',o,r⟩ := k.all F' m T t
          exact ⟨g',List.mem_cons_of_mem _ o,r⟩

/-! ## Its meaning -/

/-- No formula occurs twice. -/
lemma shallow_nodup (n : ℕ) : (shallow n).Nodup := by
  induction n with
  | zero => exact (by decide : ([lit 0 true,lit 0 false] : List Formula).Nodup)
  | succ n ih =>
    change (app (spread (shallow n) fun A => each (conj A) (shallow n))
      (app (spread (shallow n) fun A => each (disj A) (shallow n)) lits)).Nodup
    simp only [app_eq,spread_eq,each_eq]
    have pairs {f : Formula → Formula → Formula}
        (inj : ∀ A B C D, f A B = f C D → A = C ∧ B = D) :
        ((shallow n).flatMap fun A => (shallow n).map (f A)).Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun A _ => ih.map fun B C e => (inj _ _ _ _ e).2,
        ih.imp fun {A C} ne x a b => ?_⟩
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨_,_,e⟩ := List.mem_map.mp b
      exact ne (inj _ _ _ _ e).1.symm
    refine List.nodup_append.mpr ⟨pairs fun _ _ _ _ e => by cases e; exact ⟨rfl,rfl⟩,
      List.nodup_append.mpr ⟨pairs fun _ _ _ _ e => by cases e; exact ⟨rfl,rfl⟩,
        (by decide : ([lit 0 true,lit 0 false] : List Formula).Nodup),?_⟩,?_⟩
    · rintro _ a _ b rfl
      obtain ⟨_,_,a⟩ := List.mem_flatMap.mp a
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      simp [lits] at b
    · rintro _ a _ b rfl
      obtain ⟨_,_,a⟩ := List.mem_flatMap.mp a
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      rcases List.mem_append.mp b with b|b
      · obtain ⟨_,_,b⟩ := List.mem_flatMap.mp b
        obtain ⟨_,_,b⟩ := List.mem_map.mp b
        cases b
      · simp [lits] at b

lemma pools_low (h : F ∈ pools n) : ∀ A ∈ F, Low 2 A := fun A m =>
  mem_shallow.mp (packs_sub h A m)

section Meaning

variable {D : List Bunch} (h : Walked n (pools n) D) (l : n ≤ 3)

include h l

lemma Walked.good {g : Bunch} (m : g ∈ D) (k : x ∈ g.2) : Perm.Proves x x.concl ∧
    ∀ p : Perm.Proves x x.concl, Modest (strongProof p) ∧
      Placed (ofAnnals (strongProof p)) g.1 (sheet x) ∧
        Fintype.card (ofAnnals (strongProof p)).ι = n := by
  obtain ⟨f,s,_⟩ := h.fine g m
  exact sound_spec (s x k) (pools_low (h.sub.subset (List.mem_map_of_mem m))) f l

/-- Every modest proof with n links is one of the derivations. -/
theorem Walked.complete {X : Annals Γ} (t : Modest X) (e : Fintype.card (ofAnnals X).ι = n) :
    ∃ g ∈ D, ∃ x ∈ g.2, ∀ p : Perm.Proves x x.concl, Renamed X (strongProof p) := by
  obtain ⟨F,m,T,d,pl⟩ := drafts_spec t
  rw [e] at m d
  obtain ⟨g,o,rfl,x,k,r⟩ := h.all F m T d
  refine ⟨g,o,x,k,fun p => ?_⟩
  exact (pl.shift ((refit_iff pl.live).mp r)).renamed ((h.good l o k).2 p).2.1

/-- No two of the derivations agree. -/
theorem Walked.apart : (D.flatMap Prod.snd).Pairwise fun x y =>
    ∀ (p : Perm.Proves x x.concl) (q : Perm.Proves y y.concl),
      ¬ Renamed (strongProof p) (strongProof q) := by
  refine List.pairwise_flatMap.mpr ⟨fun g m => ?_,?_⟩
  · obtain ⟨_,_,u⟩ := h.fine g m
    have good (x) (k : x ∈ g.2) := h.good l m k
    generalize g.2 = xs at u good
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨a,b⟩ := cond_false_iff.mp u
      refine .cons (fun y k p q s => ?_) (ih b fun y k => good y (List.mem_cons_of_mem _ k))
      refine Bool.false_ne_true (a.symm.trans ((someOf_eq _ _).mpr ⟨y,k,?_⟩))
      have px := ((good x (List.mem_cons_self ..)).2 p).2.1
      have py := ((good y (List.mem_cons_of_mem _ k)).2 q).2.1
      exact (refit_iff px.live).mpr (Renamed.turn s px py)
  · have apart := (packs_apart (w:=span) (α:=Formula) (shallow_nodup 2) (Nat.mul 2 n)).sublist h.sub
    refine List.Pairwise.imp_of_mem (fun {g g'} m m' ne x k y k' p q s => ?_)
      (List.pairwise_map.mp apart)
    exact ne (Renamed.perm s ((h.good l m k).2 p).2.1 ((h.good l m' k').2 q).2.1)

end Meaning

end Eval

end PWS.LKStar.Hughes
