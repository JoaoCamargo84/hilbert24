import ProofsWithoutSyntax.LKStarG13Program
import ProofsWithoutSyntax.LKStarG13Timing
import ProofsWithoutSyntax.LKStarDerivationCut
import ProofsWithoutSyntax.LKStarG11CutSketch

/-!
# G13 E2: rows of trees and tables of links

Rows of expansion trees present an Annals proof (`View`), and so does a table of its links
(`Shows`). `tab` computes the table from the rows. Tables present isomorphic proofs exactly if they
are equal up to the names of the links (`same_iff`), which can be tested. `reduce_rows` says that
the results of G8b can be computed from any rows of the two inputs.
-/

namespace PWS.LKStar.G13

open PWS.LKStar.Formula Graph Compound Hughes Hughes.Linking
open Image (Annals Enumerates JoinOK)
open Perm (Addr ASeq)
open Compound.Cell

variable {Γ Δ Ω : ASeq} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {zs ws : List Addr}
  {l m : Rows} {x y : Slot} {i j : Addr} {A : Formula}

/-! ## The table of the rows -/

/-- The names of the links in the rows. -/
def names (l : Rows) : Finset ℕ := ((ends l).map Prod.fst).toFinset

abbrev Name (l : Rows) := {n // n ∈ names l}

/-- All places of an end. -/
def places (zs : List Addr) (l : Rows) (u : Token ℕ) : Multiset Loc :=
  ((zs.zip l : List (Addr × Slot)) : Multiset (Addr × Slot)).bind fun c =>
    (c.2.draw.vertices.filter fun v => v.1 = u).map fun v => (c.1,v.2)

lemma mem_places {u : Token ℕ} {c : Loc} : c ∈ places zs l u ↔
    ∃ x, (c.1,x) ∈ zs.zip l ∧ (u,c.2) ∈ x.draw.vertices := by
  simp only [places,Multiset.mem_bind,Multiset.mem_coe,Multiset.mem_map,Multiset.mem_filter]
  constructor
  · rintro ⟨⟨z,x⟩,h,⟨u',p⟩,⟨k,rfl⟩,rfl⟩; exact ⟨x,h,k⟩
  · rintro ⟨x,h,k⟩; exact ⟨(c.1,x),h,(u,c.2),⟨k,rfl⟩,rfl⟩

/-- The place of an end, if there is just one. -/
def place (zs : List Addr) (l : Rows) (u : Token ℕ) : Loc :=
  if h : (places zs l u).dedup.card = 1 then
    Multiset.choose (fun _ => True) (places zs l u) (by
      obtain ⟨c,e⟩ := Multiset.card_eq_one.mp h
      have m (d) : d ∈ places zs l u ↔ d = c := by
        rw [← Multiset.mem_dedup,e,Multiset.mem_singleton]
      exact ⟨c,⟨(m c).mpr rfl,trivial⟩,fun d k => (m d).mp k.1⟩)
  else ([],[])

lemma place_eq {u : Token ℕ} {c : Loc} (h : ∀ d, d ∈ places zs l u ↔ d = c) :
    place zs l u = c := by
  have e : (places zs l u).dedup.card = 1 := by
    rw [Multiset.card_eq_one]
    refine ⟨c,(Multiset.Nodup.ext (Multiset.nodup_dedup _) (Multiset.nodup_singleton _)).mpr
      fun d => ?_⟩
    rw [Multiset.mem_dedup,h,Multiset.mem_singleton]
  unfold place
  rw [dite_eq_left e]
  exact (h _).mp (Multiset.choose_mem ..)

instance (g : Graph ℕ) (u v : Token ℕ) : Decidable (g.Linked u v) :=
  inferInstanceAs (Decidable ((u,v) ∈ g.edges ∨ (v,u) ∈ g.edges))

/-- The table of the links in the rows l at the roots zs. -/
def tab (zs : List Addr) (l : Rows) : Table (Name l) where
  loc u := place zs l (u.1.1,u.2)
  adj u v := decide (∃ x ∈ l,x.draw.Linked (u.1.1,u.2) (v.1.1,v.2))

lemma label_sign {ι κ : Type} {f : ι → ℕ} {g : κ → ℕ} {u : Token ι} {v : Token κ}
    (h : litLabel f u = litLabel g v) : u.2 = v.2 := by
  obtain ⟨_,_|_⟩ := u <;> obtain ⟨_,_|_⟩ := v <;> first | rfl | cases h

/-- **The table of the rows is a table of the proof.** -/
theorem tab_shows (v : View X zs l) (s : Sound l) : (ofAnnals X).Shows (tab zs l) := by
  obtain ⟨h,r⟩ := view_reads v
  obtain ⟨name,raw⟩ := s.raw
  -- the ends keep their signs
  have sign (u : Token (ofAnnals X).ι) : (h u).2 = u.2 := by
    obtain ⟨x,m,k⟩ := (r.loc u _ _).mp rfl
    obtain ⟨A,a,b⟩ := (ofAnnals X).leaf u
    have t : x.ty = A := Option.some.inj ((fits_at v.1 m).symm.trans a)
    cases x with
    | gap B => exact (Multiset.notMem_zero _ k).elim
    | hit w =>
      obtain rfl : w.1 = A := t
      obtain ⟨c,e,f⟩ := spot_vertex b
      have lab := raw.labels w (List.mem_filterMap.mpr ⟨_,(List.of_mem_zip m).2,rfl⟩) (h u) c
        (by rw [e]; exact k)
      exact (label_sign (f.symm.trans lab)).symm
  have hh (k : (ofAnnals X).ι) (b : Bool) : h (k,b) = ((h (k,false)).1,b) :=
    Prod.ext ((r.link (k,b) (k,false)).mpr rfl) (sign _)
  have mem (k : (ofAnnals X).ι) : (h (k,false)).1 ∈ names l := by
    obtain ⟨x,m,k'⟩ := (r.loc (k,false) _ _).mp rfl
    refine Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ ?_)
    exact mem_ends.mpr ⟨x,(List.of_mem_zip m).2,mem_support.mpr ⟨_,k'⟩⟩
  let g (k : (ofAnnals X).ι) : Name l := ⟨(h (k,false)).1,mem k⟩
  have bij : Function.Bijective g := by
    constructor
    · intro a b e
      exact (r.link (a,false) (b,false)).mp (congrArg Subtype.val e)
    · rintro ⟨n,m⟩
      obtain ⟨u,m',rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp m)
      obtain ⟨w,rfl⟩ := r.all u m'
      exact ⟨w.1,Subtype.ext (congrArg Prod.fst (hh w.1 w.2)).symm⟩
  refine ⟨(Equiv.ofBijective g bij).symm,?_⟩
  have key (u : Token (Name l)) : h ((Equiv.ofBijective g bij).symm u.1,u.2) = (u.1.1,u.2) := by
    rw [hh]
    have := congrArg Subtype.val ((Equiv.ofBijective g bij).apply_symm_apply u.1)
    exact Prod.ext this rfl
  refine ⟨fun u v => ?_,fun u => ?_⟩
  · rw [r.adj,key,key]; exact decide_eq_true_iff.symm
  · refine (place_eq fun d => ?_).symm
    rw [mem_places,← key,← r.loc]
    exact eq_comm

/-! ## Equality of tables -/

variable {κ μ : Type} {T : Table κ} {U : Table μ}

/-- Two tables agree up to the names of the links. -/
def Same (T : Table κ) (U : Table μ) : Prop := ∃ e : κ ≃ μ,
  (∀ a b c d, T.adj (a,b) (c,d) = U.adj (e a,b) (e c,d)) ∧ ∀ a b, U.loc (e a,b) = T.loc (a,b)

theorem same_iff {X : Linking Γ} {Y : Linking Δ} (a : X.Shows T) (b : Y.Shows U) :
    Same T U ↔ X.Iso Y := by
  obtain ⟨f,hf,gf⟩ := a
  obtain ⟨g,hg,gg⟩ := b
  constructor
  · rintro ⟨e,adj,loc⟩
    refine ⟨f.symm.trans (e.trans g),?_,?_⟩
    · rintro ⟨u,s⟩ ⟨z,t⟩
      obtain ⟨i,rfl⟩ := f.surjective u
      obtain ⟨j,rfl⟩ := f.surjective z
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      rw [hf (i,s) (j,t),hg (e i,s) (e j,t),adj]
    · rintro ⟨u,s⟩
      obtain ⟨i,rfl⟩ := f.surjective u
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
      exact (gg (e i,s)).trans ((loc i s).trans (gf (i,s)).symm)
  · rintro ⟨e,h,k⟩
    refine ⟨f.trans (e.trans g.symm),?_,?_⟩
    · intro i s j t
      have z := hg (g.symm (e (f i)),s) (g.symm (e (f j)),t)
      simp only [Equiv.apply_symm_apply] at z
      exact Bool.eq_iff_iff.mpr ((hf (i,s) (j,t)).symm.trans ((h (f i,s) (f j,t)).trans z))
    · intro i s
      have z := gg (g.symm (e (f i)),s)
      simp only [Equiv.apply_symm_apply] at z
      exact z.symm.trans ((k (f i,s)).trans (gf (i,s)))

instance [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] (T : Table κ) (U : Table μ) :
    Decidable (Same T U) := by unfold Same; infer_instance

/-! ## The results of G8b from fixed rows -/

/-- **Every presentation of the inputs by rows gives all results.** -/
theorem reduce_rows (f : Compound.Frame Γ Δ Ω i j A) (hi : Perm.Incomp Γ) (hj : Perm.Incomp Δ)
    (o : Perm.Incomp Ω) (e : Enumerates Γ (i :: zs)) (d : Enumerates Δ (j :: ws))
    (vx : View X (i :: zs) (x :: l)) (sx : Sound (x :: l))
    (vy : View Y (j :: ws) (y :: m)) (sy : Sound (y :: m)) :
    Compound.Reduce f X Y Z ↔
      ∃ p q, Calculate forest x l y m p q ∧ View Z (zs ++ ws) (p ++ q) := by
  obtain ⟨tx,tl⟩ := f.tail e vx.1
  obtain ⟨ty,tm⟩ := f.swap.tail d vy.1
  subst tx
  have a : y.ty = x.ty.dual := ty
  have u : Gentzen.Boundary Γ (i :: zs) (x.ty :: ctx l) := Gentzen.boundary_of_fit hi e vx.1
  have v : Gentzen.Boundary Δ (j :: ws) (x.ty.dual :: ctx m) :=
    a ▸ Gentzen.boundary_of_fit hj d vy.1
  have w : Gentzen.Boundary Ω (zs ++ ws) (ctx l ++ ctx m) := by
    have := Gentzen.boundary_of_fit o (f.enumerates e d) (tl.app tm)
    rwa [ctx_app] at this
  obtain ⟨p,hp⟩ := Gentzen.factor_code sx.factor
  obtain ⟨q,hq⟩ := Gentzen.factor_code sy.factor
  have hp := hp.rep sx
  have hq := hq.rep sy
  have fp : Gentzen.Free p (x.ty :: ctx l) := hp.free
  have fq : Gentzen.Free q (x.ty.dual :: ctx m) := a ▸ hq.free
  have ix := (Gentzen.write_paper u fp rfl hp).iso vx
  have iy := (Gentzen.write_paper v fq (by rw [ctx_cons,a]) hq).iso vy
  rw [← Compound.reduce_congr ix iy (Image.iso_refl _),← Derivation.cutoff_reduce f u v w fp fq]
  constructor
  · rintro ⟨r,h,k,n⟩
    obtain ⟨l',m',t,c⟩ := (Derivation.cutoff_rows hp hq a).mp k
    obtain ⟨b₁,b₂,_⟩ := calculate_safe t a sx sy
    exact ⟨l',m',t,(Gentzen.write_paper w h (by rw [ctx_app,b₁,b₂]) c).map n⟩
  · rintro ⟨l',m',t,c⟩
    obtain ⟨b₁,b₂,so⟩ := calculate_safe t a sx sy
    obtain ⟨r,hr⟩ := Gentzen.factor_code so.factor
    have hr := hr.rep so
    have h : Gentzen.Free r (ctx l ++ ctx m) := by
      have := hr.free; rwa [ctx_app,b₁,b₂] at this
    exact ⟨r,h,(Derivation.cutoff_rows hp hq a).mpr ⟨l',m',t,hr⟩,
      (Gentzen.write_paper w h (by rw [ctx_app,b₁,b₂]) hr).iso c⟩

end PWS.LKStar.G13
