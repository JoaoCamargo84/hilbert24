import ProofsWithoutSyntax.LKStarAgreementCriterion
import ProofsWithoutSyntax.LKStarAgreementBridge
import ProofsWithoutSyntax.LKStarHughesRenamed
import ProofsWithoutSyntax.LKStarHughesExchange

/-!
# The criteria do not depend on names

`Clean`, `Bridged`, `Sparse` and `OnceEach` are preserved by isomorphism of the inputs, by
renaming the roots and by exchanging the inputs. It suffices to test one fresh root for the cut.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Compound (Frame)
open Image (Annals)
open Perm (Addr ASeq)

variable {S S' : State} {c c' : Addr} {r : Bool}

/-- The state S' with the cut c' is S with the cut c, up to names. If r holds, the two sides of
the cut are exchanged. -/
structure Same (S S' : State) (c c' : Addr) (r : Bool) where
  m : Linking.Match S.X S'.X
  at_ : ∀ u b p, S'.X.loc (m.tok u) = (c',(r ^^ b) :: p) ↔ S.X.loc u = (c,b :: p)
  here : ∀ u, (S'.X.loc (m.tok u)).1 = c' ↔ (S.X.loc u).1 = c
  root : ∀ u v, (S'.X.loc (m.tok u)).1 = (S'.X.loc (m.tok v)).1 ↔ (S.X.loc u).1 = (S.X.loc v).1
  loc : ∀ u v, S'.X.loc (m.tok u) = S'.X.loc (m.tok v) ↔ S.X.loc u = S.X.loc v
  out : ∀ u, (S'.X.loc (m.tok u)).1 ∈ S'.cuts ↔ (S.X.loc u).1 ∈ S.cuts
  raw : ∀ u v, (raw S'.Γ).Adj (S'.X.loc (m.tok u)) (S'.X.loc (m.tok v)) ↔
    (raw S.Γ).Adj (S.X.loc u) (S.X.loc v)
  forks : ∀ s w, (∃ F, S'.Γ c' = some F ∧ Forks F ((r ^^ s) :: w)) ↔
    ∃ F, S.Γ c = some F ∧ Forks F (s :: w)

lemma twist (r b : Bool) : (r ^^ (r ^^ b)) = b := by cases r <;> cases b <;> rfl

namespace Same

variable (e : Same S S' c c' r)

lemma back (u : Token S'.X.ι) : e.m.tok (e.m.e.symm u.1,u.2) = u :=
  Prod.ext (e.m.e.apply_symm_apply _) rfl

/-- The inverse. -/
def symm : Same S' S c' c r where
  m := ⟨e.m.e.symm,fun u v => by
    rw [e.m.adj]
    change _ ↔ S'.X.C.Adj (e.m.tok (e.m.e.symm u.1,u.2)) (e.m.tok (e.m.e.symm v.1,v.2))
    rw [e.back,e.back]⟩
  at_ u b p := by
    have := e.at_ (e.m.e.symm u.1,u.2) (r ^^ b) p
    rw [e.back,twist] at this; exact this.symm
  here u := by have := e.here (e.m.e.symm u.1,u.2); rw [e.back] at this; exact this.symm
  root u v := by
    have := e.root (e.m.e.symm u.1,u.2) (e.m.e.symm v.1,v.2)
    rw [e.back,e.back] at this; exact this.symm
  loc u v := by
    have := e.loc (e.m.e.symm u.1,u.2) (e.m.e.symm v.1,v.2)
    rw [e.back,e.back] at this; exact this.symm
  out u := by have := e.out (e.m.e.symm u.1,u.2); rw [e.back] at this; exact this.symm
  raw u v := by
    have := e.raw (e.m.e.symm u.1,u.2) (e.m.e.symm v.1,v.2)
    rw [e.back,e.back] at this; exact this.symm
  forks s w := by have := e.forks (r ^^ s) w; rw [twist] at this; exact this.symm

include e

lemma conn {w k l} (h : Conn S c w k l) : Conn S' c' w (e.m.e k) (e.m.e l) := by
  induction h with
  | rel k l h =>
    refine .rel _ _ ?_
    cases h with
    | @edge u v h n =>
      exact .edge (u:=e.m.tok u) (v:=e.m.tok v) ((e.m.adj u v).mp h) (mt (e.out u).mp n)
    | @cut u v h m n =>
      exact .cut (u:=e.m.tok u) (v:=e.m.tok v) ((e.root u v).mpr h) ((e.out u).mpr m)
        (mt (e.here u).mp n)
    | @port u v s t p q h k b =>
      exact .port (u:=e.m.tok u) (v:=e.m.tok v) ((e.at_ u s p).mpr h) ((e.at_ v t q).mpr k) b
  | refl => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans _ _ _ k

lemma clean {w} (h : CleanAt S' c' w) : CleanAt S c w := by
  intro u v s t p q a b k
  obtain ⟨x,y⟩ := h ((e.at_ u s _).mpr a) ((e.at_ v t _).mpr b) (e.conn k)
  refine ⟨by simpa using x,fun a' b' p' q' f g => (y f g).imp id fun n k => n ((e.raw u v).mpr k)⟩

lemma clean_iff {w} : CleanAt S c w ↔ CleanAt S' c' w := ⟨e.symm.clean,e.clean⟩

lemma sparse (h : Sparse S') : Sparse S := by
  intro u v a b k
  have := h (e.m.tok u) (e.m.tok v) (mt (e.out u).mp a) (mt (e.out v).mp b) ((e.loc u v).mpr k)
  exact Prod.ext (e.m.e.injective (congrArg Prod.fst this)) (congrArg Prod.snd this :)

lemma sparse_iff : Sparse S ↔ Sparse S' := ⟨e.symm.sparse,e.sparse⟩

lemma bridged (h : Bridged S c) : Bridged S' c' := by
  obtain ⟨s,w,a,b,f,k,oa,ob,⟨p,la⟩,q,lb⟩ := h
  refine ⟨r ^^ s,w,e.m.tok a,e.m.tok b,(e.forks s w).mpr f,?_,mt (e.out a).mp oa,
    mt (e.out b).mp ob,⟨p,(e.at_ (mate a) _ _).mpr la⟩,q,(e.at_ (mate b) _ _).mpr lb⟩
  clear oa ob la lb
  induction k with
  | rel u v h =>
    refine .rel _ _ ⟨mt (e.out u).mp h.1,h.2.imp (e.m.adj u v).mp ?_⟩
    rintro ⟨rfl,k⟩
    exact ⟨rfl,mt (e.out (mate u)).mp k⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans _ _ _ k

lemma bridged_iff : Bridged S c ↔ Bridged S' c' := ⟨e.bridged,e.symm.bridged⟩

end Same

/-! ## Renaming and exchange -/

lemma Alike.same {ρ : Addr → Addr} (a : Alike ρ S S') (h : c ∈ S.cuts)
    (lc : ∀ z ∈ S.cuts, S.Γ z ≠ none) : Nonempty (Same S S' c (ρ c) false) := by
  have l := lc c h
  obtain ⟨m,d⟩ := a.iso
  have live (u) := (S.X.leaf u).live
  have root (u v) : ρ (S.X.loc u).1 = ρ (S.X.loc v).1 ↔ (S.X.loc u).1 = (S.X.loc v).1 :=
    ⟨a.inj _ _ (live u) (live v),congrArg ρ⟩
  have here (u) : ρ (S.X.loc u).1 = ρ c ↔ (S.X.loc u).1 = c := ⟨a.inj _ _ (live u) l,congrArg ρ⟩
  refine ⟨⟨m,fun u b p => ?_,fun u => ?_,fun u v => ?_,fun u v => ?_,fun u => ?_,fun u v => ?_,
    fun s w => ?_⟩⟩
  · rw [d,Bool.false_xor]
    change (ρ (S.X.loc u).1,(S.X.loc u).2) = _ ↔ _
    rw [Prod.ext_iff,Prod.ext_iff]
    exact and_congr (here u) Iff.rfl
  · rw [d]; exact here u
  · rw [d,d]; exact root u v
  · rw [d,d,Prod.ext_iff,Prod.ext_iff]; exact and_congr (root u v) Iff.rfl
  · rw [d,a.cuts]
    exact ⟨fun ⟨z,k,e⟩ => a.inj _ _ (lc z k) (live u) e ▸ k,fun k => ⟨_,k,rfl⟩⟩
  · rw [d,d]
    change (_ ∧ ∃ A, S'.Γ (ρ (S.X.loc u).1) = some A ∧ _) ↔ _ ∧ ∃ A, S.Γ (S.X.loc u).1 = some A ∧ _
    rw [a.root _ (live u)]
    exact and_congr (root u v) Iff.rfl
  · rw [a.root _ l,Bool.false_xor]

lemma Mirror.same (e : Mirror S S') (h : c ∈ S.cuts) : Nonempty (Same S S' c c true) := by
  obtain ⟨m,d⟩ := e.iso
  have inj {l l' : Loc} : reflect S.cuts l = reflect S.cuts l' ↔ l = l' :=
    ⟨fun h => by rw [← reflect_reflect (K:=S.cuts) l,h,reflect_reflect],congrArg _⟩
  refine ⟨⟨m,fun u b p => ?_,fun u => ?_,fun u v => ?_,fun u v => ?_,fun u => ?_,fun u v => ?_,
    fun s w => ?_⟩⟩
  · rw [d,Bool.true_xor,← reflect_at h]; exact inj
  · rw [d,reflect_root]
  · rw [d,d,reflect_root,reflect_root]
  · rw [d,d]; exact inj
  · rw [d,reflect_root,e.cuts]
  · rw [d,d]; exact e.seq.adj (S.X.leaf u) (S.X.leaf v)
  · obtain ⟨A,B,p,q⟩ := e.seq.on c h
    rw [p,q]
    constructor
    · rintro ⟨_,⟨⟩,f⟩; exact ⟨_,rfl,by cases s <;> exact f⟩
    · rintro ⟨_,⟨⟩,f⟩; exact ⟨_,rfl,by cases s <;> exact f⟩

variable {Γ Δ Ω Γ' Δ' Ω' : ASeq} {i j i' j' : Addr} {A : Formula} {ρ₁ ρ₂ : Equiv.Perm Addr}
  {X : Annals Γ} {Y : Annals Δ} {X' : Annals Γ'} {Y' : Annals Δ'}

/-- No bridge, whatever fresh root the cut gets. -/
def Unbridged (f : Frame Γ Δ Ω i j A) (P : Annals Γ) (Q : Annals Δ) : Prop :=
  ∀ c (h : Clear Ω c), ¬ Bridged (start f h (ofAnnals P) (ofAnnals Q)) c

lemma start_same (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (f : Frame Γ Δ Ω i j A)
    (f' : Frame Γ' Δ' Ω' i' j' A) (h : Clear Ω c) (h' : Clear Ω' c')
    (x : (ofAnnals X).Renames ρ₁ (ofAnnals X')) (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y')) :
    Nonempty (Same (start f h (ofAnnals X) (ofAnnals Y)) (start f' h' (ofAnnals X') (ofAnnals Y'))
      c c' false) := by
  have := (start_turned t f f' h h' x y).same (Finset.mem_singleton_self c)
    fun z k => (start_ok h).live k
  rwa [turn_self] at this

/-- The criteria are the same after renaming the roots of the inputs. -/
theorem criteria_turned (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (f : Frame Γ Δ Ω i j A)
    (f' : Frame Γ' Δ' Ω' i' j' A) (n : (Image.rootsOf Ω).Finite) (n' : (Image.rootsOf Ω').Finite)
    (x : (ofAnnals X).Renames ρ₁ (ofAnnals X')) (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y')) :
    (Clean f X Y ↔ Clean f' X' Y') ∧ (Unbridged f X Y ↔ Unbridged f' X' Y') := by
  obtain ⟨c,h⟩ := exists_clear n
  obtain ⟨c',h'⟩ := exists_clear n'
  refine ⟨⟨fun k d g w => ?_,fun k d g w => ?_⟩,fun k d g b => ?_,fun k d g b => ?_⟩
  · obtain ⟨e⟩ := start_same t f f' h g x y
    exact e.clean_iff.mp (k c h w)
  · obtain ⟨e⟩ := start_same t f f' g h' x y
    exact e.clean_iff.mpr (k c' h' w)
  · obtain ⟨e⟩ := start_same t f f' h g x y
    exact k c h (e.bridged_iff.mpr b)
  · obtain ⟨e⟩ := start_same t f f' g h' x y
    exact k c' h' (e.bridged_iff.mp b)

/-- The criteria depend only on the isomorphism classes of the inputs. -/
theorem criteria_iso (f : Frame Γ Δ Ω i j A) (n : (Image.rootsOf Ω).Finite) {X' : Annals Γ}
    {Y' : Annals Δ} (x : X.toData.Iso X'.toData) (y : Y.toData.Iso Y'.toData) :
    (Clean f X Y ↔ Clean f X' Y') ∧ (Unbridged f X Y ↔ Unbridged f X' Y') :=
  criteria_turned (ρ₁:=1) (ρ₂:=1) ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩ f f n n
    (Linking.renames_id.mpr (ofAnnals_iso.mpr x)) (Linking.renames_id.mpr (ofAnnals_iso.mpr y))

/-- The criteria do not depend on the order of the inputs. -/
theorem criteria_exchange (f : Frame Γ Δ Ω i j A) :
    (Clean f.swap Y X ↔ Clean f X Y) ∧ (Unbridged f.swap Y X ↔ Unbridged f X Y) := by
  have e {c} (h : Clear Ω c) := (start_mirror f h (ofAnnals X) (ofAnnals Y)).same
    (Finset.mem_singleton_self c)
  refine ⟨⟨fun k d g w => ?_,fun k d g w => ?_⟩,fun k d g b => ?_,fun k d g b => ?_⟩ <;>
    obtain ⟨e⟩ := e g
  · exact e.clean_iff.mpr (k d g w)
  · exact e.clean_iff.mp (k d g w)
  · exact k d g (e.bridged_iff.mp b)
  · exact k d g (e.bridged_iff.mpr b)

/-- One fresh root decides the criteria. -/
theorem criteria_at (f : Frame Γ Δ Ω i j A) (h : Clear Ω c) :
    (Clean f X Y ↔ ∀ w, CleanAt (start f h (ofAnnals X) (ofAnnals Y)) c w) ∧
      (Unbridged f X Y ↔ ¬ Bridged (start f h (ofAnnals X) (ofAnnals Y)) c) := by
  have e {d} (g : Clear Ω d) := start_same (ρ₁:=1) (ρ₂:=1) (X:=X) (Y:=Y) (X':=X) (Y':=Y)
    ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩ f f h g (Linking.renames_id.mpr (.refl _))
    (Linking.renames_id.mpr (.refl _))
  refine ⟨⟨fun k => k c h,fun k d g w => ?_⟩,fun k => k c h,fun k d g b => ?_⟩ <;>
    obtain ⟨e⟩ := e g
  · exact e.clean_iff.mp (k w)
  · exact k (e.bridged_iff.mpr b)

lemma Linking.Renames.lone {ρ : Equiv.Perm Addr} {P : Linking Γ} {P' : Linking Γ'}
    (r : P.Renames ρ P') (h : P.Lone i A) : P'.Lone (ρ i) A := by
  obtain ⟨m,d⟩ := r
  have back (u : Token P'.ι) : ∃ v, m.tok v = u :=
    ⟨(m.e.symm u.1,u.2),Prod.ext (m.e.apply_symm_apply _) rfl⟩
  have at_ {v p} (k : P'.loc (m.tok v) = (ρ i,p)) : P.loc v = (i,p) := by
    rw [d] at k
    exact Prod.ext (ρ.injective (congrArg Prod.fst k)) (congrArg Prod.snd k :)
  refine ⟨fun s => ?_,fun {u v p} a b => ?_,fun {u v p q} a b x => ?_⟩
  · obtain ⟨u,e⟩ := h.all s
    exact ⟨m.tok u,by rw [d,e]; rfl⟩
  · obtain ⟨u,rfl⟩ := back u
    obtain ⟨v,rfl⟩ := back v
    exact congrArg m.tok (h.one (at_ a) (at_ b))
  · obtain ⟨u,rfl⟩ := back u
    obtain ⟨v,rfl⟩ := back v
    exact (m.adj u v).mp (h.adj (at_ a) (at_ b) x)

/-- Renaming keeps inputs that use every leaf of the cut formula once. -/
theorem onceEach_turned (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂)
    (x : (ofAnnals X).Renames ρ₁ (ofAnnals X')) (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y')) :
    OnceEach X Y i j A ↔ OnceEach X' Y' i' j' A := by
  have go {Γ Δ Γ' Δ' : ASeq} {i j i' j' ρ₁ ρ₂} {X : Annals Γ} {Y : Annals Δ} {X' : Annals Γ'}
      {Y' : Annals Δ'} (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂)
      (x : (ofAnnals X).Renames ρ₁ (ofAnnals X')) (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y'))
      (o : OnceEach X Y i j A) : OnceEach X' Y' i' j' A := by
    have a := x.lone o.1
    have b := y.lone o.2
    rw [t.first] at a
    rw [t.second] at b
    exact ⟨a,b⟩
  exact ⟨go t x y,go t.symm (x.symm (τ:=ρ₁.symm) fun z _ => ρ₁.symm_apply_apply z)
    (y.symm (τ:=ρ₂.symm) fun z _ => ρ₂.symm_apply_apply z)⟩

theorem onceEach_exchange : OnceEach Y X j i A.dual ↔ OnceEach X Y i j A := by
  unfold OnceEach
  rw [dual_dual]
  exact and_comm

end PWS.LKStar.Hughes
