import ProofsWithoutSyntax.LKStarHughesThread
import ProofsWithoutSyntax.LKStarHughesTiming

/-!
# Results do not depend on the names of the roots

If the roots of both inputs of a cut are renamed, then the results of G8b and the results of
early collection are renamed in the same way.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Graph (litLabel)
open Image (Annals Enumerates)
open Perm (Addr ASeq)
open Compound (Frame View FitsAt Sound ctx)
open Compound.Cell

variable {Γ Γ' Δ Δ' Ω Ω' : ASeq} {i i' j j' c c' : Addr} {A : Formula}
  {X : Annals Γ} {X' : Annals Γ'} {Y : Annals Δ} {Y' : Annals Δ'} {Z : Annals Ω}
  {zs ws : List Addr} {ρ : Addr → Addr} {ρ₁ ρ₂ : Equiv.Perm Addr}

/-! ## Views -/

lemma zip_map_left {α β γ : Type} {f : α → γ} {l : List α} {m : List β} {a : α} {b : β}
    (h : (a,b) ∈ l.zip m) : (f a,b) ∈ (l.map f).zip m := by
  rw [List.zip_map_left]
  exact List.mem_map.mpr ⟨_,h,rfl⟩

/-- Two proofs with the same rows differ in the names of the roots. -/
theorem view_renames {l : Compound.Rows} (v : View X zs l) (w : View X' (zs.map ρ) l) :
    (ofAnnals X).Renames ρ (ofAnnals X') := by
  obtain ⟨h,r⟩ := view_reads v
  obtain ⟨h',r'⟩ := view_reads w
  have onto (u : Token (ofAnnals X).ι) : ∃ u', h' u' = h u := by
    obtain ⟨x,m,k⟩ := (r.loc u ((ofAnnals X).loc u).1 ((ofAnnals X).loc u).2).mp rfl
    exact r'.all _ (mem_ends.mpr ⟨x,(List.of_mem_zip m).2,Graph.mem_support.mpr ⟨_,k⟩⟩)
  have back (u' : Token (ofAnnals X').ι) : ∃ u, h u = h' u' := by
    obtain ⟨x,m,k⟩ := (r'.loc u' ((ofAnnals X').loc u').1 ((ofAnnals X').loc u').2).mp rfl
    exact r.all _ (mem_ends.mpr ⟨x,(List.of_mem_zip m).2,Graph.mem_support.mpr ⟨_,k⟩⟩)
  choose g hg using onto
  have loc (u) : (ofAnnals X').loc (g u) = ren ρ ((ofAnnals X).loc u) := by
    obtain ⟨x,m,k⟩ := (r.loc u ((ofAnnals X).loc u).1 ((ofAnnals X).loc u).2).mp rfl
    exact (r'.loc _ _ _).mpr ⟨x,zip_map_left m,by rw [hg]; exact k⟩
  have form {z : Addr} (m : z ∈ zs) : Γ' (ρ z) = Γ z := by
    have := w.1.trans v.1.symm
    rw [List.map_map] at this
    exact List.map_inj_left.mp this z m
  have sign (u) : (g u).2 = u.2 := by
    obtain ⟨A,a,s⟩ := (ofAnnals X).leaf u
    obtain ⟨B,b,t⟩ := (ofAnnals X').leaf (g u)
    obtain ⟨x,m,k⟩ := (r.loc u ((ofAnnals X).loc u).1 ((ofAnnals X).loc u).2).mp rfl
    rw [loc] at b t
    change Γ' (ρ _) = some B at b
    rw [form (List.of_mem_zip m).1] at b
    obtain rfl := Option.some.inj (a.symm.trans b)
    have e := spot_unique s t
    unfold litLabel at e
    cases p : u.2 <;> cases q : (g u).2 <;> simp [p,q] at e ⊢
  have link (u v) : (g u).1 = (g v).1 ↔ u.1 = v.1 := by
    rw [← r'.link,hg,hg]; exact r.link u v
  let f (k : (ofAnnals X).ι) : (ofAnnals X').ι := (g (k,false)).1
  have tok (u : Token (ofAnnals X).ι) : (f u.1,u.2) = g u :=
    Prod.ext ((link _ _).mpr rfl) (sign u).symm
  have inj : Function.Injective f := fun k k' e => (link (k,false) (k',false)).mp e
  have surj : Function.Surjective f := by
    intro k
    obtain ⟨u,e⟩ := back (k,false)
    have : g u = (k,false) := r'.inj ((hg u).trans e)
    exact ⟨u.1,(congrArg Prod.fst (tok u)).trans (congrArg Prod.fst this)⟩
  refine ⟨⟨Equiv.ofBijective f ⟨inj,surj⟩,fun u v => ?_⟩,fun u => ?_⟩
  · change _ ↔ (ofAnnals X').C.Adj (f u.1,u.2) (f v.1,v.2)
    rw [tok,tok,r'.adj,hg,hg]
    exact r.adj u v
  · change (ofAnnals X').loc (f u.1,u.2) = _
    rw [tok,loc]

namespace Linking

variable {P : Linking Γ} {P' : Linking Γ'} {Q : Linking Δ} {σ τ : Addr → Addr}

lemma Renames.trans (h : P.Renames σ P') (k : P'.Renames τ Q) : P.Renames (τ ∘ σ) Q := by
  obtain ⟨m,d⟩ := h
  obtain ⟨n,e⟩ := k
  refine ⟨⟨m.e.trans n.e,fun u v => (m.adj u v).trans (n.adj _ _)⟩,fun u => ?_⟩
  exact (e (m.tok u)).trans (congrArg (ren τ) (d u))

/-- Go back along a renaming. -/
lemma Renames.symm (h : P.Renames σ P') (e : ∀ z, Γ z ≠ none → τ (σ z) = z) :
    P'.Renames τ P := by
  obtain ⟨m,d⟩ := h
  have back (u : Token P'.ι) : m.tok (m.e.symm u.1,u.2) = u :=
    Prod.ext (m.e.apply_symm_apply _) rfl
  refine ⟨⟨m.e.symm,fun u v => ?_⟩,fun u => ?_⟩
  · have := m.adj (m.e.symm u.1,u.2) (m.e.symm v.1,v.2)
    change _ ↔ P'.C.Adj (m.tok _) (m.tok _) at this
    rw [back,back] at this
    exact this.symm
  · have := d (m.e.symm u.1,u.2)
    rw [back] at this
    rw [this]
    exact Prod.ext (e _ (P.leaf _).live).symm rfl

end Linking

/-- Two proofs that rename X in the same way are isomorphic. -/
lemma renamed_unique {Q Q' : Annals Γ'} (h : (ofAnnals X).Renames ρ₁ (ofAnnals Q))
    (k : (ofAnnals X).Renames ρ₁ (ofAnnals Q')) : Q.toData.Iso Q'.toData := by
  refine ofAnnals_iso.mp (Linking.Renames.iso ((h.symm (τ:=ρ₁.symm) fun z _ =>
    ρ₁.symm_apply_apply z).trans k) fun z _ => ρ₁.apply_symm_apply z)

/-! ## Renamed frames -/

/-- The renaming of the residual context. -/
def glue (Γ : ASeq) (i : Addr) (ρ₁ ρ₂ : Addr → Addr) (z : Addr) : Addr :=
  if z ≠ i ∧ Γ z ≠ none then ρ₁ z else ρ₂ z

/-- The roots of two cuts correspond. -/
structure Turned (Γ Δ Γ' Δ' : ASeq) (i j i' j' : Addr) (ρ₁ ρ₂ : Equiv.Perm Addr) : Prop where
  first : ρ₁ i = i'
  second : ρ₂ j = j'
  left : ∀ z, Γ' (ρ₁ z) = Γ z
  right : ∀ z, Δ' (ρ₂ z) = Δ z

namespace Turned

variable (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂)

include t

lemma symm : Turned Γ' Δ' Γ Δ i' j' i j ρ₁.symm ρ₂.symm where
  first := by rw [← t.first,ρ₁.symm_apply_apply]
  second := by rw [← t.second,ρ₂.symm_apply_apply]
  left := fun z => by rw [← t.left,ρ₁.apply_symm_apply]
  right := fun z => by rw [← t.right,ρ₂.apply_symm_apply]

omit t in
lemma glue_left {z : Addr} (n : z ≠ i) (h : Γ z ≠ none) : glue Γ i ρ₁ ρ₂ z = ρ₁ z :=
  ite_eq_left ⟨n,h⟩

omit t in
lemma glue_right (f : Frame Γ Δ Ω i j A) {z : Addr} (n : z ≠ j) (h : Δ z ≠ none) :
    glue Γ i ρ₁ ρ₂ z = ρ₂ z := ite_eq_right fun k => f.apart k.1 k.2 n h

/-- A root of the residual context, on one of the two sides. -/
lemma glue_cases (f : Frame Γ Δ Ω i j A) (f' : Frame Γ' Δ' Ω' i' j' A) {z : Addr}
    (h : Ω z ≠ none) : (glue Γ i ρ₁ ρ₂ z = ρ₁ z ∧ ρ₁ z ≠ i' ∧ Γ' (ρ₁ z) ≠ none ∧
      Ω' (ρ₁ z) = Ω z) ∨ (glue Γ i ρ₁ ρ₂ z = ρ₂ z ∧ ρ₂ z ≠ j' ∧ Δ' (ρ₂ z) ≠ none ∧
        Ω' (ρ₂ z) = Ω z) := by
  rcases f.cover h with ⟨n,k⟩|⟨n,k⟩
  · have n' : ρ₁ z ≠ i' := fun e => n (ρ₁.injective (e.trans t.first.symm))
    have k' : Γ' (ρ₁ z) ≠ none := by rwa [t.left]
    exact .inl ⟨glue_left n k,n',k',by rw [f'.left n' k',t.left,f.left n k]⟩
  · have n' : ρ₂ z ≠ j' := fun e => n (ρ₂.injective (e.trans t.second.symm))
    have k' : Δ' (ρ₂ z) ≠ none := by rwa [t.right]
    exact .inr ⟨glue_right f n k,n',k',by rw [f'.right n' k',t.right,f.right n k]⟩

lemma glue_root (f : Frame Γ Δ Ω i j A) (f' : Frame Γ' Δ' Ω' i' j' A) {z : Addr}
    (h : Ω z ≠ none) : Ω' (glue Γ i ρ₁ ρ₂ z) = Ω z := by
  rcases t.glue_cases f f' h with ⟨e,_,_,k⟩|⟨e,_,_,k⟩ <;> rw [e,k]

/-- The renamings of the two residual contexts are inverse to each other. -/
lemma glue_back (f : Frame Γ Δ Ω i j A) (f' : Frame Γ' Δ' Ω' i' j' A) {z : Addr}
    (h : Ω z ≠ none) : glue Γ' i' ρ₁.symm ρ₂.symm (glue Γ i ρ₁ ρ₂ z) = z := by
  rcases t.glue_cases f f' h with ⟨e,n,k,_⟩|⟨e,n,k,_⟩
  · rw [e,glue_left n k,ρ₁.symm_apply_apply]
  · rw [e,glue_right f' n k,ρ₂.symm_apply_apply]

end Turned

/-! ## The results of G8b -/

lemma enumerates_map (ρ₁ : Equiv.Perm Addr) (e : Enumerates Γ zs) (h : ∀ z, Γ' (ρ₁ z) = Γ z) :
    Enumerates Γ' (zs.map ρ₁) := by
  refine ⟨e.1.map ρ₁.injective,fun z => ?_⟩
  rw [← ρ₁.apply_symm_apply z,h,← e.2]
  exact List.mem_map_of_injective ρ₁.injective

/-- A renamed proof has the same rows. -/
lemma view_turned {l : Compound.Rows} (inc : Perm.Incomp Γ') (e : Enumerates Γ zs)
    (v : View X zs l) (s : Sound l) (h : ∀ z, Γ' (ρ₁ z) = Γ z)
    (r : (ofAnnals X).Renames ρ₁ (ofAnnals X')) : View X' (zs.map ρ₁) l := by
  have fit : FitsAt Γ' (zs.map ρ₁) l := by
    unfold FitsAt
    rw [List.map_map,← v.1]
    exact List.map_congr_left fun z _ => h z
  obtain ⟨X₀,v₀,_⟩ := Compound.realize inc (enumerates_map ρ₁ e h) fit s
  exact v₀.map (renamed_unique (view_renames v v₀) r)

theorem large_turned (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (f : Frame Γ Δ Ω i j A)
    (f' : Frame Γ' Δ' Ω' i' j' A) (a : Perm.Incomp Γ') (b : Perm.Incomp Δ')
    (d : Perm.Incomp Ω') (x : (ofAnnals X).Renames ρ₁ (ofAnnals X'))
    (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y'))
    (r : Compound.Large Compound.graphs i j X Y Z) :
    ∃ Z' : Annals Ω', Compound.Large Compound.graphs i' j' X' Y' Z' ∧
      (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z') := by
  obtain ⟨zs,ws,s,l,s',m,p,q,e,e',u,k,v,k',o,w⟩ := r
  have ex := enumerates_map ρ₁ e t.left
  have ey := enumerates_map ρ₂ e' t.right
  have vx := view_turned a e u k t.left x
  have vy := view_turned b e' v k' t.right y
  rw [List.map_cons,t.first] at ex vx
  rw [List.map_cons,t.second] at ey vy
  have g : s'.ty = s.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail e' v.1).1]
  have both : (zs ++ ws).map (glue Γ i ρ₁ ρ₂) = zs.map ρ₁ ++ ws.map ρ₂ := by
    rw [List.map_append]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun z m => ?_)
      (List.map_congr_left fun z m => ?_)
    · exact Turned.glue_left (fun h => (List.nodup_cons.mp e.1).1 (h ▸ m))
        ((e.2 z).mp (List.mem_cons_of_mem _ m))
    · exact Turned.glue_right f (fun h => (List.nodup_cons.mp e'.1).1 (h ▸ m))
        ((e'.2 z).mp (List.mem_cons_of_mem _ m))
  have fit : FitsAt Ω' (zs.map ρ₁ ++ ws.map ρ₂) (p ++ q) := by
    rw [← both]
    unfold FitsAt
    rw [List.map_map,← w.1]
    exact List.map_congr_left fun z m => t.glue_root f f' (((f.enumerates e e').2 z).mp m)
  obtain ⟨Z',w',_⟩ := Compound.realize d (f'.enumerates ex ey) fit
    (Compound.graph_safe o g k k').2.2
  exact ⟨Z',⟨_,_,s,l,s',m,p,q,ex,ey,vx,k,vy,k',o,w'⟩,view_renames w (both ▸ w')⟩

/-! ## Results with early collection -/

/-- The renaming of a start state. The addresses at c or below it go to c'. -/
def turn (c c' : Addr) (ρ : Addr → Addr) (z : Addr) : Addr :=
  if c <:+ z then shift c c' z else ρ z

lemma turn_below (c c' p : Addr) (ρ : Addr → Addr) : turn c c' ρ (p ++ c) = p ++ c' :=
  (ite_eq_left (List.suffix_append p c)).trans (shift_below c c' p)

lemma turn_self (c c' : Addr) (ρ : Addr → Addr) : turn c c' ρ c = c' := turn_below c c' [] ρ

lemma turn_off {z : Addr} (h : ¬ c <:+ z) : turn c c' ρ z = ρ z := ite_eq_right h

theorem start_turned (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (f : Frame Γ Δ Ω i j A)
    (f' : Frame Γ' Δ' Ω' i' j' A) (h : Clear Ω c) (h' : Clear Ω' c')
    (x : (ofAnnals X).Renames ρ₁ (ofAnnals X')) (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y')) :
    Alike (turn c c' (glue Γ i ρ₁ ρ₂)) (start f h (ofAnnals X) (ofAnnals Y))
      (start f' h' (ofAnnals X') (ofAnnals Y')) := by
  have old {z} (n : cutTarget Ω c A z ≠ none) : z = c ∨ z ≠ c ∧ Ω z ≠ none := by
    by_cases e : z = c
    · exact .inl e
    · exact .inr ⟨e,by rwa [cut_off e] at n⟩
  have off {z} (n : Ω z ≠ none) : turn c c' (glue Γ i ρ₁ ρ₂) z = glue Γ i ρ₁ ρ₂ z :=
    turn_off (h z n)
  have live {z} (n : Ω z ≠ none) : Ω' (glue Γ i ρ₁ ρ₂ z) ≠ none := by
    rwa [t.glue_root f f' n]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z n
    rcases old n with rfl|⟨e,k⟩
    · exact (congrArg (cutTarget Ω' c' A) (turn_self z c' _)).trans (cut_at.trans cut_at.symm)
    · refine (congrArg (cutTarget Ω' c' A) (off k)).trans ?_
      exact (cut_off (h'.ne (live k))).trans ((t.glue_root f f' k).trans (cut_off e).symm)
  · intro z w n k e
    rcases old n with rfl|⟨_,b⟩ <;> rcases old k with rfl|⟨_,b'⟩
    · rfl
    · rw [turn_self,off b'] at e
      exact (h'.ne (live b') e.symm).elim
    · rw [turn_self,off b] at e
      exact (h'.ne (live b) e).elim
    · rw [off b,off b'] at e
      rw [← t.glue_back f f' b,e,t.glue_back f f' b']
  · intro d m p
    obtain rfl := Finset.mem_singleton.mp m
    rw [turn_below,turn_self]
  · intro d
    constructor
    · intro m
      exact ⟨c,Finset.mem_singleton_self c,(turn_self c c' _).trans (Finset.mem_singleton.mp m).symm⟩
    · rintro ⟨e,m,rfl⟩
      obtain rfl := Finset.mem_singleton.mp m
      exact Finset.mem_singleton.mpr (turn_self _ c' _)
  · refine Linking.conjoin_match x y (plant_first f h) (plant_second f h) (plant_first f' h')
      (plant_second f' h') (fun z _ => ?_) (fun z _ => ?_) (turn_self c c' _)
      (fun z n k => ?_) fun z n k => ?_
    · rw [← t.first]; exact ρ₁.injective.eq_iff
    · rw [← t.second]; exact ρ₂.injective.eq_iff
    · rw [off (by rwa [f.left n k]),Turned.glue_left n k]
    · rw [off (by rwa [f.right n k]),Turned.glue_right f n k]

variable {S S' : State}

/-- Results with early collection are renamed. -/
theorem early_renames (a : Alike ρ S S') (o : S.Ok) (o' : S'.Ok) (e' : S'.rest = Ω')
    (h : Early S Z) : ∃ Z' : Annals Ω', Early S' Z' ∧ (ofAnnals Z).Renames ρ (ofAnnals Z') := by
  obtain ⟨t,r,⟨n,l⟩,i⟩ := h
  have lift {t t' : State} (b : Alike ρ t t') (l : t.X.Lifts Set.univ) : t'.X.Lifts Set.univ := by
    obtain ⟨m,d⟩ := b.iso
    have := (Linking.lifts_renames m d b.root _).mp l
    rwa [Set.image_univ,m.e.surjective.range_eq] at this
  have go : ∃ t', Relation.ReflTransGen Eager S' t' ∧ Alike ρ t t' ∧ t.Ok ∧ t'.Ok ∧
      t'.rest = S'.rest := by
    clear n l i
    induction r with
    | refl => exact ⟨S',.refl,a,o,o',rfl⟩
    | tail _ h ih =>
      obtain ⟨u,r,b,p,p',e⟩ := ih
      rcases h with h|⟨l,h⟩
      · obtain ⟨v,k,d⟩ := b.collect h
        exact ⟨v,r.tail (.inl k),d,(Step.ok (.inr h) p).1,(Step.ok (.inr k) p').1,
          (Step.ok (.inr k) p').2.trans e⟩
      · obtain ⟨v,k,d⟩ := b.reduce p p' h
        exact ⟨v,r.tail (.inr ⟨lift b l,k⟩),d,(Step.ok (.inl h) p).1,(Step.ok (.inl k) p').1,
          (Step.ok (.inl k) p').2.trans e⟩
  obtain ⟨t',r',b,_,_,e⟩ := go
  have n' := b.no_cuts n
  have l' := lift b l
  obtain rfl : t'.Γ = Ω' := (State.rest_empty n').symm.trans (e.trans e')
  have some_ : Nonempty t'.X.ι := by
    obtain ⟨m,_⟩ := b.iso
    obtain ⟨g,_⟩ := i
    exact (ofAnnals_live Z).map fun u => m.e (g.symm u)
  exact ⟨_,⟨t',r',⟨n',l'⟩,(ofAnnals_proof t'.X some_ l').symm⟩,
    (Linking.Renames.iso_left i.symm b.iso).iso_right (ofAnnals_proof t'.X some_ l').symm⟩

/-! ## Comparing the two kinds of results -/

lemma Linking.Renames.congr {P : Linking Γ} {P' : Linking Γ'} {σ τ : Addr → Addr}
    (h : P.Renames σ P') (e : ∀ z, Γ z ≠ none → σ z = τ z) : P.Renames τ P' := by
  obtain ⟨m,d⟩ := h
  exact ⟨m,fun u => (d u).trans (Prod.ext (e _ (P.leaf u).live) rfl)⟩

theorem early_turned (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (f : Frame Γ Δ Ω i j A)
    (f' : Frame Γ' Δ' Ω' i' j' A) (fin : (Image.rootsOf Ω').Finite)
    (x : (ofAnnals X).Renames ρ₁ (ofAnnals X')) (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y'))
    (r : EliminateEarly f X Y Z) : ∃ Z' : Annals Ω', EliminateEarly f' X' Y' Z' ∧
      (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z') := by
  obtain ⟨c,h,r⟩ := r
  obtain ⟨c',h'⟩ := exists_clear fin
  obtain ⟨Z',r',k⟩ := early_renames (start_turned t f f' h h' x y) (start_ok h) (start_ok h')
    (start_rest h') r
  exact ⟨Z',⟨c',h',r'⟩,k.congr fun z n => turn_off (h z n)⟩

/-- R relates the results a of one cut to the results b of another. -/
structure Matches {α β : Type _} (R : α → β → Prop) (E L : α → Prop) (E' L' : β → Prop) :
    Prop where
  early : ∀ {a b}, R a b → (E a ↔ E' b)
  large : ∀ {a b}, R a b → (L a ↔ L' b)
  left : ∀ a, E a ∨ L a → ∃ b, R a b
  right : ∀ b, E' b ∨ L' b → ∃ a, R a b

namespace Matches

variable {α β : Type _} {R : α → β → Prop} {E L : α → Prop} {E' L' : β → Prop}
  (m : Matches R E L E' L')

include m

lemma all : (∀ a, E a ↔ L a) ↔ ∀ b, E' b ↔ L' b := by
  constructor
  · refine fun h b => ⟨fun e => ?_,fun l => ?_⟩
    · obtain ⟨a,r⟩ := m.right b (.inl e)
      exact (m.large r).mp ((h a).mp ((m.early r).mpr e))
    · obtain ⟨a,r⟩ := m.right b (.inr l)
      exact (m.early r).mp ((h a).mpr ((m.large r).mpr l))
  · refine fun h a => ⟨fun e => ?_,fun l => ?_⟩
    · obtain ⟨b,r⟩ := m.left a (.inl e)
      exact (m.large r).mpr ((h b).mp ((m.early r).mp e))
    · obtain ⟨b,r⟩ := m.left a (.inr l)
      exact (m.early r).mpr ((h b).mpr ((m.large r).mp l))

lemma common : (∃ a, E a ∧ L a) ↔ ∃ b, E' b ∧ L' b := by
  constructor
  · rintro ⟨a,e,l⟩
    obtain ⟨b,r⟩ := m.left a (.inl e)
    exact ⟨b,(m.early r).mp e,(m.large r).mp l⟩
  · rintro ⟨b,e,l⟩
    obtain ⟨a,r⟩ := m.right b (.inl e)
    exact ⟨a,(m.early r).mpr e,(m.large r).mpr l⟩

lemma other : (∃ a, E a ∧ ¬ L a) ↔ ∃ b, E' b ∧ ¬ L' b := by
  constructor
  · rintro ⟨a,e,l⟩
    obtain ⟨b,r⟩ := m.left a (.inl e)
    exact ⟨b,(m.early r).mp e,fun k => l ((m.large r).mpr k)⟩
  · rintro ⟨b,e,l⟩
    obtain ⟨a,r⟩ := m.right b (.inl e)
    exact ⟨a,(m.early r).mpr e,fun k => l ((m.large r).mp k)⟩

lemma apart : (∀ a, E a → ¬ L a) ↔ ∀ b, E' b → ¬ L' b := by
  have := not_congr m.common
  push Not at this
  exact this

end Matches

/-- Results that are renamed to the same result are isomorphic. -/
lemma Turned.glue_unique (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (f : Frame Γ Δ Ω i j A)
    (f' : Frame Γ' Δ' Ω' i' j' A) {Z₁ Z₂ : Annals Ω} {Z' : Annals Ω'}
    (h : (ofAnnals Z₁).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z'))
    (k : (ofAnnals Z₂).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z')) : Z₁.toData.Iso Z₂.toData :=
  ofAnnals_iso.mp (Linking.Renames.iso (h.trans (k.symm (τ:=glue Γ' i' ρ₁.symm ρ₂.symm)
    fun _ n => t.glue_back f f' n)) fun _ n => t.glue_back f f' n)

/-- The results of two cuts whose inputs differ in the names of the roots correspond. -/
theorem results_turned (t : Turned Γ Δ Γ' Δ' i j i' j' ρ₁ ρ₂) (compound : ∀ a s, A ≠ lit a s)
    (f : Frame Γ Δ Ω i j A) (f' : Frame Γ' Δ' Ω' i' j' A) (a : Compound.Target Γ)
    (b : Compound.Target Δ) (o : Perm.Incomp Ω) (a' : Compound.Target Γ')
    (b' : Compound.Target Δ') (o' : Perm.Incomp Ω') (x : (ofAnnals X).Renames ρ₁ (ofAnnals X'))
    (y : (ofAnnals Y).Renames ρ₂ (ofAnnals Y')) :
    Matches (fun (Z : Annals Ω) (Z' : Annals Ω') =>
        (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z'))
      (EliminateEarly f X Y) (Compound.Reduce f X Y)
      (EliminateEarly f' X' Y') (Compound.Reduce f' X' Y') := by
  have xs := x.symm (τ:=ρ₁.symm) fun z _ => ρ₁.symm_apply_apply z
  have ys := y.symm (τ:=ρ₂.symm) fun z _ => ρ₂.symm_apply_apply z
  have big {Γ Δ Ω : ASeq} {i j} {f : Frame Γ Δ Ω i j A} {X : Annals Γ} {Y : Annals Δ}
      {Z : Annals Ω} : Compound.Reduce f X Y Z ↔ Compound.Large Compound.graphs i j X Y Z := by
    cases A with
    | lit a s => exact (compound a s rfl).elim
    | conj | disj => exact Iff.rfl
  have go {Z : Annals Ω} (r : Compound.Reduce f X Y Z) : ∃ Z' : Annals Ω',
      Compound.Reduce f' X' Y' Z' ∧ (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z') := by
    obtain ⟨Z',r,k⟩ := large_turned t f f' a'.inc b'.inc o' x y (big.mp r)
    exact ⟨Z',big.mpr r,k⟩
  have come {Z' : Annals Ω'} (r : Compound.Reduce f' X' Y' Z') : ∃ Z : Annals Ω,
      Compound.Reduce f X Y Z ∧
        (ofAnnals Z').Renames (glue Γ' i' ρ₁.symm ρ₂.symm) (ofAnnals Z) := by
    obtain ⟨Z,r,k⟩ := large_turned t.symm f' f a.inc b.inc o xs ys (big.mp r)
    exact ⟨Z,big.mpr r,k⟩
  have inv {Z : Annals Ω} {Z' : Annals Ω'}
      (k : (ofAnnals Z').Renames (glue Γ' i' ρ₁.symm ρ₂.symm) (ofAnnals Z)) :
      (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z') :=
    k.symm fun z n => t.symm.glue_back f' f n
  have same {Z : Annals Ω} {Z₁ Z₂ : Annals Ω'}
      (h : (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z₁))
      (k : (ofAnnals Z).Renames (glue Γ i ρ₁ ρ₂) (ofAnnals Z₂)) : Z₁.toData.Iso Z₂.toData := by
    refine ofAnnals_iso.mp (Linking.Renames.iso ((h.symm (τ:=glue Γ' i' ρ₁.symm ρ₂.symm)
      fun z n => t.glue_back f f' n).trans k) fun z n => ?_)
    exact t.symm.glue_back f' f n
  refine ⟨fun {Z Z'} k => ⟨fun r => ?_,fun r => ?_⟩,fun {Z Z'} k => ⟨fun r => ?_,fun r => ?_⟩,
    fun Z r => ?_,fun Z' r => ?_⟩
  · obtain ⟨Z₁,r,h⟩ := early_turned t f f' (f'.finite a' b') x y r
    exact (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _) (same h k)).mp r
  · obtain ⟨Z₁,r,h⟩ := early_turned t.symm f' f (f.finite a b) xs ys r
    exact (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _) (t.glue_unique f f' (inv h) k)).mp r
  · obtain ⟨Z₁,r,h⟩ := go r
    exact r.map (Image.iso_refl _) (Image.iso_refl _) (same h k)
  · obtain ⟨Z₁,r,h⟩ := come r
    exact r.map (Image.iso_refl _) (Image.iso_refl _) (t.glue_unique f f' (inv h) k)
  · rcases r with r|r
    · obtain ⟨Z',_,h⟩ := early_turned t f f' (f'.finite a' b') x y r
      exact ⟨Z',h⟩
    · obtain ⟨Z',_,h⟩ := go r
      exact ⟨Z',h⟩
  · rcases r with r|r
    · obtain ⟨Z,_,h⟩ := early_turned t.symm f' f (f.finite a b) xs ys r
      exact ⟨Z,inv h⟩
    · obtain ⟨Z,_,h⟩ := come r
      exact ⟨Z,inv h⟩

end PWS.LKStar.Hughes
