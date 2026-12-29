import ProofsWithoutSyntax.LKStarG12OverRun

/-!
# Mix-free cuts whose formula is used once

For Mix-free inputs that use every leaf of the cut formula once, early collection has a common
result with G8b exactly if the connectives have an order without shared links, and the same
results exactly if no order shares one. These are a1 and a2 of G12, the converses of
`clean_agrees` and `ordered_contact`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Image (Annals Test hit localJoins row JoinOK Covers joins)
open Atomic (StrongAt)
open Perm (Addr ASeq)
open Hughes hiding Joined Meets
open Hughes.Linking

variable {Γ Δ Ω : ASeq} {A : Formula} {c i j z : Addr} {P : Annals Γ} {Q : Annals Δ}

/-! ## The whole run -/

/-- An early run over a state without Mix: its result covers the proof reached in place, and if
no link lies above another one, the run is an order of the connectives without shared links. -/
theorem run_over {S t : State} (run : Relation.ReflTransGen Round S t) (tc : t.cuts = ∅)
    {Z : Annals Ω} (tz : t.X.core.Iso (ofAnnals Z)) : ∀ {Y X₀ : Linking S.Γ} {φ : Y.ι → X₀.ι},
      S.X.core.Iso Y → Net ⟨S.Γ,S.cuts,X₀⟩ → Over Y X₀ φ → Nonempty Y.ι →
        ∃ (Z₀ : Linking t.Γ) (ν : X₀.ι → ℕ) (f : Token X₀.ι → Token Z₀.ι)
          (φ' : (ofAnnals Z).ι → Z₀.ι), Threads ⟨S.Γ,S.cuts,X₀⟩ Z₀ ν f ∧ Function.Surjective φ' ∧
            Fintype.card Z₀.ι = 1 + away X₀ S.cuts ∧ (Function.Injective φ' →
              Function.Injective φ ∧ Schedule ⟨S.Γ,S.cuts,X₀⟩ untouched) := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro Y X₀ φ iso n ov ne
    obtain ⟨ν,f,th⟩ := threads_done (S:=⟨t.Γ,t.cuts,X₀⟩) tc (Linking.Iso.refl X₀)
    obtain ⟨e,_,_⟩ := iso.symm.trans tz
    have sur := ov.sur (iso.lifts.mp (core_lifts _)) ne n.firm.whole
    refine ⟨X₀,ν,f,φ ∘ e.symm,th,sur.comp e.symm.surjective,?_,fun inj => ⟨?_,?_⟩⟩
    · have s := n.size
      have w : State.weight ⟨t.Γ,t.cuts,X₀⟩ = 0 := by
        change ∑ c ∈ t.cuts, _ = 0
        rw [tc]; rfl
      have cc : (⟨t.Γ,t.cuts,X₀⟩ : State).cuts.card = 0 := by
        change t.cuts.card = 0
        rw [tc]; rfl
      rw [w,cc] at s
      change 2 * Fintype.card X₀.ι = 2 + 2 * away X₀ t.cuts + 0 + 0 at s
      omega
    · intro a b h
      have := inj (a₁:=e a) (a₂:=e b) (by simpa using h)
      exact e.injective this
    · refine .done fun u d s p q m _ => ?_
      have m : d ∈ t.cuts := m
      rw [tc] at m
      exact (Finset.notMem_empty d m).elim
  | @head S u st _ ih =>
    intro Y X₀ φ iso n ov ne
    obtain ⟨Y₁,e₁,c,m,r⟩ := st
    obtain ⟨ε,adj,loc⟩ := e₁.symm.trans iso
    have ov₁ : Over Y₁ X₀ (φ ∘ ε) := ⟨fun v => (ov.loc (ε v.1,v.2)).trans (loc v),
      fun v w e => ov.adj _ _ ((adj v w).mp e)⟩
    obtain ⟨ne₂,Z₁,X₂,D,θ,g,φ₁,r₂,tn,n₁,ov₂,back⟩ := step_over (T:=⟨S.Γ,S.cuts,X₀⟩) n ov₁
      (e₁.lifts.mp (core_lifts _)) (ne.map ε.symm) m r (Linking.Iso.refl _)
    obtain ⟨Z₀,ν,f,φ',th,su,ca,ba⟩ := ih (Linking.Iso.refl _) n₁ ov₂ ne₂
    refine ⟨Z₀,_,_,φ',tn.threads th,su,ca.trans (congrArg _ (away_step
      (S':=⟨u.Γ,u.cuts,X₂⟩) n.ok m r₂ tn)),fun inj => ?_⟩
    obtain ⟨i₁,sc⟩ := ba inj
    obtain ⟨i₀,cl⟩ := back i₁
    refine ⟨fun a b h => ?_,?_⟩
    · have := i₀ (a₁:=ε.symm a) (a₂:=ε.symm b) (by simpa using h)
      exact ε.symm.injective this
    · obtain ⟨B,k⟩ := n.ok.cut c m
      obtain ⟨p,a,w⟩ := spot_exists (conj B B.dual)
      obtain ⟨b,q,rfl,_⟩ := spot_conj.mp w
      obtain ⟨v,l⟩ := (n.lone c m _ k).all w
      exact schedule_before (turn_fwd n.ok m r₂ tn) tn cl sc l

/-! ## States all of whose early results have the size of G8b -/

/-- Every early result has as many links as the proof reached in place. -/
def Tight (T : State) : Prop := ∀ Ω : ASeq, T.rest = Ω → ∀ Z : Annals Ω, Early T Z →
  Fintype.card (ofAnnals Z).ι = 1 + away T.X T.cuts

variable {T : State}

/-- A state whose early results all have this size shares no link at its pending cuts. -/
lemma tight_now (n : Net T) (h : Tight T) (m : c ∈ T.cuts) : CleanAt T c [] := by
  obtain ⟨S',r⟩ := progress n.ok m
  obtain ⟨neY,Z₁,X₂,D,θ,g,φ₁,r₂,tn,n₁,ov₁,back⟩ := step_over n (Over.refl T.X) n.lift n.some_ m r
    (Linking.Iso.refl _)
  obtain ⟨ok',rest'⟩ := r.ok n.ok m
  have lax : S'.X.Lax := let ⟨k,hk⟩ := neY.some; ⟨k,hk⟩
  obtain ⟨Z,e⟩ := early_total ok' lax rest'
  obtain ⟨t,run,tc,tz⟩ := e.rounds
  obtain ⟨Z₀,ν,f,φ',_,su,ca,ba⟩ := run_over run tc tz (Linking.Iso.refl _) n₁ ov₁ neY
  have size := h _ rfl Z (by
    obtain ⟨v,run,fin,i⟩ := e
    exact ⟨v,.head (.inr ⟨n.lift,c,m,r⟩) run,fin,i⟩)
  have eq : Fintype.card (ofAnnals Z).ι = Fintype.card Z₀.ι :=
    size.trans (ca.trans (congrArg _ (away_step (S':=⟨S'.Γ,S'.cuts,X₂⟩) n.ok m r₂ tn))).symm
  have inj := ((Fintype.bijective_iff_surjective_and_card φ').mpr ⟨su,eq⟩).injective
  exact (back (ba inj).1).2

/-- Such a state shares no link in any order. -/
theorem tight_clean (w : Path) : ∀ {T : State}, Net T → Tight T → ∀ c ∈ T.cuts, CleanAt T c w := by
  induction w with
  | nil => exact fun n h c m => tight_now n h m
  | cons b w ih =>
    intro T n h c m
    obtain ⟨S',r⟩ := progress n.ok m
    by_cases lt : ∃ x s, T.Γ c = some (conj (lit x s) (lit x (!s)))
    · -- a literal cut has no connective below
      obtain ⟨x,s,k⟩ := lt
      intro u v s₁ s₂ p q hu
      obtain ⟨q',l,w'⟩ := (T.X.leaf u).at_root k (by rw [hu])
      obtain ⟨b',q',rfl,w'⟩ := spot_conj.mp w'
      rw [hu] at l
      obtain ⟨rfl,rfl⟩ := List.cons.inj (congrArg Prod.snd l)
      cases s₁ <;> exact w'.elim
    · push Not at lt
      obtain ⟨o,op,cuts,_⟩ := cut_halves n.ok m r lt
      have ready : Ready T c := ⟨n.firm,tight_now n h m⟩
      obtain ⟨V,run,e₁,e₂,_,iso⟩ := collect_run S'
      obtain ⟨Γ',K',X'⟩ := S'
      obtain ⟨Γ₂,K₂,Y⟩ := V
      cases e₁; cases e₂
      obtain ⟨fi,D,θ,g,t⟩ := firm_step ready m r iso
      have n₁ : Net ⟨Γ',K',Y⟩ := n.step m r t fi.lift fi.lone
      have h₁ : Tight ⟨Γ',K',Y⟩ := by
        intro Ω e Z z
        refine (h Ω ?_ Z ?_).trans (congrArg _ (away_step n.ok m r t).symm)
        · exact (r.ok n.ok m).2.symm.trans e
        · obtain ⟨v,run',fin,i⟩ := z
          refine ⟨v,.head (.inr ⟨n.lift,c,m,r⟩) (.trans ?_ run'),fin,i⟩
          exact Relation.ReflTransGen.mono (fun _ _ => .inl) _ _ run
      have mb : child c b ∈ K' := by
        rw [show K' = _ from cuts]
        cases b <;> simp [child]
      exact clean_prev (turn_fwd n.ok m r t) t mb (ih n₁ h₁ _ mb)

/-! ## The inputs -/

/-- An Annals proof and its linking have the same ends at every root. -/
lemma annals_copy (P : Annals Γ) (z : Addr) : ∃ φ : Token (ofAnnals P).ι → P.W,
    Copy P.C (ofAnnals P).C (row P.h z) (ends (ofAnnals P) z) φ := by
  obtain ⟨φ,adj,_,over⟩ := ofAnnals_data P
  refine ⟨φ,φ.injective,fun x y _ _ => adj x y,fun x s => ?_,fun u _ => φ.surjective u⟩
  have e : P.h (φ x) = (ofAnnals P).site x := over x
  change (ofAnnals P).loc x = (z,s) ↔ (P.h (φ x)).z = z ∧ (P.h (φ x)).path = s
  rw [e,← (ofAnnals P).site_loc]
  exact Prod.mk_inj

/-- The facts of G6 for the linking of a Mix-free proof. -/
lemma strong_count (tP : Compound.Target Γ) (hP : StrongAt P 0) : Fits (ofAnnals P) ∧
    Mass.Meets (ofAnnals P) ∧ ∀ s : Finset Addr, (∀ v, ((ofAnnals P).loc v).1 ∈ s) →
      Fintype.card (ofAnnals P).ι = 1 + ∑ z ∈ s, part (ofAnnals P) z := by
  obtain ⟨cov,ok,card⟩ := (Examples.strong_links tP.inc P 0).mp hP
  refine ⟨fun z A k => ?_,fun z k => ?_,fun s hs => ?_⟩
  · obtain ⟨φ,co⟩ := annals_copy P z
    exact co.test.mpr (ok z A k)
  · obtain ⟨v,e⟩ := cov z k
    obtain ⟨φ,co⟩ := annals_copy P z
    obtain ⟨x,rfl⟩ := co.all v ⟨_,e,rfl⟩
    exact ⟨x,hit_ends.mp (co.hits.mpr ⟨_,e,rfl⟩)⟩
  · have sites (v : P.W) : (P.h v).z ∈ s := by
      obtain ⟨φ,co⟩ := annals_copy P (P.h v).z
      obtain ⟨x,rfl⟩ := co.all v ⟨_,rfl,rfl⟩
      rw [← hit_ends.mp (co.hits.mpr ⟨_,rfl,rfl⟩)]
      exact hs x
    have j : joins P = ∑ z ∈ s, part (ofAnnals P) z := by
      rw [Image.joins_eq_sum P s sites]
      refine Finset.sum_congr rfl fun z _ => ?_
      obtain ⟨φ,co⟩ := annals_copy P z
      cases k : Γ z with
      | none => rw [part_none k]; rfl
      | some B => rw [part_some k,co.mass]; rfl
    rw [card,j]; rfl

/-- The start of a Mix-free cut whose formula is used once is a state without Mix. -/
theorem start_net (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (tP : Compound.Target Γ)
    (tQ : Compound.Target Δ) (hP : StrongAt P 0) (hQ : StrongAt Q 0) (o : OnceEach P Q i j A) :
    Net (start f h (ofAnnals P) (ofAnnals Q)) := by
  have fi := start_firm f h hP hQ o
  obtain ⟨fP,mP,cP⟩ := strong_count tP hP
  obtain ⟨fQ,mQ,cQ⟩ := strong_count tQ hQ
  let E := (ofAnnals P).encode (ofAnnals Q) f h
  have lo : E.Lone c (conj A A.dual) := encode_lone f h o
  have root : cutTarget Ω c A c = some (conj A A.dual) := cut_at
  have locL (v : Token (ofAnnals P).ι) : E.loc (.inl v.1,v.2) =
      plant i c false ((ofAnnals P).loc v) := rfl
  have locR (v : Token (ofAnnals Q).ι) : E.loc (.inr v.1,v.2) =
      plant j c true ((ofAnnals Q).loc v) := rfl
  have offP {z} (a : z ≠ i) (b : Γ z ≠ none) : z ≠ c := h.ne (by rwa [f.left a b])
  have offQ {z} (a : z ≠ j) (b : Δ z ≠ none) : z ≠ c := h.ne (by rwa [f.right a b])
  -- the contexts are copied
  have copyP {z} (a : z ≠ i) (b : Γ z ≠ none) : Copy E.C (ofAnnals P).C (ends E z)
      (ends (ofAnnals P) z) (fun v => (.inl v.1,v.2)) := by
    have row (v : Token (ofAnnals P).ι) (s) : ends (ofAnnals P) z v s ↔
        ends E z (.inl v.1,v.2) s := by
      unfold ends
      rw [locL]
      by_cases r : ((ofAnnals P).loc v).1 = i
      · rw [show (ofAnnals P).loc v = (i,((ofAnnals P).loc v).2) from Prod.ext r rfl,plant_at]
        exact iff_of_false (fun e => a (congrArg Prod.fst e).symm)
          fun e => offP a b (congrArg Prod.fst e).symm
      · rw [plant_off r]
    refine ⟨fun x y e => ?_,fun _ _ _ _ => Iff.rfl,row,?_⟩
    · obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact Prod.ext (Sum.inl.inj e₁) e₂
    · rintro ⟨v|v,s⟩ hv
      · exact ⟨(v,s),rfl⟩
      · have hv : (plant j c true ((ofAnnals Q).loc (v,s))).1 = z := hit_ends.mp hv
        by_cases r : ((ofAnnals Q).loc (v,s)).1 = j
        · rw [show (ofAnnals Q).loc (v,s) = (j,((ofAnnals Q).loc (v,s)).2) from Prod.ext r rfl,
            plant_at] at hv
          exact (offP a b hv.symm).elim
        · rw [plant_off r] at hv
          have := ((ofAnnals Q).leaf (v,s)).live
          rw [hv] at this r
          exact (f.apart a b r this).elim
  have copyQ {z} (a : z ≠ j) (b : Δ z ≠ none) : Copy E.C (ofAnnals Q).C (ends E z)
      (ends (ofAnnals Q) z) (fun v => (.inr v.1,v.2)) := by
    have row (v : Token (ofAnnals Q).ι) (s) : ends (ofAnnals Q) z v s ↔
        ends E z (.inr v.1,v.2) s := by
      unfold ends
      rw [locR]
      by_cases r : ((ofAnnals Q).loc v).1 = j
      · rw [show (ofAnnals Q).loc v = (j,((ofAnnals Q).loc v).2) from Prod.ext r rfl,plant_at]
        exact iff_of_false (fun e => a (congrArg Prod.fst e).symm)
          fun e => offQ a b (congrArg Prod.fst e).symm
      · rw [plant_off r]
    refine ⟨fun x y e => ?_,fun _ _ _ _ => Iff.rfl,row,?_⟩
    · obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact Prod.ext (Sum.inr.inj e₁) e₂
    · rintro ⟨v|v,s⟩ hv
      · have hv : (plant i c false ((ofAnnals P).loc (v,s))).1 = z := hit_ends.mp hv
        by_cases r : ((ofAnnals P).loc (v,s)).1 = i
        · rw [show (ofAnnals P).loc (v,s) = (i,((ofAnnals P).loc (v,s)).2) from Prod.ext r rfl,
            plant_at] at hv
          exact (offQ a b hv.symm).elim
        · rw [plant_off r] at hv
          have := ((ofAnnals P).leaf (v,s)).live
          rw [hv] at this r
          exact (f.apart r this a b).elim
      · exact ⟨(v,s),rfl⟩
  have side {z B} (n : z ≠ c) (k : cutTarget Ω c A z = some B) :
      (z ≠ i ∧ Γ z = some B) ∨ (z ≠ j ∧ Δ z = some B) := by
    rw [cut_off n] at k
    rcases f.cover (z:=z) (by rw [k]; simp) with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨a,(f.left a b).symm.trans k⟩
    · exact .inr ⟨a,(f.right a b).symm.trans k⟩
  refine ⟨fi.ok,fi.lift,fi.lone,fun z B k => ?_,fun z k => ?_,?_⟩
  · have k : cutTarget Ω c A z = some B := k
    change Test E.C B (ends E z)
    by_cases n : z = c
    · subst n
      cases Option.some.inj (root.symm.trans k)
      exact (lone_full root lo).test.1
    · rcases side n k with ⟨a,b⟩|⟨a,b⟩
      · exact (copyP a (by rw [b]; simp)).test.mp (fP z B b)
      · exact (copyQ a (by rw [b]; simp)).test.mp (fQ z B b)
  · have k : cutTarget Ω c A z ≠ none := k
    change ∃ v, (E.loc v).1 = z
    by_cases n : z = c
    · subst n
      obtain ⟨p,a,s⟩ := spot_exists (conj A A.dual)
      obtain ⟨u,e⟩ := lo.all s
      exact ⟨u,by rw [e]⟩
    · obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp k
      rcases side n k with ⟨a,b⟩|⟨a,b⟩
      · obtain ⟨v,e⟩ := mP z (by rw [b]; simp)
        exact ⟨_,hit_ends.mp ((copyP a (by rw [b]; simp)).hits.mp (hit_ends.mpr e))⟩
      · obtain ⟨v,e⟩ := mQ z (by rw [b]; simp)
        exact ⟨_,hit_ends.mp ((copyQ a (by rw [b]; simp)).hits.mp (hit_ends.mpr e))⟩
  · -- the count
    let sP : Finset Addr := insert i (Finset.univ.image fun v => ((ofAnnals P).loc v).1)
    let sQ : Finset Addr := insert j (Finset.univ.image fun v => ((ofAnnals Q).loc v).1)
    have inP (v) : ((ofAnnals P).loc v).1 ∈ sP :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    have inQ (v) : ((ofAnnals Q).loc v).1 ∈ sQ :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    have liveP {z} (m : z ∈ sP.erase i) : z ≠ i ∧ Γ z ≠ none := by
      obtain ⟨a,m⟩ := Finset.mem_erase.mp m
      refine ⟨a,?_⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp m).resolve_left a)
      exact ((ofAnnals P).leaf v).live
    have liveQ {z} (m : z ∈ sQ.erase j) : z ≠ j ∧ Δ z ≠ none := by
      obtain ⟨a,m⟩ := Finset.mem_erase.mp m
      refine ⟨a,?_⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp m).resolve_left a)
      exact ((ofAnnals Q).leaf v).live
    let s : Finset Addr := insert c (sP.erase i ∪ sQ.erase j)
    have hs (v) : (E.loc v).1 ∈ s := by
      rcases v with ⟨v|v,b⟩
      · change (plant i c false ((ofAnnals P).loc (v,b))).1 ∈ s
        by_cases r : ((ofAnnals P).loc (v,b)).1 = i
        · rw [show (ofAnnals P).loc (v,b) = (i,((ofAnnals P).loc (v,b)).2) from Prod.ext r rfl,
            plant_at]
          exact Finset.mem_insert_self _ _
        · rw [plant_off r]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨r,inP _⟩))
      · change (plant j c true ((ofAnnals Q).loc (v,b))).1 ∈ s
        by_cases r : ((ofAnnals Q).loc (v,b)).1 = j
        · rw [show (ofAnnals Q).loc (v,b) = (j,((ofAnnals Q).loc (v,b)).2) from Prod.ext r rfl,
            plant_at]
          exact Finset.mem_insert_self _ _
        · rw [plant_off r]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨r,inQ _⟩))
    refine (size_iff (T:=start f h (ofAnnals P) (ofAnnals Q)) fi.ok fi.lone hs (by
      intro d m
      rw [Finset.mem_singleton.mp m]; exact Finset.mem_insert_self _ _)).mpr ?_
    change Fintype.card E.ι = 1 + ∑ z ∈ s, part E z
    have nc : c ∉ sP.erase i ∪ sQ.erase j := by
      intro m
      rcases Finset.mem_union.mp m with m|m
      · exact offP (liveP m).1 (liveP m).2 rfl
      · exact offQ (liveQ m).1 (liveQ m).2 rfl
    have dis : Disjoint (sP.erase i) (sQ.erase j) := Finset.disjoint_left.mpr fun z a b =>
      f.apart (liveP a).1 (liveP a).2 (liveQ b).1 (liveQ b).2
    have cardE : Fintype.card E.ι = Fintype.card (ofAnnals P).ι + Fintype.card (ofAnnals Q).ι := by
      change Fintype.card ((ofAnnals P).ι ⊕ (ofAnnals Q).ι) = _
      convert Fintype.card_sum
    have partP {z} (m : z ∈ sP.erase i) : part E z = part (ofAnnals P) z := by
      obtain ⟨a,b⟩ := liveP m
      obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp b
      have k' : cutTarget Ω c A z = some B := (cut_off (offP a b)).trans ((f.left a b).trans k)
      rw [part_some k,part_some k']
      exact (copyP a b).mass.symm
    have partQ {z} (m : z ∈ sQ.erase j) : part E z = part (ofAnnals Q) z := by
      obtain ⟨a,b⟩ := liveQ m
      obtain ⟨B,k⟩ := Option.ne_none_iff_exists'.mp b
      have k' : cutTarget Ω c A z = some B := (cut_off (offQ a b)).trans ((f.right a b).trans k)
      rw [part_some k,part_some k']
      exact (copyQ a b).mass.symm
    rw [Finset.sum_insert nc,Finset.sum_union dis,Finset.sum_congr rfl fun z m => partP m,
      Finset.sum_congr rfl fun z m => partQ m,part_lone root lo,cardE,cP sP inP,cQ sQ inQ,
      ← Finset.add_sum_erase sP _ (Finset.mem_insert_self _ _),
      ← Finset.add_sum_erase sQ _ (Finset.mem_insert_self _ _),part_lone f.first o.1,
      part_lone f.second o.2]
    simp only [ands]
    omega

end PWS.LKStar.G12.Mass
