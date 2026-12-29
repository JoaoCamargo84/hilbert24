import ProofsWithoutSyntax.LKStarHughesLiteral

/-!
# When garbage is collected

A run may collect garbage at any time, only after the last reduction, or
fully before every reduction. For a literal cut the three choices are
compared on the inputs.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)
open Linking

variable {Γ Δ Ω : ASeq} {A : Formula} {c c' i j : Addr} {x : ℕ} {s : Bool} {ρ : Addr → Addr}
variable {S S' t u : State} {Z : Annals Ω}

/-! ## Collecting before every reduction -/

/-- A step that reduces a cut only when every couple lifts. -/
def Eager (u v : State) : Prop := Collects u v ∨ (u.X.Lifts Set.univ ∧ Reduce u v)

/-- Take the hub before every reduction and at the end. -/
def Early (S : State) (Z : Annals Ω) : Prop :=
  ∃ t, Relation.ReflTransGen Eager S t ∧ Final t ∧ t.X.Iso (ofAnnals Z)

lemma Eager.step (h : Eager u t) : Step u t := h.elim .inr fun h => .inl h.2

theorem Early.outcome (h : Early S Z) : Outcome S Z :=
  let ⟨t,r,f,i⟩ := h
  ⟨t,Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Eager.step) _ _ r,f,i⟩

lemma Early.iso {Z' : Annals Ω} (h : Early S Z) (e : (ofAnnals Z).Iso (ofAnnals Z')) :
    Early S Z' :=
  let ⟨t,r,k,i⟩ := h
  ⟨t,r,k,i.trans e⟩

/-- Every lax combinatorial proof has an early normal form. -/
theorem early_total (o : S.Ok) (l : S.X.Lax) (e : S.rest = Ω) : ∃ Z : Annals Ω, Early S Z := by
  induction S using terminates.induction with
  | _ S ih =>
  by_cases h : S.X.Lifts Set.univ
  · by_cases n : S.cuts = ∅
    · obtain rfl : S.Γ = Ω := (State.rest_empty n).symm.trans e
      obtain ⟨k,_⟩ := l
      exact ⟨_,S,.refl,⟨n,h⟩,(ofAnnals_proof S.X ⟨k⟩ h).symm⟩
    · obtain ⟨c,m⟩ := Finset.nonempty_iff_ne_empty.mpr n
      obtain ⟨t,k⟩ := progress o m
      have st : Reduce S t := ⟨c,m,k⟩
      have p := (Step.ok (.inl st) o)
      obtain ⟨Z,v,r,f,i⟩ := ih t ⟨o,.inl st⟩ p.1 (Step.lax (.inl st) l) (p.2.trans e)
      exact ⟨Z,v,.head (.inr ⟨h,st⟩) r,f,i⟩
  · rw [Linking.lifts_iff] at h
    push Not at h
    obtain ⟨i,_,f⟩ := h
    have st : Collects S ⟨S.Γ,S.cuts,S.X.keep {i}ᶜ⟩ := ⟨rfl,rfl,i,f,Linking.Iso.refl _⟩
    have p := (Step.ok (.inr st) o)
    obtain ⟨Z,v,r,f,i⟩ := ih _ ⟨o,.inr st⟩ p.1 (Step.lax (.inr st) l) (p.2.trans e)
    exact ⟨Z,v,.head (.inl st) r,f,i⟩

/-- Every lax combinatorial proof has a late normal form. -/
theorem late_total (o : S.Ok) (l : S.X.Lax) (e : S.rest = Ω) : ∃ Z : Annals Ω, Late S Z := by
  induction S using reduction_terminates.induction with
  | _ S ih =>
  by_cases n : S.cuts = ∅
  · obtain rfl : S.Γ = Ω := (State.rest_empty n).symm.trans e
    exact ⟨S.X.result l,S,.refl,n,(ofAnnals_result S.X l).symm⟩
  · obtain ⟨c,m⟩ := Finset.nonempty_iff_ne_empty.mpr n
    obtain ⟨t,k⟩ := progress o m
    have st : Reduce S t := ⟨c,m,k⟩
    have p := Step.ok (.inl st) o
    obtain ⟨Z,v,r,f,i⟩ := ih t ⟨o,st⟩ p.1 (Step.lax (.inl st) l) (p.2.trans e)
    exact ⟨Z,v,.head st r,f,i⟩

theorem Alike.early (a : Alike ρ S S') (o : S.Ok) (o' : S'.Ok)
    (fix : ∀ z, S.rest z ≠ none → ρ z = z) (h : Early S Z) : Early S' Z := by
  obtain ⟨t,r,⟨n,l⟩,i⟩ := h
  have go : ∃ t', Relation.ReflTransGen Eager S' t' ∧ Alike ρ t t' ∧ t.Ok ∧ t'.Ok ∧
      t.rest = S.rest := by
    clear n l i
    induction r with
    | refl => exact ⟨S',.refl,a,o,o',rfl⟩
    | tail _ h ih =>
      obtain ⟨u,r,b,p,p',e⟩ := ih
      rcases h with h|⟨l,h⟩
      · obtain ⟨v,k,d⟩ := b.collect h
        exact ⟨v,r.tail (.inl k),d,(Step.ok (.inr h) p).1,(Step.ok (.inr k) p').1,
          (Step.ok (.inr h) p).2.trans e⟩
      · obtain ⟨v,k,d⟩ := b.reduce p p' h
        refine ⟨v,r.tail (.inr ⟨?_,k⟩),d,(Step.ok (.inl h) p).1,(Step.ok (.inl k) p').1,
          (Step.ok (.inl h) p).2.trans e⟩
        obtain ⟨m,d⟩ := b.iso
        have := (Linking.lifts_renames m d b.root _).mp l
        rwa [Set.image_univ,m.e.surjective.range_eq] at this
  obtain ⟨t',r',b,_,_,e⟩ := go
  refine ⟨t',r',⟨b.no_cuts n,?_⟩,?_⟩
  · obtain ⟨m,d⟩ := b.iso
    have := (Linking.lifts_renames m d b.root _).mp l
    rwa [Set.image_univ,m.e.surjective.range_eq] at this
  · refine Linking.Iso.trans (Linking.Iso.symm (b.iso.iso fun z k => fix z ?_)) i
    rwa [← e,State.rest_empty n]

/-! ## One literal cut -/

/-- Collecting at the end leaves the hubs of f1[f2] and f2[f1]. -/
theorem literal_late (n : S.cuts = {c}) (h : S.Γ c = some (conj (lit x s) (lit x (!s)))) :
    Late S Z ↔ ∃ side, (S.X.literal h side).core.Iso (ofAnnals Z) := by
  constructor
  · rintro ⟨t,r,stop,e⟩
    rcases Relation.ReflTransGen.cases_head r with rfl|⟨u,⟨d,m,st⟩,r⟩
    · rw [n] at stop; exact (Finset.singleton_ne_empty c stop).elim
    · obtain rfl : d = c := by rw [n] at m; exact Finset.mem_singleton.mp m
      obtain ⟨a,side,b⟩ := cut_literal h st
      have none : u.cuts = ∅ := by rw [a,n]; simp
      rcases Relation.ReflTransGen.cases_head r with rfl|⟨v,⟨d,m,_⟩,_⟩
      · exact ⟨side,b.trans e⟩
      · rw [none] at m; exact (Finset.notMem_empty d m).elim
  · rintro ⟨side,e⟩
    refine ⟨⟨Function.update S.Γ c none,S.cuts.erase c,S.X.literal h side⟩,
      .single ⟨c,by rw [n]; exact Finset.mem_singleton_self c,
        .literal x s side h rfl rfl (.refl _)⟩,?_,e⟩
    change S.cuts.erase c = ∅
    rw [n]; simp

/-- Collecting first leaves the results of the hub. -/
theorem literal_early (n : S.cuts = {c}) (h : S.Γ c = some (conj (lit x s) (lit x (!s)))) :
    Early S Z ↔ ∃ side, ((S.X.keep S.X.hub).literal h side).core.Iso (ofAnnals Z) := by
  constructor
  · rintro ⟨t,r,⟨stop,l⟩,e⟩
    have inv : (∃ K, S.X.hub ⊆ K ∧ ∃ Y : Linking S.Γ, (S.X.keep K).Iso Y ∧
        t = ⟨S.Γ,S.cuts,Y⟩) ∨
        (t.cuts = ∅ ∧ ∃ side, ((S.X.keep S.X.hub).literal h side).core.Iso t.X.core) := by
      clear stop l e
      induction r with
      | refl => exact .inl ⟨_,Set.subset_univ _,S.X,keep_univ _,rfl⟩
      | tail _ st ih =>
        rcases ih with ⟨K,k,Y,e,rfl⟩|⟨m,side,e⟩
        · rcases st with ⟨out,cuts,a,g,i⟩|⟨l,d,m,st⟩
          · left
            obtain ⟨e',p,q⟩ := e
            obtain ⟨k',rfl⟩ := e'.surjective a
            let w : Match (S.X.keep K) Y := ⟨e',p⟩
            have g' : S.X.Fails K k'.val := by
              refine keep_fails.mp ((fails_renames (ρ:=id) w q (fun _ _ => rfl) _ k').mpr ?_)
              rwa [Set.image_univ,e'.surjective.range_eq]
            rename_i v _
            obtain ⟨Θ,L,V⟩ := v
            cases out
            cases cuts
            refine ⟨K \ {k'.val},Collect.keeps ⟨k'.val,k'.property,g',rfl⟩ k,V,?_,rfl⟩
            refine (Iso.symm (keep_delete k')).trans (.trans ?_ i)
            exact renames_id.mp (keep_renames w q fun l => not_congr e'.injective.eq_iff.symm)
          · right
            obtain rfl : K = S.X.hub :=
              Set.Subset.antisymm (keep_lifts.mp (e.lifts.mpr l)).sub_hub k
            obtain rfl : d = c := by
              change d ∈ S.cuts at m
              rw [n] at m; exact Finset.mem_singleton.mp m
            obtain ⟨a,side,b⟩ := cut_literal (u:=⟨S.Γ,S.cuts,Y⟩) (x:=x) (s:=s) h st
            refine ⟨?_,side,(literal_congr e h side).core.trans b⟩
            rw [a]
            change S.cuts.erase d = ∅
            rw [n]; simp
        · right
          rcases st with st|⟨_,d,m',_⟩
          · exact ⟨st.2.1.trans m,side,e.trans st.core⟩
          · rw [m] at m'; exact (Finset.notMem_empty d m').elim
    rcases inv with ⟨K,_,Y,_,rfl⟩|⟨_,side,a⟩
    · change S.cuts = ∅ at stop
      rw [n] at stop
      exact (Finset.singleton_ne_empty c stop).elim
    · exact ⟨side,a.trans ((core_self l).trans e)⟩
  · rintro ⟨side,e⟩
    obtain ⟨Y,a,r⟩ := kept_run (S:=S) (collects_from (Set.subset_univ S.X.hub))
    let v : State := ⟨Function.update S.Γ c none,S.cuts.erase c,Y.literal h side⟩
    have st : Reduce ⟨S.Γ,S.cuts,Y⟩ v :=
      ⟨c,by change c ∈ S.cuts; rw [n]; exact Finset.mem_singleton_self c,
        .literal x s side h rfl rfl (.refl _)⟩
    have l : Y.Lifts Set.univ := a.lifts.mp (keep_lifts.mpr S.X.lifts_hub)
    obtain ⟨t,q,_,b,l',g⟩ := collect_run v
    refine ⟨t,((Relation.ReflTransGen.mono (p:=Eager) (fun _ _ => Or.inl) _ _ r).tail
      (.inr ⟨l,st⟩)).trans (Relation.ReflTransGen.mono (p:=Eager) (fun _ _ => Or.inl) _ _ q),
      ⟨?_,l'⟩,?_⟩
    · rw [b]
      change S.cuts.erase c = ∅
      rw [n]; simp
    · exact (Iso.symm g).trans ((Iso.symm (literal_congr a h side).core).trans e)

/-! ## On Annals proofs -/

variable {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}

/-- Z is a normal form of ⟨X ⩓ Y⟩ when every reduction starts from a hub. -/
def EliminateEarly (f : Compound.Frame Γ Δ Ω i j A) (X : Annals Γ) (Y : Annals Δ)
    (Z : Annals Ω) : Prop :=
  ∃ (c : Addr) (h : Clear Ω c), Early (start f h (ofAnnals X) (ofAnnals Y)) Z

lemma start_early {c' : Addr} {X X' : Linking Γ} {Y Y' : Linking Δ} (h : Clear Ω c)
    (h' : Clear Ω c') (x : X.Iso X') (y : Y.Iso Y') (k : Early (start f h X Y) Z) :
    Early (start f h' X' Y') Z :=
  (start_alike h h' x y).early (start_ok h) (start_ok h')
    (fun z n => shift_off (h z (by rwa [start_rest] at n))) k

theorem eliminateEarly_iff (h : Clear Ω c) :
    EliminateEarly f P Q Z ↔ Early (start f h (ofAnnals P) (ofAnnals Q)) Z :=
  ⟨fun ⟨_,h',k⟩ => start_early h' h (.refl _) (.refl _) k,fun k => ⟨c,h,k⟩⟩

theorem eliminateEarly_congr {P' : Annals Γ} {Q' : Annals Δ} {Z' : Annals Ω}
    (x : P.toData.Iso P'.toData) (y : Q.toData.Iso Q'.toData) (z : Z.toData.Iso Z'.toData) :
    EliminateEarly f P Q Z ↔ EliminateEarly f P' Q' Z' := by
  have a := ofAnnals_iso.mpr x
  have b := ofAnnals_iso.mpr y
  have e := ofAnnals_iso.mpr z
  exact ⟨fun ⟨c,h,k⟩ => ⟨c,h,(start_early h h a b k).iso e⟩,
    fun ⟨c,h,k⟩ => ⟨c,h,(start_early h h a.symm b.symm k).iso e.symm⟩⟩

lemma EliminateEarly.any (h : EliminateEarly f P Q Z) : Eliminate f P Q Z :=
  let ⟨c,k,l⟩ := h
  ⟨c,k,l.outcome⟩

theorem eliminateEarly_total (f : Compound.Frame Γ Δ Ω i j A) (h : (Image.rootsOf Ω).Finite)
    (P : Annals Γ) (Q : Annals Δ) : ∃ Z : Annals Ω, EliminateEarly f P Q Z := by
  obtain ⟨c,k⟩ := exists_clear h
  obtain ⟨Z,l⟩ := early_total (start_ok k) (start_lax (f:=f) k P Q) (start_rest k)
  exact ⟨Z,c,k,l⟩

theorem eliminateLate_total (f : Compound.Frame Γ Δ Ω i j A) (h : (Image.rootsOf Ω).Finite)
    (P : Annals Γ) (Q : Annals Δ) : ∃ Z : Annals Ω, EliminateLate f P Q Z := by
  obtain ⟨c,k⟩ := exists_clear h
  obtain ⟨Z,l⟩ := late_total (start_ok k) (start_lax (f:=f) k P Q) (start_rest k)
  exact ⟨Z,c,k,l⟩

/-- At a literal cut, collecting only at the end leaves two results. -/
theorem eliminateLate_literal (f : Compound.Frame Γ Δ Ω i j (lit x s)) (h : Clear Ω c) :
    EliminateLate f P Q Z ↔
      ((ofAnnals P).reduct (ofAnnals Q) (frame_facing f)).core.Iso (ofAnnals Z) ∨
        ((ofAnnals Q).reduct (ofAnnals P) (frame_facing f).swap).core.Iso (ofAnnals Z) := by
  rw [eliminateLate_iff h,literal_late (S:=start f h (ofAnnals P) (ofAnnals Q)) rfl
    (cut_at (Ω:=Ω) (c:=c) (A:=lit x s))]
  have same (z) (n : Function.update (cutTarget Ω c (lit x s)) c none z ≠ none) :
      Ω z = Function.update (cutTarget Ω c (lit x s)) c none z := by
    by_cases k : z = c
    · subst k; simp at n
    · rw [Function.update_of_ne k,cut_off k]
  have one := (literal_first (X:=ofAnnals P) (Y:=ofAnnals Q) f h).core_over same
  have two := (literal_second (X:=ofAnnals P) (Y:=ofAnnals Q) f h).core_over same
  constructor
  · rintro ⟨_|_,k⟩
    · exact .inl ((Iso.symm one).trans k)
    · exact .inr ((Iso.symm two).trans k)
  · rintro (k|k)
    · exact ⟨false,one.trans k⟩
    · exact ⟨true,two.trans k⟩

/-- At a literal cut, collecting first leaves the two results of the hub. -/
theorem eliminateEarly_literal (f : Compound.Frame Γ Δ Ω i j (lit x s)) (h : Clear Ω c) :
    EliminateEarly f P Q Z ↔
      let K := ((ofAnnals P).encode (ofAnnals Q) f h).hub
      (((ofAnnals P).keep (Sum.inl ⁻¹' K)).reduct ((ofAnnals Q).keep (Sum.inr ⁻¹' K))
          (frame_facing f)).core.Iso (ofAnnals Z) ∨
        (((ofAnnals Q).keep (Sum.inr ⁻¹' K)).reduct ((ofAnnals P).keep (Sum.inl ⁻¹' K))
          (frame_facing f).swap).core.Iso (ofAnnals Z) := by
  rw [eliminateEarly_iff h,literal_early (S:=start f h (ofAnnals P) (ofAnnals Q)) rfl
    (cut_at (Ω:=Ω) (c:=c) (A:=lit x s))]
  have e := encode_keep (X:=ofAnnals P) (Y:=ofAnnals Q) f h
    ((ofAnnals P).encode (ofAnnals Q) f h).hub
  have same (z) (n : Function.update (cutTarget Ω c (lit x s)) c none z ≠ none) :
      Ω z = Function.update (cutTarget Ω c (lit x s)) c none z := by
    by_cases k : z = c
    · subst k; simp at n
    · rw [Function.update_of_ne k,cut_off k]
  have one := ((literal_congr e cut_at false).trans (literal_first f h)).core_over same
  have two := ((literal_congr e cut_at true).trans (literal_second f h)).core_over same
  constructor
  · rintro ⟨_|_,k⟩
    · exact .inl ((Iso.symm one).trans k)
    · exact .inr ((Iso.symm two).trans k)
  · rintro (k|k)
    · exact ⟨false,one.trans k⟩
    · exact ⟨true,two.trans k⟩

end PWS.LKStar.Hughes
