import ProofsWithoutSyntax.LKStarHughesEncode
import ProofsWithoutSyntax.LKStarHughesCopies

/-!
# The two results of a literal cut

On ⟨X ⩓ Y⟩ the result f1[f2] consists of Y inserted into X, one copy of the
couples of X that avoid the cut for every hit, and the couples of Y that
avoid it. The other result exchanges X and Y.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals)
open Perm (Addr ASeq)

variable {Γ Δ Ω Θ : ASeq} {A : Formula} {c i j : Addr} {x : ℕ} {s : Bool} {l : Loc} {κ : Type}

lemma frame_facing (f : Compound.Frame Γ Δ Ω i j (lit x s)) : Facing Γ Δ Ω i j x s :=
  ⟨f.first,f.second,f.left,f.right⟩

lemma Facing.swap (f : Facing Γ Δ Ω i j x s) : Facing Δ Γ Ω j i x (!s) :=
  ⟨f.second,by rw [Bool.not_not]; exact f.first,f.right,f.left⟩

lemma strip_root (c : Addr) (l : Loc) : (strip c l).1 = l.1 := by
  by_cases e : l.1 = c <;> simp [strip,e]

lemma strip_off (e : l.1 ≠ c) : strip c l = l := by simp [strip,e]

namespace Linking

variable {X X' : Linking Γ} {Y Y' : Linking Δ}

/-! ## The projections of the encoding -/

/-- f1 is X with the couples of Y that avoid the cut formula. -/
def firstHalf (X : Linking Γ) (Y : Linking Δ) (f : Compound.Frame Γ Δ Ω i j A)
    (h : Clear Ω c) : Halves ((X.encode Y f h).project cut_at false) c X i (Y.rest j f.right) where
  e :=
    { toFun := fun k => match k with
        | .inl k => ⟨.inl k,fun b => by
            rintro ⟨e,p,q⟩
            have o := ((plant_first f h).plant_root (X.leaf (k,b))).mp e
            change (plant i c false (X.loc (k,b))).2 = true :: p at q
            simp [plant,o] at q⟩
        | .inr k => ⟨.inr k.val,fun b e =>
            k.property b (((plant_second f h).plant_root (Y.leaf (k.val,b))).mp e.1)⟩
      invFun := fun k => match k with
        | ⟨.inl k,_⟩ => .inl k
        | ⟨.inr k,m⟩ => .inr ⟨k,fun b e => m b (by
            change Under c true (plant j c true (Y.loc (k,b)))
            exact ⟨by simp [plant,e],_,by simp [plant,e]; rfl⟩)⟩
      left_inv := by rintro (k|k) <;> rfl
      right_inv := by rintro ⟨k|k,m⟩ <;> rfl }
  left := fun _ _ => Iff.rfl
  right := fun _ _ => Iff.rfl
  cross := fun _ v e => v.1.property v.2 e.2
  port := fun u => by
    change (strip c (plant i c false (X.loc u))).1 = c ↔ _
    rw [strip_root]
    exact (plant_first f h).plant_root (X.leaf u)
  over := fun u n => by
    change strip c (plant i c false (X.loc u)) = _
    rw [plant_off n]
    exact strip_off ((plant_first f h).off n (X.leaf u).live)
  free := fun u => by
    change (strip c (plant j c true (Y.loc (u.1.val,u.2)))).1 ≠ c
    rw [strip_root]
    exact mt ((plant_second f h).plant_root (Y.leaf _)).mp (u.1.property u.2)
  keeps := fun u => by
    change strip c (plant j c true (Y.loc (u.1.val,u.2))) = Y.loc (u.1.val,u.2)
    rw [plant_off (u.1.property u.2)]
    exact strip_off ((plant_second f h).off (u.1.property u.2) (Y.leaf _).live)

/-- f2 is Y with the couples of X that avoid the cut formula. -/
def secondHalf (X : Linking Γ) (Y : Linking Δ) (f : Compound.Frame Γ Δ Ω i j A)
    (h : Clear Ω c) : Halves ((X.encode Y f h).project cut_at true) c Y j (X.rest i f.left) where
  e :=
    { toFun := fun k => match k with
        | .inl k => ⟨.inr k,fun b => by
            rintro ⟨e,p,q⟩
            have o := ((plant_second f h).plant_root (Y.leaf (k,b))).mp e
            change (plant j c true (Y.loc (k,b))).2 = false :: p at q
            simp [plant,o] at q⟩
        | .inr k => ⟨.inl k.val,fun b e =>
            k.property b (((plant_first f h).plant_root (X.leaf (k.val,b))).mp e.1)⟩
      invFun := fun k => match k with
        | ⟨.inr k,_⟩ => .inl k
        | ⟨.inl k,m⟩ => .inr ⟨k,fun b e => m b (by
            change Under c false (plant i c false (X.loc (k,b)))
            exact ⟨by simp [plant,e],_,by simp [plant,e]; rfl⟩)⟩
      left_inv := by rintro (k|k) <;> rfl
      right_inv := by rintro ⟨k|k,m⟩ <;> rfl }
  left := fun _ _ => Iff.rfl
  right := fun _ _ => Iff.rfl
  cross := fun _ v e => v.1.property v.2 e.1
  port := fun u => by
    change (strip c (plant j c true (Y.loc u))).1 = c ↔ _
    rw [strip_root]
    exact (plant_second f h).plant_root (Y.leaf u)
  over := fun u n => by
    change strip c (plant j c true (Y.loc u)) = _
    rw [plant_off n]
    exact strip_off ((plant_second f h).off n (Y.leaf u).live)
  free := fun u => by
    change (strip c (plant i c false (X.loc (u.1.val,u.2)))).1 ≠ c
    rw [strip_root]
    exact mt ((plant_first f h).plant_root (X.leaf _)).mp (u.1.property u.2)
  keeps := fun u => by
    change strip c (plant i c false (X.loc (u.1.val,u.2))) = X.loc (u.1.val,u.2)
    rw [plant_off (u.1.property u.2)]
    exact strip_off ((plant_first f h).off (u.1.property u.2) (X.leaf _).live)

/-! ## The reduct of two couplings -/

/-- Insert Y into X, copy the couples of X that avoid the cut once per hit,
and keep the couples of Y that avoid it. -/
def reduct (X : Linking Γ) (Y : Linking Δ) (f : Facing Γ Δ Ω i j x s) : Linking Ω :=
  (X.insert Y f).mix ((copies (X.hits i s) (X.rest i f.left)).mix (Y.rest j f.right))

/-- f1[f2] on the encoding. -/
theorem literal_first (f : Compound.Frame Γ Δ Ω i j (lit x s)) (h : Clear Ω c) :
    ((X.encode Y f h).literal cut_at false).Iso (X.reduct Y (frame_facing f)) :=
  insert_halves (firstHalf X Y f h) (secondHalf X Y f h) facing_first (frame_facing f)

/-- f2[f1] on the encoding. -/
theorem literal_second (f : Compound.Frame Γ Δ Ω i j (lit x s)) (h : Clear Ω c) :
    ((X.encode Y f h).literal cut_at true).Iso (Y.reduct X (frame_facing f).swap) :=
  insert_halves (secondHalf X Y f h) (firstHalf X Y f h) facing_second (frame_facing f).swap

/-- The hub of a reduct. -/
theorem reduct_core (f : Facing Γ Δ Ω i j x s) : (X.reduct Y f).core.Iso
    ((X.insert Y f).core.mix ((copies (X.hits i s) (X.rest i f.left).core).mix
      (Y.rest j f.right).core)) :=
  (mix_core _ _).trans (mix_congr (.refl _) ((mix_core _ _).trans
    (mix_congr (copies_core _) (.refl _))))

theorem insert_lifts (f : Facing Γ Δ Ω i j x s) (a : X.Lifts Set.univ) (b : Y.Lifts Set.univ)
    (live : (X.hits i s).Nonempty → Y.Reaches Set.univ j) : (X.insert Y f).Lifts Set.univ := by
  have k := blend_lifts (f.graft X) (X.hits_complete f.first) a b fun k _ m => live ⟨k,m⟩
  have e : blend (Y:=Y) (X.hits i s) Set.univ Set.univ = Set.univ := by
    ext (w|w)
    · exact iff_of_true trivial trivial
    · exact iff_of_true ⟨trivial,trivial⟩ trivial
  rw [e] at k
  exact k

/-! ## Deleting couples before the reduction -/

lemma keep_univ (X : Linking Γ) : (X.keep Set.univ).Iso X :=
  ⟨⟨Subtype.val,fun k => ⟨k,trivial⟩,fun _ => rfl,fun _ => rfl⟩,fun _ _ => Iff.rfl,fun _ => rfl⟩

lemma keep_fails {K : Set X.ι} {k : K} : (X.keep K).Fails Set.univ k ↔ X.Fails K k.val := by
  constructor
  · rintro ⟨b,y,a,g⟩
    exact ⟨b,y,a,fun v m e => g (⟨v.1,m⟩,v.2) trivial e⟩
  · rintro ⟨b,y,a,g⟩
    exact ⟨b,y,a,fun v _ e => g (v.1.val,v.2) v.1.property e⟩

lemma keep_delete {K : Set X.ι} (k : K) :
    ((X.keep K).keep {k}ᶜ).Iso (X.keep (K \ {k.val})) :=
  ⟨⟨fun a => ⟨a.val.val,a.val.property,fun e => a.property (Subtype.ext e)⟩,
    fun a => ⟨⟨a.val,a.property.1⟩,fun e => a.property.2 (congrArg Subtype.val e)⟩,
    fun _ => rfl,fun _ => rfl⟩,fun _ _ => Iff.rfl,fun _ => rfl⟩

/-- Deleting couples of the encoding deletes couples of the inputs. -/
theorem encode_keep (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (K : Set (X.ι ⊕ Y.ι)) :
    (keep (X.encode Y f h) K).Iso
      ((X.keep (Sum.inl ⁻¹' K)).encode (Y.keep (Sum.inr ⁻¹' K)) f h) := by
  refine ⟨⟨fun k => match k with
      | ⟨.inl k,m⟩ => .inl ⟨k,m⟩
      | ⟨.inr k,m⟩ => .inr ⟨k,m⟩,
    fun k => match k with
      | .inl k => ⟨.inl k.val,k.property⟩
      | .inr k => ⟨.inr k.val,k.property⟩,?_,?_⟩,?_,?_⟩
  · rintro ⟨k|k,m⟩ <;> rfl
  · rintro (k|k) <;> rfl
  · rintro ⟨⟨k|k,m⟩,a⟩ ⟨⟨l|l,n⟩,b⟩ <;> exact Iff.rfl
  · rintro ⟨⟨k|k,m⟩,a⟩ <;> rfl

/-- The hub is the same over two targets that agree on the roots in use. -/
theorem Iso.core_over {F : Linking Θ} (e : X.Iso F) (h : ∀ z, Γ z ≠ none → Θ z = Γ z) :
    X.core.Iso F.core := renames_id.mp (core_renames (renames_id.mpr e) h)

theorem literal_congr {F : Linking Γ} (e : X.Iso F)
    (h : Γ c = some (conj (lit x s) (lit x (!s)))) (side : Bool) :
    (X.literal h side).Iso (F.literal h side) :=
  renames_id.mp (literal_renames (renames_id.mpr e) h h only_id side)

theorem reduct_congr (e : X.Iso X') (g : Y.Iso Y') (f : Facing Γ Δ Ω i j x s) :
    (X.reduct Y f).Iso (X'.reduct Y' f) := by
  obtain ⟨m,d⟩ := renames_id.mpr e
  refine mix_congr (insert_congr e g f) (mix_congr ?_ (rest_congr g _))
  refine copies_congr (m.e.subtypeEquiv fun k => ?_) (rest_congr e _)
  change _ ↔ (X'.loc (m.tok (k,s))).1 = i
  rw [d]; rfl

end Linking

open Linking

/-! ## Every normal form of a literal cut -/

variable {S t u : State} {Z : Annals Ω}

lemma cut_literal (h : u.Γ c = some (conj (lit x s) (lit x (!s)))) (r : Cut u c t) :
    t.cuts = u.cuts.erase c ∧ ∃ side, (u.X.literal h side).core.Iso t.X.core := by
  obtain ⟨Θ,K,Y⟩ := t
  cases r with
  | orAnd A B g k => rw [h] at k; cases k
  | andOr A B g k => rw [h] at k; cases k
  | literal x' b side k out cuts iso =>
    have e := h.symm.trans k
    cases e
    cases out
    exact ⟨cuts,side,iso.core⟩

/-- Reachable by garbage collection from all couples. -/
abbrev Kept (X : Linking Γ) (K : Set X.ι) : Prop := Relation.ReflTransGen X.Collect Set.univ K

lemma kept_run {K : Set S.X.ι} (h : Kept S.X K) :
    ∃ Y : Linking S.Γ, (S.X.keep K).Iso Y ∧ Relation.ReflTransGen Collects S ⟨S.Γ,S.cuts,Y⟩ := by
  induction h with
  | refl => exact ⟨S.X,keep_univ _,.refl⟩
  | @tail K J _ st ih =>
    obtain ⟨Y,e,r⟩ := ih
    obtain ⟨k,m,g,rfl⟩ := st
    obtain ⟨e',a,b⟩ := e
    let k' : K := ⟨k,m⟩
    let w : Match (S.X.keep K) Y := ⟨e',a⟩
    refine ⟨Y.keep {e' k'}ᶜ,?_,r.tail ⟨rfl,rfl,e' k',?_,.refl _⟩⟩
    · refine (Iso.symm (keep_delete k')).trans (renames_id.mp (keep_renames w b fun l => ?_))
      exact not_congr e'.injective.eq_iff.symm
    · have := (fails_renames (ρ:=id) w b (fun _ _ => rfl) Set.univ k').mp (keep_fails.mpr g)
      rwa [Set.image_univ,e'.surjective.range_eq] at this

/-- The normal forms of one literal cut: collect some garbage, take one of the
two results and then its hub. -/
theorem literal_outcomes (n : S.cuts = {c}) (h : S.Γ c = some (conj (lit x s) (lit x (!s)))) :
    Outcome S Z ↔ ∃ K, Kept S.X K ∧
      ∃ side, ((S.X.keep K).literal h side).core.Iso (ofAnnals Z) := by
  constructor
  · rintro ⟨t,r,⟨stop,l⟩,e⟩
    have inv : (∃ K, Kept S.X K ∧ ∃ Y : Linking S.Γ, (S.X.keep K).Iso Y ∧ t = ⟨S.Γ,S.cuts,Y⟩) ∨
        (t.cuts = ∅ ∧ ∃ K, Kept S.X K ∧
          ∃ side, ((S.X.keep K).literal h side).core.Iso t.X.core) := by
      clear stop l e
      induction r with
      | refl => exact .inl ⟨_,.refl,S.X,keep_univ _,rfl⟩
      | tail _ st ih =>
        rcases ih with ⟨K,k,Y,e,rfl⟩|⟨m,K,k,side,e⟩
        · rcases st with ⟨d,m,st⟩|⟨out,cuts,a,g,i⟩
          · right
            obtain rfl : d = c := by
              change d ∈ S.cuts at m
              rw [n] at m; exact Finset.mem_singleton.mp m
            obtain ⟨a,side,b⟩ := cut_literal (u:=⟨S.Γ,S.cuts,Y⟩) (x:=x) (s:=s) h st
            refine ⟨?_,K,k,side,(literal_congr e h side).core.trans b⟩
            rw [a]
            change S.cuts.erase d = ∅
            rw [n]; simp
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
            refine ⟨_,k.tail ⟨k'.val,k'.property,g',rfl⟩,V,?_,rfl⟩
            refine (Iso.symm (keep_delete k')).trans (.trans ?_ i)
            exact renames_id.mp (keep_renames w q fun l => not_congr e'.injective.eq_iff.symm)
        · right
          rcases st with ⟨d,m',_⟩|st
          · rw [m] at m'; exact (Finset.notMem_empty d m').elim
          · exact ⟨st.2.1.trans m,K,k,side,e.trans st.core⟩
    rcases inv with ⟨K,_,Y,_,rfl⟩|⟨_,K,k,side,a⟩
    · change S.cuts = ∅ at stop
      rw [n] at stop
      exact (Finset.singleton_ne_empty c stop).elim
    · exact ⟨K,k,side,a.trans ((core_self l).trans e)⟩
  · rintro ⟨K,k,side,e⟩
    obtain ⟨Y,a,r⟩ := kept_run k
    let v : State := ⟨Function.update S.Γ c none,S.cuts.erase c,Y.literal h side⟩
    have st : Reduce ⟨S.Γ,S.cuts,Y⟩ v :=
      ⟨c,by change c ∈ S.cuts; rw [n]; exact Finset.mem_singleton_self c,
        .literal x s side h rfl rfl (.refl _)⟩
    obtain ⟨t,q,_,b,l,g⟩ := collect_run v
    refine ⟨t,((Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inr) _ _ r).tail
      (.inl st)).trans (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inr) _ _ q),
      ⟨?_,l⟩,?_⟩
    · rw [b]
      change S.cuts.erase c = ∅
      rw [n]; simp
    · exact (Iso.symm g).trans ((Iso.symm (literal_congr a h side).core).trans e)

variable {P : Annals Γ} {Q : Annals Δ}

/-- The normal forms of ⟨X ⩓ Y⟩ at a literal cut, on the two inputs. -/
theorem eliminate_literal (f : Compound.Frame Γ Δ Ω i j (lit x s)) (h : Clear Ω c) :
    Eliminate f P Q Z ↔ ∃ K, Kept ((ofAnnals P).encode (ofAnnals Q) f h) K ∧
      ((((ofAnnals P).keep (Sum.inl ⁻¹' K)).reduct ((ofAnnals Q).keep (Sum.inr ⁻¹' K))
          (frame_facing f)).core.Iso (ofAnnals Z) ∨
        (((ofAnnals Q).keep (Sum.inr ⁻¹' K)).reduct ((ofAnnals P).keep (Sum.inl ⁻¹' K))
          (frame_facing f).swap).core.Iso (ofAnnals Z)) := by
  rw [eliminate_iff h,literal_outcomes (S:=start f h (ofAnnals P) (ofAnnals Q)) rfl
    (cut_at (Ω:=Ω) (c:=c) (A:=lit x s))]
  have e (K) := encode_keep (X:=ofAnnals P) (Y:=ofAnnals Q) f h K
  have same (z) (n : Function.update (cutTarget Ω c (lit x s)) c none z ≠ none) :
      Ω z = Function.update (cutTarget Ω c (lit x s)) c none z := by
    by_cases k : z = c
    · subst k; simp at n
    · rw [Function.update_of_ne k,cut_off k]
  have one (K) := ((literal_congr (e K) cut_at false).trans (literal_first f h)).core_over same
  have two (K) := ((literal_congr (e K) cut_at true).trans (literal_second f h)).core_over same
  refine exists_congr fun K => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_|_,k⟩
    · exact .inl ((Iso.symm (one K)).trans k)
    · exact .inr ((Iso.symm (two K)).trans k)
  · rintro (k|k)
    · exact ⟨false,(one K).trans k⟩
    · exact ⟨true,(two K).trans k⟩

end PWS.LKStar.Hughes
