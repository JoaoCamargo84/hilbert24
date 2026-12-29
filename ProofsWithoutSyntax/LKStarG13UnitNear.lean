import ProofsWithoutSyntax.LKStarG13RawDown
import ProofsWithoutSyntax.LKStarG13Near

/-! # G13 B1: no finite family of near schemas presents, with units

`Schema.Near` is defined as in `LKStarG13Near`. In the family of twelve schemas exactly the two
exchanges are not near. The restriction of a near schema to sequents without constants is near
(`restrict_near`), so `near_incomplete` follows from the calculus without units. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Syn

/-- The addresses in a clause. -/
def Clause.ends : Clause → List ATm
  | .cone a b | .point a b => [a,b]

/-- The address variables at the rules of a frame. -/
def Frame.vars : Frame → List ℕ
  | .hole .. | .star => []
  | .one a => [a.var]
  | .ax a b _ => [a.var,b.var]
  | .un _ a t | .wk a _ t | .mark a t => a.var :: t.vars
  | .and a t u => a.var :: (t.vars ++ u.vars)
  | .mix t u => t.vars ++ u.vars

/-- The variable occurs at a rule or at an explicit occurrence of the left frame. -/
def Schema.Seen (S : Schema) (i : ℕ) : Prop :=
  i ∈ S.lhs.vars ∨ ∃ j ∈ S.lhs.uses, ∃ e ∈ (S.holes j).explicit, e.1.var = i

/-- The clauses move only addresses at a fixed distance from the redex. -/
structure Schema.Near (S : Schema) : Prop where
  flat : ∀ a b, Cond.above a b ∉ S.conds
  seen : ∀ h ∈ S.lhs.holes ++ S.rhs.holes, ∀ c ∈ h.2, ∀ a ∈ c.ends, S.Seen a.var

/-- The two exchanges are not near: they have conditions `above`, and the exchanged addresses have
variables that occur nowhere in the left frame. -/
theorem exch_not_near : (¬ r_exchT.Near ∧ ¬ r_exchT.Seen 1 ∧ ¬ r_exchT.Seen 2) ∧
    ¬ r_exchF.Near ∧ ¬ r_exchF.Seen 1 ∧ ¬ r_exchF.Seen 2 := by
  refine ⟨⟨fun h => h.flat _ _ (.head _),?_,?_⟩,fun h => h.flat _ _ (.head _),?_,?_⟩ <;>
    (rintro (h | ⟨j,-,e,m,h⟩)
     · simp [r_exchT,r_exchF,Frame.vars] at h
     · by_cases q : j = 2 <;> simp_all [r_exchT,r_exchF,withOcc])

/-- The other schemas of `rawFamily` are near. -/
theorem others_near (β : Bool) : ((r_delT β).Near ∧ (r_delF β).Near ∧ r_unitL.Near ∧
    r_unitR.Near) ∧ r_oneT.Near ∧ r_oneF.Near ∧ r_wipeT.Near ∧ r_wipeF.Near := by
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    simp [r_delT,r_delF,r_unitL,r_unitR,r_oneT,r_oneF,r_wipeT,r_wipeF,Frame.holes]

end PWS.LKStar.Units.Structural.Syn

namespace PWS.LKStar.Units.Structural.G13.RawDown

open PWS.LKStar.Units.Structural.G13.Down (dnA dnT dnR dnC dnK dnF dnE dnH restrict restrict_eq
  dn_holes dn_uses)
open PWS.LKStar.Units.Structural.Syn (Clause Cond Frame Schema SchemaPresents)
open scoped PWS.LKStar.Units.Structural.Weak.Full

lemma dn_vars : ∀ {F : Frame} {L : LKStar.Syn.Frame}, dnF F = some L → L.vars = F.vars
  | .hole i σ, L, h => by cases h; rfl
  | .one _, L, h => by cases h
  | .ax .., L, h => by cases h; rfl
  | .star, L, h => by cases h; rfl
  | .un r a t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.vars,Frame.vars,dn_vars k,dnA]
  | .wk a A t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.vars,Frame.vars,dn_vars k,dnA]
  | .mark a t, L, h => by
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.vars,Frame.vars,dn_vars k,dnA]
  | .and a t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.vars,Frame.vars,dn_vars j,dn_vars k,dnA]
  | .mix t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [LKStar.Syn.Frame.vars,Frame.vars,dn_vars j,dn_vars k]

/-- The restriction of a near schema is near. -/
theorem restrict_near {S : Schema} {T : LKStar.Syn.Schema} (h : restrict S = some T)
    (n : S.Near) : T.Near := by
  obtain ⟨free,a,b,cc,e⟩ := restrict_eq h
  refine ⟨fun x y m => ?_,fun g m c mc z mz => ?_⟩
  · rw [cc] at m
    obtain ⟨c,k,o⟩ := List.mem_map.mp m
    cases c with
    | ne => cases o
    | above x' y' => exact n.flat _ _ k
  · obtain ⟨g',m',rfl⟩ : ∃ g' ∈ S.lhs.holes ++ S.rhs.holes, (g'.1,g'.2.map dnC) = g := by
      rw [dn_holes a,dn_holes b,← List.map_append] at m
      exact List.mem_map.mp m
    obtain ⟨c',mc',rfl⟩ := List.mem_map.mp mc
    obtain ⟨z',mz',rfl⟩ : ∃ z' ∈ c'.ends, dnA z' = z := by
      cases c' <;> simp_all [dnC,LKStar.Syn.Clause.ends,Clause.ends,eq_comm]
    rcases n.seen g' m' c' mc' z' mz' with k | ⟨j,mj,o,mo,k⟩
    · exact .inl (by rw [dn_vars a]; exact k)
    · obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp (free j mj o mo)
      refine .inr ⟨j,by rwa [dn_uses a],(dnA o.1,A),?_,k⟩
      rw [e]
      exact List.mem_filterMap.mpr ⟨o,mo,by simp [dnE,hA]⟩

/-- **B1 with units.** No finite list of sound near schemas presents, with or without Mix. -/
theorem near_incomplete (mf : Bool) {𝓜 : List Schema}
    (h : ∀ S ∈ 𝓜, S.Raw ∧ S.RawSound ∧ S.Near) : ¬ SchemaPresents mf 𝓜 := by
  intro P
  refine LKStar.Syn.near_incomplete mf (𝓜 := 𝓜.filterMap restrict) (fun T m => ?_)
    (presents_down (fun S m => ⟨(h S m).1,(h S m).2.1⟩) P)
  obtain ⟨S,mS,e⟩ := List.mem_filterMap.mp m
  exact ⟨restrict_raw e (h S mS).1,restrict_rawSound e (h S mS).2.1,restrict_near e (h S mS).2.2⟩

end PWS.LKStar.Units.Structural.G13.RawDown
