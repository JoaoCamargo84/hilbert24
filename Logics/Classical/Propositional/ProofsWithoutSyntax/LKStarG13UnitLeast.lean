import ProofsWithoutSyntax.LKStarG13UnitBackRule
import ProofsWithoutSyntax.LKStarG13UnitBound

/-! # G13 A1, settings L3 and L4: the least number of schemes is 22

Let `⊤` be contractible. For equal combinatorial proofs with units the translations without units are
equal too (`away_hub`). The families of L1 and L2 connect them. `path_back` returns the path. So `trimT`
and `tinyT` present equality, and with the bounds of `LKStarG13UnitBound` 22 is the least number in
both settings. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Fam

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [pol : Policy]

open PWS.LKStar.Units PWS.LKStar.Units.Formula PWS.LKStar.Units.Structural
  PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Weak.Marked hiding Frame Route Walk
open PWS.LKStar.Units.Structural.Syn hiding Frame
open PWS.LKStar.Units.Structural.Syn.Top
open PWS.LKStar.Units.Structural.G13.Away
open PWS.LKStar.Syn.Need (Nm sch)

/-- The names of the 21 schemes of L2. -/
def tinyNames : List Nm := [.drop,.o2b,.ww,.wun_or2,.wun_ctr,.wandL,.wandR,.o3a,.o3b,.o3d,.m2un_or2,
  .m2un_ctr,.m2side_or2,.m2side_ctr,.m2wk,.m2and,.m2andL,.m2andR,.m1R,.m1L,.flip]

theorem tiny_names : LKStar.Syn.tiny = tinyNames.map sch := rfl

lemma trim_match (wid : pol.wide = true) :
    Match LKStar.G13.Trim.names LKStar.G13.Trim.trim trimT where
  few := by
    intro n h
    simp only [LKStar.G13.Trim.names,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [used]
  names T h := by
    obtain ⟨n,k,e⟩ := List.mem_map.mp h
    exact ⟨n,k,e⟩
  fam := by
    intro n h
    simp only [LKStar.G13.Trim.names,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [usch,trimT]
  absorb _ _ _ _ := absorb_many wid
  drop h := absurd h (by simp [LKStar.G13.Trim.names])

lemma tiny_match (wid : pol.wide = true) : Match tinyNames LKStar.Syn.tiny tinyT where
  few := by
    intro n h
    simp only [tinyNames,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [used]
  names T h := by
    obtain ⟨n,k,e⟩ := List.mem_map.mp (tiny_names ▸ h)
    exact ⟨n,k,e⟩
  fam := by
    intro n h
    simp only [tinyNames,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [usch,tinyT]
  absorb h := absurd h (by simp [tinyNames])
  drop _ _ _ _ _ _ _ := drop_many wid

/-- No scheme of `tinyT` changes the number of Mixes. -/
lemma tinyT_mixes {p q : MPT} (e : Edge tinyT p q) : mMixes p = mMixes q := by
  cases e with
  | scheme k m =>
    obtain ⟨C,_,_,⟨V,θ,-,rfl,rfl,-,-,-⟩,rfl,rfl⟩ := m
    rw [(C.counts (p := Syn.Frame.fill V θ _)).1,(C.counts (p := Syn.Frame.fill V θ _)).1]
    congr 1
    revert k
    simp only [tinyT,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [s_drop,s_o2b,s_ww,s_wun_or2,s_wun_ctr,s_wandL,s_wandR,s_o3a,s_o3b,s_o3d,s_m2un_or2,
        s_m2un_ctr,s_m2side_or2,s_m2side_ctr,s_m2wk,s_m2and,s_m2andL,s_m2andR,s_m1R,s_m1L,s_flip,
        s_dropT,Syn.Frame.fill,mMixes]
  | @perm p q C m => rw [(C.counts (p := p)).1,(C.counts (p := q)).1,m.counts.1]

lemma side_one : Side ([1] : Addr) := by simp [Side]

/-- **The 22 schemes of `trimT` present equality with units.** -/
theorem trimT_presents (wid : pol.wide = true) : Presents trimT := by
  intro Γ p q hp hq
  constructor
  · intro e
    have k := (LKStar.G13.Trim.trim_presents _ _ _ (away_proves wid side_one hp)
      (away_proves wid side_one hq)).mp (away_hub wid side_one hp hq e)
    have w := path_back wid (trim_match wid) side_one (fun _ h => h.1) k
    rw [back_away p side_one,back_away q side_one] at w
    have r := path (ok := fun _ => True) trimT_mixless (fun _ _ _ => Iff.rfl) w
      ⟨⟨embed_proves.mpr hp,Free.embed_starFree _⟩,trivial⟩
    exact r.map _root_.id (fun _ h => h.1) fun h => h
  · intro k
    exact (linear_presents wid Γ p q hp hq).mpr
      (k.map _root_.id (fun _ h => h) fun m => m.mono trimT_linear)

/-- **The 22 schemes of `tinyT` present equality of Mix-free proofs with units.** -/
theorem tinyT_free_presents (wid : pol.wide = true) : FreePresents tinyT := by
  intro Γ p q hp hq mp mq
  constructor
  · intro e
    have k := (LKStar.Syn.tiny_free_presents _ _ _ (away_proves wid side_one hp)
      (away_proves wid side_one hq) ((away_mixes p _).trans mp) ((away_mixes q _).trans mq)).mp
      (away_hub wid side_one hp hq e)
    have w := path_back wid (tiny_match wid) side_one (fun _ h => h.1.1) k
    rw [back_away p side_one,back_away q side_one] at w
    exact path tinyT_mixless (fun _ _ d => by rw [tinyT_mixes d]) w
      ⟨⟨embed_proves.mpr hp,Free.embed_starFree _⟩,(mMixes_embed p).trans mp⟩
  · intro k
    exact (mixless_free_presents wid Γ p q hp hq mp mq).mpr
      (k.map _root_.id (fun _ h => h) fun m => m.mono tinyT_mixless)

/-- **A1, L3.** With `⊤` contractible and Mix, 22 of the 43 schemes are necessary and sufficient. -/
theorem linear_least (wid : pol.wide = true) : LKStar.G13.Least Presents linear 22 :=
  ⟨⟨trimT,trimT_linear,trimT_length,trimT_presents wid⟩,fun _ s h => Down.linear_bound s h⟩

/-- **A1, L4.** Without Mix, 22 of the 47 schemes are necessary and sufficient. -/
theorem mixless_least (wid : pol.wide = true) : LKStar.G13.Least FreePresents mixless 22 :=
  ⟨⟨tinyT,tinyT_mixless,tinyT_length,tinyT_free_presents wid⟩,
    fun _ s h => Down.mixless_bound s h⟩

end PWS.LKStar.Units.Structural.G13.Fam
