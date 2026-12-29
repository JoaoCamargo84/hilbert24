import ProofsWithoutSyntax.LKStarG13UnitRestrict
import ProofsWithoutSyntax.LKStarG13UnitSchemas
import ProofsWithoutSyntax.LKStarG13Schemas
import ProofsWithoutSyntax.LKStarUnitSchemesPull

/-! # G13 A4 and B1: raw schemas with units on sequents without constants

`G13.Down.restrict S` is the schema `S` without constants, or nothing when it has a constant. This
module treats the raw applications in full LK.

* `restrict_raw`, `restrict_rawSound`: the restriction of a sound raw schema is a sound raw schema.
* `raw_down`, `raw_up`: the applications of `S` between proofs without constants are the applications
  of its restriction.
* `presents_down`: a presenting family with ⊤ and ⊥ restricts to a presenting family without them.
  The fixed moves with units are among the fixed moves without them. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.RawDown

open PWS.LKStar.Units PWS.LKStar.Units.Structural
open PWS.LKStar.Units.UnitFree (formula)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.FromFree (seq rule formula_inj full full_concl full_good full_iso
  full_inj full_markFree full_readdress full_mixes full_proves seq_inj seq_live plug_back full_plug
  context context_inj proves_back gen_back)
open PWS.LKStar.Units.Structural.Weak.Full
open PWS.LKStar.Units.Structural.G13.Down (dnA dnT dnR dnC dnK dnF dnE dnH Free restrict upV dnV
  restrict_eq restrict_of dn_holes dn_uses dn_size subst_map up_term dn_term up_rule dn_rule cond_iff
  restrict_bounded)
open PWS.LKStar.Units.Structural.Syn (ATm FTm RTm Clause Cond Frame HoleSeq Schema Val subst
  RawInstance RawApplies SchemaMove SchemaPresents RawVert)

variable {F : Frame} {L : LKStar.Syn.Frame} {S : Schema} {T : LKStar.Syn.Schema}
  {p q : LKStar.Weak.Full.FPT}

/-! ## Filled frames -/

lemma dn_markFree : ∀ {F : Frame} {L : LKStar.Syn.Frame}, dnF F = some L →
    (L.MarkFree ↔ F.MarkFree)
  | .hole i σ, L, h => by cases h; rfl
  | .one _, L, h => by cases h
  | .ax .., L, h => by cases h; rfl
  | .star, L, h => by cases h; rfl
  | .un r a t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := dn_markFree k
    exact e
  | .wk a A t, L, h => by
    obtain ⟨r',-,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := dn_markFree k
    exact e
  | .mark a t, L, h => by
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Iff.rfl
  | .and a t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    exact and_congr (dn_markFree j) (dn_markFree k)
  | .mix t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    exact and_congr (dn_markFree j) (dn_markFree k)

lemma readdress_back {σ : Addr → Addr} : ∀ {t : FPT} {p : LKStar.Weak.Full.FPT},
    full p = t.readdress σ → ∃ q, t = full q ∧ p = q.readdress σ
  | .one _, p, h => by cases p <;> simp [full,FPT.readdress] at h
  | .ax a b n, p, h => by
    cases p <;> simp only [full,FPT.readdress,FPT.ax.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨.ax a b _,rfl,rfl⟩
  | .ident a b A, p, h => by
    cases p <;> simp only [full,FPT.readdress,FPT.ident.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h; exact ⟨.ident a b _,rfl,rfl⟩
  | .star, p, h => by
    cases p <;> simp only [full,FPT.readdress,reduceCtorEq] at h
    exact ⟨.star,rfl,rfl⟩
  | .un r x t, p, h => by
    cases p <;> simp only [full,FPT.readdress,FPT.un.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨q,rfl,rfl⟩ := readdress_back h
    exact ⟨.un _ x q,rfl,rfl⟩
  | .wk x A t, p, h => by
    cases p <;> simp only [full,FPT.readdress,FPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    obtain ⟨q,rfl,rfl⟩ := readdress_back h
    exact ⟨.wk x _ q,rfl,rfl⟩
  | .mark x t, p, h => by
    cases p <;> simp only [full,FPT.readdress,FPT.mark.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨q,rfl,rfl⟩ := readdress_back h
    exact ⟨.mark x q,rfl,rfl⟩
  | .mix t u, p, h => by
    cases p <;> simp only [full,FPT.readdress,FPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨a,rfl,rfl⟩ := readdress_back h.1
    obtain ⟨b,rfl,rfl⟩ := readdress_back h.2
    exact ⟨.mix a b,rfl,rfl⟩
  | .and x t u, p, h => by
    cases p <;> simp only [full,FPT.readdress,FPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h,k⟩ := h
    obtain ⟨a,rfl,rfl⟩ := readdress_back h
    obtain ⟨b,rfl,rfl⟩ := readdress_back k
    exact ⟨.and x a b,rfl,rfl⟩

lemma addr_up (V : LKStar.Syn.Val) (a : ATm) : a.at (upV V) = (dnA a).at V := rfl
lemma addr_dn (V : Val) (a : ATm) : a.at V = (dnA a).at (dnV V) := rfl

theorem up_val {V : LKStar.Syn.Val} {θ : ℕ → LKStar.Weak.Full.FPT} : ∀ {F : Frame}
    {L : LKStar.Syn.Frame}, dnF F = some L → F.val (upV V) (fun i => full (θ i)) = full (L.val V θ)
  | .hole i [], L, h => by cases h; rfl
  | .hole i (c :: l), L, h => by
    cases h
    simp only [Frame.val,Frame.toOT,OT.rawFill,LKStar.Syn.Frame.val,List.map_cons,
      LKStar.Syn.Frame.toOT,LKStar.Weak.Full.OT.rawFill,full_readdress]
    congr 1
    funext z
    exact (subst_map (V := upV V) (V' := V) rfl (c :: l) z).symm
  | .one _, L, h => by cases h
  | .ax .., L, h => by cases h; rfl
  | .star, L, h => by cases h; rfl
  | .un r a t, L, h => by
    obtain ⟨r',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    change FPT.un _ _ (t.val _ _) = .un _ _ (full (t'.val V θ))
    rw [up_rule j,up_val k]; rfl
  | .wk a A t, L, h => by
    obtain ⟨r',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    change FPT.wk _ _ (t.val _ _) = .wk _ _ (full (t'.val V θ))
    rw [up_term j,up_val k]; rfl
  | .mark a t, L, h => by
    obtain ⟨t',k,rfl⟩ := Option.map_eq_some_iff.mp h
    have e := up_val (V := V) (θ := θ) (F := t) (L := t') k
    exact e
  | .and a t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    change FPT.and _ (t.val _ _) (u.val _ _) = .and _ (full (t'.val V θ)) (full (u'.val V θ))
    rw [up_val j,up_val k]; rfl
  | .mix t u, L, h => by
    obtain ⟨t',j,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',k,rfl⟩ := Option.map_eq_some_iff.mp h
    change FPT.mix (t.val _ _) (u.val _ _) = .mix (full (t'.val V θ)) (full (u'.val V θ))
    rw [up_val j,up_val k]

/-- A filled frame without marks and constants has a frame without constants, and so do the used
holes. -/
theorem dn_val {V : Val} {φ : ℕ → FPT} : ∀ {F : Frame} {p : LKStar.Weak.Full.FPT}, F.MarkFree →
    full p = F.val V φ → ∃ L, dnF F = some L ∧ (∀ i ∈ F.uses, ∃ q, φ i = full q) ∧
      ∀ θ : ℕ → LKStar.Weak.Full.FPT, (∀ i ∈ F.uses, φ i = full (θ i)) → p = L.val (dnV V) θ
  | .hole i [], p, _, h => ⟨.hole i [],rfl,fun j m => by
      obtain rfl : j = i := by simpa [Frame.uses,Frame.holes] using m
      exact ⟨p,h.symm⟩,fun θ k => by
      exact full_inj (h.trans (k i (by simp [Frame.uses,Frame.holes])))⟩
  | .hole i (c :: l), p, _, h => by
    obtain ⟨q,e,rfl⟩ := readdress_back h
    refine ⟨_,rfl,fun j m => ?_,fun θ k => ?_⟩
    · obtain rfl : j = i := by simpa [Frame.uses,Frame.holes] using m
      exact ⟨q,e⟩
    · have a : q = θ i := full_inj (e.symm.trans (k i (by simp [Frame.uses,Frame.holes])))
      subst a
      simp only [LKStar.Syn.Frame.val,List.map_cons,LKStar.Syn.Frame.toOT,
        LKStar.Weak.Full.OT.rawFill]
      congr 1
      funext z
      exact (subst_map (V := V) (V' := dnV V) rfl (c :: l) z).symm
  | .one _, p, _, h => by cases p <;> simp [full,Frame.val,Frame.toOT,OT.rawFill] at h
  | .ax a b n, p, _, h => by
    cases p <;> simp only [full,Frame.val,Frame.toOT,OT.rawFill,FPT.ax.injEq,reduceCtorEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨_,rfl,fun _ m => (nomatch m),fun _ _ => rfl⟩
  | .star, p, _, h => by
    cases p <;> simp only [full,Frame.val,Frame.toOT,OT.rawFill,reduceCtorEq] at h
    exact ⟨_,rfl,fun _ m => (nomatch m),fun _ _ => rfl⟩
  | .un r a t, p, m, h => by
    cases p <;> simp only [full,Frame.val,Frame.toOT,OT.rawFill,FPT.un.injEq,reduceCtorEq] at h
    obtain ⟨hr,rfl,h⟩ := h
    obtain ⟨r',e,rfl⟩ := dn_rule hr.symm
    obtain ⟨L,k,u,f⟩ := dn_val (F := t) m h
    exact ⟨.un r' (dnA a) L,by simp [dnF,e,k],u,fun θ g => by rw [f θ g]; rfl⟩
  | .wk a A t, p, m, h => by
    cases p <;> simp only [full,Frame.val,Frame.toOT,OT.rawFill,FPT.wk.injEq,reduceCtorEq] at h
    obtain ⟨rfl,hA,h⟩ := h
    obtain ⟨A',e,rfl⟩ := dn_term hA.symm
    obtain ⟨L,k,u,f⟩ := dn_val (F := t) m h
    exact ⟨.wk (dnA a) A' L,by simp [dnF,e,k],u,fun θ g => by rw [f θ g]; rfl⟩
  | .mark a t, p, m, h => m.elim
  | .and a t u, p, m, h => by
    cases p <;> simp only [full,Frame.val,Frame.toOT,OT.rawFill,FPT.and.injEq,reduceCtorEq] at h
    obtain ⟨rfl,h,h'⟩ := h
    obtain ⟨L,k,v,f⟩ := dn_val (F := t) m.1 h
    obtain ⟨L',k',v',f'⟩ := dn_val (F := u) m.2 h'
    refine ⟨.and (dnA a) L L',by simp [dnF,k,k'],fun i m => ?_,fun θ g => ?_⟩
    · exact (Frame.uses_append.mp m).elim (v i) (v' i)
    · rw [f θ fun i m => g i (Frame.uses_append.mpr (.inl m)),
        f' θ fun i m => g i (Frame.uses_append.mpr (.inr m))]
      rfl
  | .mix t u, p, m, h => by
    cases p <;> simp only [full,Frame.val,Frame.toOT,OT.rawFill,FPT.mix.injEq,reduceCtorEq] at h
    obtain ⟨L,k,v,f⟩ := dn_val (F := t) m.1 h.1
    obtain ⟨L',k',v',f'⟩ := dn_val (F := u) m.2 h.2
    refine ⟨.mix L L',by simp [dnF,k,k'],fun i m => ?_,fun θ g => ?_⟩
    · exact (Frame.uses_append.mp m).elim (v i) (v' i)
    · rw [f θ fun i m => g i (Frame.uses_append.mpr (.inl m)),
        f' θ fun i m => g i (Frame.uses_append.mpr (.inr m))]
      rfl

/-! ## Sequents of holes -/

lemma fits_up {V : LKStar.Syn.Val} {H : HoleSeq} {Γ : LKStar.Perm.ASeq}
    (free : ∀ e ∈ H.explicit, (dnT e.2).isSome) (k : (dnH H).Fits V Γ) :
    H.Fits (upV V) (seq Γ) := by
  refine ⟨fun e n => ?_,fun c z n => ?_⟩
  · obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp (free e n)
    have w := k.1 (dnA e.1,A) (List.mem_filterMap.mpr ⟨e,n,by simp [dnE,hA]⟩)
    change (Γ (e.1.at (upV V))).map formula = _
    rw [up_term hA]
    exact congrArg (Option.map formula) w
  · obtain ⟨e',n',rfl⟩ := k.2 c z (seq_live.mp n)
    obtain ⟨e,n₁,o⟩ := List.mem_filterMap.mp n'
    obtain ⟨A,hA,rfl⟩ := Option.map_eq_some_iff.mp o
    exact ⟨e,n₁,rfl⟩

lemma fits_dn {V : Val} {H : HoleSeq} {Γ : LKStar.Perm.ASeq} (g : H.Fits V (seq Γ)) :
    (∀ e ∈ H.explicit, (dnT e.2).isSome) ∧ (dnH H).Fits (dnV V) Γ := by
  have free : ∀ e ∈ H.explicit, (dnT e.2).isSome := by
    intro e n
    obtain ⟨A,-,o⟩ := Option.map_eq_some_iff.mp (g.1 e n)
    obtain ⟨B,hB,-⟩ := dn_term o.symm
    rw [hB]; rfl
  refine ⟨free,fun e n => ?_,fun c z n => ?_⟩
  · obtain ⟨e,n₁,o⟩ := List.mem_filterMap.mp n
    obtain ⟨A,hA,rfl⟩ := Option.map_eq_some_iff.mp o
    obtain ⟨B,hB,o⟩ := Option.map_eq_some_iff.mp (g.1 e n₁)
    obtain ⟨A',hA',rfl⟩ := dn_term o.symm
    rw [hA] at hA'; cases hA'
    exact hB
  · obtain ⟨e,n₁,rfl⟩ := g.2 c z (seq_live.mpr n)
    obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp (free e n₁)
    exact ⟨(dnA e.1,A),List.mem_filterMap.mpr ⟨e,n₁,by simp [dnE,hA]⟩,rfl⟩

/-! ## The conditions on schemas -/

lemma conds_up {V : LKStar.Syn.Val} (h : restrict S = some T) (u : ∀ c ∈ T.conds, c.Holds V) :
    ∀ c ∈ S.conds, c.Holds (upV V) := by
  obtain ⟨-,-,-,cc,-⟩ := restrict_eq h
  intro c m
  exact (cond_iff (V := upV V) (V' := V) rfl c).mp (u _ (by rw [cc]; exact List.mem_map_of_mem m))

theorem restrict_raw (h : restrict S = some T) (r : S.Raw) : T.Raw := by
  obtain ⟨-,a,b,-,e⟩ := restrict_eq h
  refine ⟨by rw [dn_uses a]; exact r.nodup,fun g m => ?_,by rw [dn_uses a,dn_uses b]; exact r.uses,
    ?_,⟨(dn_markFree a).mpr r.markFree.1,(dn_markFree b).mpr r.markFree.2⟩,fun V k g m => ?_⟩
  · rw [dn_holes a] at m
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp m
    simp [r.place g k]
  · rw [dn_uses a,dn_uses b,e]; exact r.keep
  · rw [dn_holes b] at m
    obtain ⟨g,n,rfl⟩ := List.mem_map.mp m
    have i := r.injective (upV V) (conds_up h k) g n
    rwa [show LKStar.Syn.subst V (g.2.map dnC) = subst (upV V) g.2 from
      funext fun z => subst_map (V := upV V) (V' := V) rfl g.2 z]

theorem instance_up {V : LKStar.Syn.Val} {θ : ℕ → LKStar.Weak.Full.FPT} (h : restrict S = some T)
    (I : LKStar.G12.RawInstance T V θ) : RawInstance S (upV V) fun i => full (θ i) := by
  obtain ⟨free,a,b,-,e⟩ := restrict_eq h
  refine ⟨conds_up h I.conds,fun i m => ?_,?_,?_,?_⟩
  · have k := I.fits i (by rwa [dn_uses a])
    rw [e] at k
    exact ⟨full_markFree.mpr k.1,by rw [full_concl]; exact fits_up (free i m) k.2⟩
  · rw [up_val a]; exact full_good.mpr I.left
  · rw [up_val b]; exact full_good.mpr I.right
  · rw [up_val a,up_val b,full_concl,full_concl]; exact congrArg seq I.concl

theorem restrict_rawSound (h : restrict S = some T) (s : S.RawSound) : T.RawSound := by
  intro V θ u f ga gb c
  obtain ⟨-,a,b,-,-⟩ := restrict_eq h
  have I := instance_up h ⟨u,f,ga,gb,c⟩
  have k := s _ _ I.conds I.fits I.left I.right I.concl
  change Iso (S.lhs.val _ _) (S.rhs.val _ _) at k
  rw [up_val a,up_val b] at k
  exact full_iso.mp k

/-- An application of the restriction is an application of the schema. -/
theorem raw_up (h : restrict S = some T) (m : LKStar.G12.RawApplies T p q) :
    RawApplies S (full p) (full q) := by
  obtain ⟨-,a,b,-,-⟩ := restrict_eq h
  obtain ⟨V,θ,C,I,rfl,rfl,gp,gq⟩ := m
  refine ⟨_,_,context C,instance_up h I,?_,?_,full_good.mpr gp,full_good.mpr gq⟩
  · rw [full_plug,up_val a]
  · rw [full_plug,up_val b]

/-- An application of the schema between proofs without constants is an application of its
restriction. -/
theorem raw_down (r : S.Raw) (h : RawApplies S (full p) (full q)) :
    ∃ T, restrict S = some T ∧ LKStar.G12.RawApplies T p q := by
  obtain ⟨V,φ,C,I,a,b,ga,gb⟩ := h
  obtain ⟨D,l,rfl,el,rfl⟩ := plug_back a
  obtain ⟨D',t,eD,er,rfl⟩ := plug_back b
  obtain rfl := context_inj eD
  obtain ⟨L,hL,k,fL⟩ := dn_val r.markFree.1 el.symm
  obtain ⟨R,hR,-,fR⟩ := dn_val r.markFree.2 er.symm
  let θ : ℕ → LKStar.Weak.Full.FPT := fun i =>
    if m : i ∈ S.lhs.uses then (k i m).choose else .star
  have hθ : ∀ i ∈ S.lhs.uses, φ i = full (θ i) := by
    intro i m
    simp only [θ,dite_eq_left m]
    exact (k i m).choose_spec
  have fit : ∀ i ∈ S.lhs.uses, (∀ e ∈ (S.holes i).explicit, (dnT e.2).isSome) ∧
      (dnH (S.holes i)).Fits (dnV V) (θ i).concl := by
    intro i m
    have g := (I.fits i m).2
    rw [hθ i m,full_concl] at g
    exact fits_dn g
  have el' := fL θ hθ
  have er' := fR θ fun i m => hθ i (r.uses i m)
  refine ⟨_,restrict_of (fun i m => (fit i m).1) hL hR,dnV V,θ,D,⟨?_,?_,?_,?_,?_⟩,?_,?_,
    full_good.mp ga,full_good.mp gb⟩
  · intro c m
    obtain ⟨c,m₁,rfl⟩ := List.mem_map.mp m
    exact (cond_iff (V := V) (V' := dnV V) rfl c).mpr (I.conds c m₁)
  · intro i m'
    have m : i ∈ S.lhs.uses := by rwa [← dn_uses hL]
    refine ⟨?_,(fit i m).2⟩
    have g := (I.fits i m).1
    rwa [hθ i m,full_markFree] at g
  · change LKStar.Weak.Full.FGood (L.val (dnV V) θ)
    rw [← el']; exact full_good.mp (el ▸ I.left)
  · change LKStar.Weak.Full.FGood (R.val (dnV V) θ)
    rw [← er']; exact full_good.mp (er ▸ I.right)
  · change (L.val (dnV V) θ).concl = (R.val (dnV V) θ).concl
    rw [← el',← er']
    exact seq_inj (by rw [← full_concl,← full_concl,← el,← er]; exact I.concl)
  · change _ = D.plug (L.val (dnV V) θ)
    rw [← el']
  · change _ = D.plug (R.val (dnV V) θ)
    rw [← er']

/-! ## Families -/

variable {𝓜 : List Schema} {mf : Bool} {Γ : LKStar.Perm.ASeq}

theorem move_down (h : ∀ S ∈ 𝓜, S.Raw) (m : SchemaMove 𝓜 (full p) (full q)) :
    LKStar.Syn.SchemaMove (𝓜.filterMap restrict) p q := by
  rcases m with ⟨S,mS,m⟩ | m
  · obtain ⟨T,e,m⟩ := raw_down (h S mS) m
    exact .inl ⟨T,List.mem_filterMap.mpr ⟨S,mS,e⟩,m⟩
  · exact .inr (gen_back m.gen)

/-- A path of schemas with units between proofs without constants is a path of their
restrictions. -/
theorem path_down (h : ∀ S ∈ 𝓜, S.Raw)
    (e : LKStar.MixFree.PathIn (RawVert mf (seq Γ)) (SchemaMove 𝓜) (full p) (full q)) :
    LKStar.MixFree.PathIn (LKStar.Syn.RawVert mf Γ)
      (LKStar.Syn.SchemaMove (𝓜.filterMap restrict)) p q := by
  let g : FPT → LKStar.Weak.Full.FPT := fun t => if h : ∃ p, t = full p then h.choose else .star
  have gf : ∀ p, g (full p) = p := fun p => by
    have h : ∃ q, full p = full q := ⟨p,rfl⟩
    simp only [g,dite_eq_left h]
    exact (full_inj h.choose_spec).symm
  have v : ∀ t, RawVert mf (seq Γ) t → LKStar.Syn.RawVert mf Γ (g t) := by
    rintro t ⟨a,b,c⟩
    obtain ⟨p,rfl,d⟩ := proves_back a
    rw [gf]; exact ⟨d,full_markFree.mp b,fun k => (full_mixes p).symm.trans (c k)⟩
  obtain ⟨ha,hb,k⟩ := e
  suffices H : ∀ a b : Subtype (RawVert mf (seq Γ)),
      Relation.EqvGen (fun a b : Subtype (RawVert mf (seq Γ)) => SchemaMove 𝓜 a.val b.val) a b →
      Relation.EqvGen (fun a b : Subtype (LKStar.Syn.RawVert mf Γ) =>
        LKStar.Syn.SchemaMove (𝓜.filterMap restrict) a.val b.val)
        ⟨g a.val,v _ a.2⟩ ⟨g b.val,v _ b.2⟩ by
    have w : LKStar.MixFree.PathIn (LKStar.Syn.RawVert mf Γ)
        (LKStar.Syn.SchemaMove (𝓜.filterMap restrict)) (g (full p)) (g (full q)) :=
      ⟨v _ ha,v _ hb,H _ _ k⟩
    rwa [gf,gf] at w
  intro a b k
  induction k with
  | rel a b m =>
    obtain ⟨p,ep,-⟩ := proves_back a.2.1
    obtain ⟨q,eq,-⟩ := proves_back b.2.1
    refine .rel _ _ ?_
    change LKStar.Syn.SchemaMove _ (g a.val) (g b.val)
    rw [ep,eq,gf,gf]
    exact move_down h (by rwa [ep,eq] at m)
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

/-- On ordinary proofs without constants the hubs agree. -/
theorem hub_iff (hp : LKStar.Weak.Full.FProves p Γ) (hq : LKStar.Weak.Full.FProves q Γ)
    (op : p.Ordinary) (oq : q.Ordinary) : HubIso (full p) (full q) ↔ LKStar.Weak.Full.HubIso p q :=
  (Syn.hubIso_iff_iso (full_proves hp) (full_proves hq) ((FromFree.ordinary p).mpr op)
    ((FromFree.ordinary q).mpr oq)).trans
    (full_iso.trans (LKStar.Weak.Full.hubIso_iff_iso hp hq op oq).symm)

/-- **A presenting family with ⊤ and ⊥ restricts to a presenting family without them.** -/
theorem presents_down (h : ∀ S ∈ 𝓜, S.Raw ∧ S.RawSound) (P : SchemaPresents mf 𝓜) :
    LKStar.Syn.SchemaPresents mf (𝓜.filterMap restrict) := by
  refine LKStar.Syn.schema_presents (fun T m => ?_) fun Γ p q hp hq op oq mp mq k => ?_
  · obtain ⟨S,mS,e⟩ := List.mem_filterMap.mp m
    exact restrict_rawSound e (h S mS).2
  · exact path_down (fun S m => (h S m).1) ((P (seq Γ) _ _ (full_proves hp) (full_proves hq)
      ((FromFree.ordinary p).mpr op) ((FromFree.ordinary q).mpr oq)
      (fun e => (full_mixes p).trans (mp e)) (fun e => (full_mixes q).trans (mq e))).mp
        ((hub_iff hp hq op oq).mpr k))

end PWS.LKStar.Units.Structural.G13.RawDown
