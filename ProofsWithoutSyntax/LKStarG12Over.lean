import ProofsWithoutSyntax.LKStarG12Net
import ProofsWithoutSyntax.LKStarAgreementCriterion

/-!
# Proofs over a proof without copies

`Over` maps the links of a proof to those of another one with the same target. Reducing a cut in
both, with Hughes's step above and the step in place below, gives such a map again. If the new
map identifies no links, then the old one did not either, and the step below shared no link.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

variable {Γ Γ' : ASeq} {c : Addr}

/-- φ takes the links of X to links of Z at the same places, and edges to edges. -/
structure Over (X : Linking Γ) (Z : Linking Γ') (φ : X.ι → Z.ι) : Prop where
  loc : ∀ u, Z.loc (φ u.1,u.2) = X.loc u
  adj : ∀ u v, X.C.Adj u v → Z.C.Adj (φ u.1,u.2) (φ v.1,v.2)

lemma Over.refl (X : Linking Γ) : Over X X id := ⟨fun _ => rfl,fun _ _ e => e⟩

/-- A proof that lifts covers a proof of which no proper part lifts. -/
lemma Over.sur {X Z : Linking Γ} {φ : X.ι → Z.ι} (o : Over X Z φ) (li : X.Lifts Set.univ)
    (ne : Nonempty X.ι) (whole : ∀ K : Set Z.ι, K.Nonempty → Z.Lifts K → K = Set.univ) :
    Function.Surjective φ := by
  refine Set.range_eq_univ.mp (whole _ ⟨φ ne.some,_,rfl⟩ ?_)
  rintro ⟨_,b⟩ ⟨k,rfl⟩ y r
  obtain ⟨v,_,e,n⟩ := li (Set.mem_univ (k,b).1) (y:=y) (by rw [← o.loc]; exact r)
  exact ⟨(φ v.1,v.2),⟨v.1,rfl⟩,o.adj _ _ e,by rw [o.loc]; exact n⟩

/-- The hub of a proof given by a table, with its links numbered as in the table. -/
lemma core_table {κ : Type} {U : Table κ} {Φ : κ → Prop} {Y' Y : Linking Γ}
    (sh : Y'.Shows (U.pick (Subtype.val : {q // Φ q} → κ))) (iso : Y'.core.Iso Y) :
    ∃ ρ : Y.ι → κ, Function.Injective ρ ∧ (∀ y, Φ (ρ y)) ∧
      (∀ u v, Y.C.Adj u v ↔ U.adj (ρ u.1,u.2) (ρ v.1,v.2) = true) ∧
      (∀ u, Y.loc u = U.loc (ρ u.1,u.2)) ∧
      ∀ L : Set κ, (∀ q ∈ L, Φ q) → (∀ q ∈ L, ∀ b y, (raw Γ).Adj (U.loc (q,b)) y →
        ∃ q' ∈ L, ∃ b', U.adj (q,b) (q',b') = true ∧ ¬ (raw Γ).Adj (U.loc (q',b')) y) →
          ∀ q ∈ L, ∃ y, ρ y = q := by
  obtain ⟨e,adj,loc⟩ := sh
  obtain ⟨f,adj',loc'⟩ := iso
  let σ (y : Y.ι) : Y'.ι := (f.symm y).val
  have σi : Function.Injective σ := fun a b h => f.symm.injective (Subtype.ext h)
  have es (y : Y'.ι) : e (e.symm y) = y := e.apply_symm_apply y
  have fs (y : Y.ι) : f (f.symm y) = y := f.apply_symm_apply y
  refine ⟨fun y => (e.symm (σ y)).val,fun a b h => σi (e.symm.injective (Subtype.ext h)),
    fun y => (e.symm (σ y)).property,fun u v => ?_,fun u => ?_,fun L sub li q m => ?_⟩
  · have a := adj (e.symm (σ u.1),u.2) (e.symm (σ v.1),v.2)
    have b := adj' (f.symm u.1,u.2) (f.symm v.1,v.2)
    simp only [es] at a
    simp only [fs] at b
    exact b.symm.trans a
  · have a := loc (e.symm (σ u.1),u.2)
    have b := loc' (f.symm u.1,u.2)
    simp only [es] at a
    simp only [fs] at b
    exact b.trans a
  · have lk : Y'.Lifts {k | (e.symm k).val ∈ L} := by
      rintro ⟨k,b⟩ mk y r
      have mk : (e.symm k).val ∈ L := mk
      have lk := loc (e.symm k,b)
      simp only [es] at lk
      obtain ⟨q',m',b',a,n⟩ := li _ mk b y (by
        have : U.loc ((e.symm k).val,b) = Y'.loc (k,b) := lk.symm
        rw [this]; exact r)
      have ad := adj (e.symm k,b) (⟨q',sub _ m'⟩,b')
      simp only [es] at ad
      refine ⟨(e ⟨q',sub _ m'⟩,b'),?_,ad.mpr a,?_⟩
      · change (e.symm (e _)).val ∈ L
        rw [e.symm_apply_apply]; exact m'
      · rw [loc (⟨q',sub _ m'⟩,b')]; exact n
    have hub : e ⟨q,sub q m⟩ ∈ Y'.hub := lk.sub_hub (by
      change (e.symm (e _)).val ∈ L
      rw [e.symm_apply_apply]; exact m)
    exact ⟨f ⟨_,hub⟩,(congrArg (fun z : Y'.hub => (e.symm z.val).val)
      (f.symm_apply_apply (⟨_,hub⟩ : Y'.hub))).trans
        (congrArg Subtype.val (e.symm_apply_apply _))⟩

/-- Links that hang together have the same mark, if edges outside the cut keep the mark. -/
lemma conn_same {T : State} (n : Net T) {π : Type} {κ : T.X.ι → π}
    (keep : ∀ {u v : Token T.X.ι}, T.X.C.Adj u v → (T.X.loc u).1 ≠ c → κ u.1 = κ v.1)
    (m : c ∈ T.cuts) {k l : T.X.ι} (h : Conn T c [] k l) : κ k = κ l := by
  induction h with
  | rel _ _ h =>
    cases h with
    | @edge u v e a => exact keep e fun f => a (f ▸ m)
    | @cut u v e a b =>
      obtain ⟨A,k⟩ := n.ok.cut _ a
      obtain ⟨p,pe,sp⟩ := (T.X.leaf u).at_root k rfl
      obtain ⟨q,qe,sq⟩ := (T.X.leaf v).at_root k e.symm
      obtain ⟨s,p,rfl,_⟩ := spot_conj.mp sp
      obtain ⟨t,q,rfl,_⟩ := spot_conj.mp sq
      have lo := n.lone _ a _ k
      have cr {s t : Bool} {p q a a'} (st : t = !s) (x : Spot (conj A A.dual) (s :: p) a)
          (y : Spot (conj A A.dual) (t :: q) a') : Cross (conj A A.dual) (s :: p) (t :: q) := by
        subst st
        cases s
        · exact ⟨⟨_,x⟩,_,y⟩
        · exact ⟨⟨_,x⟩,_,y⟩
      by_cases st : t = s
      · -- through an end on the other side
        obtain ⟨r,a₂,sr⟩ : ∃ r a₂, Spot (conj A A.dual) ((!s) :: r) a₂ := by
          cases s
          · obtain ⟨r,a₂,x⟩ := spot_exists A.dual; exact ⟨r,a₂,x⟩
          · obtain ⟨r,a₂,x⟩ := spot_exists A; exact ⟨r,a₂,x⟩
        obtain ⟨z,ez⟩ := lo.all sr
        have e₁ := lo.adj pe ez (cr rfl sp sr)
        have e₂ := lo.adj qe ez (cr (by rw [st]) sq sr)
        exact (keep e₁ b).trans (keep e₂ (e ▸ b)).symm
      · exact keep (lo.adj pe qe (cr (opposite st) sp sq)) b
    | port _ _ b => cases b
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k

/-! ## Compound steps -/

section Halves

variable {o : Bool}

/-- The marks of the places at the cut c. -/
lemma part_place {κ : Type} {U : Table κ} {k : κ} {i : Option Bool} (h : U.Part c o (k,i))
    {r s b : Bool} {p : Path} (e : U.loc (k,r) = (c,s :: b :: p)) :
    (i = none → s = o) ∧ ∀ b', i = some b' → s = (!o) ∧ b = b' := by
  have below {w} : Hughes.Below c w (U.loc (k,r)) ↔ w <+: s :: b :: p := by
    rw [e]; exact and_iff_right rfl
  cases i with
  | none =>
    refine ⟨fun _ => ?_,fun _ h => (Option.some_ne_none _ h.symm).elim⟩
    by_contra d
    refine h r (below.mpr ?_)
    rw [opposite d]
    simp
  | some b₁ =>
    refine ⟨fun h => (Option.some_ne_none _ h).elim,fun b' h' => ?_⟩
    cases h'
    obtain ⟨x,y⟩ := h r
    have so : s = !o := opposite fun d => x (below.mpr (by rw [d]; simp))
    refine ⟨so,?_⟩
    by_contra d
    refine y (below.mpr ?_)
    rw [so,opposite d]
    simp

/-- Ends in one half of a side look the same from outside. -/
lemma same_half (op : Opening Γ Γ' c o) {s b : Bool} {p q : Path} {l : Loc} {a a' : Atom ℕ}
    (hp : Leaf Γ (c,s :: b :: p) a) (hq : Leaf Γ (c,s :: b :: q) a')
    (x : (raw Γ).Adj (c,s :: b :: p) l) (y : ¬ (raw Γ).Adj l (c,s :: b :: q)) :
    ∃ r, l = (c,s :: b :: r) := by
  obtain ⟨_,a₂,hl⟩ := raw_leaf x
  obtain ⟨t,b',r,rfl⟩ := op.deep hl x.1.symm
  by_cases st : t = s
  · subst st
    by_cases bb : b = b'
    · subst bb; exact ⟨r,rfl⟩
    · have u := (op.apart hp hl bb).mp x
      exact (y ((op.apart hq hl bb).mpr u).symm).elim
  · obtain rfl := opposite st
    exact (y (op.cross hq hl).symm).elim

variable {T : State} (n : Net T) (m : c ∈ T.cuts) (op : Opening T.Γ Γ' c o)

theorem over_halves {X : Linking T.Γ} {φ : X.ι → T.X.ι} (ov : Over X T.X φ)
    (li : X.Lifts Set.univ) {Y' Y : Linking Γ'}
    (sh : Y'.Shows ((X.table.compound c).pick
      (Subtype.val : {q // X.table.Part c o q} → X.ι × Option Bool)))
    (iso : Y'.core.Iso Y) (ne : Nonempty Y.ι)
    (whole : ∀ K : Set T.X.ι, K.Nonempty → (halfway n.ok m n.lone op).X.Lifts K → K = Set.univ) :
    ∃ φ₁ : Y.ι → T.X.ι, Over Y (halfway n.ok m n.lone op).X φ₁ ∧
      (Function.Injective φ₁ → Function.Injective φ ∧ CleanAt T c []) := by
  have liY : Y.Lifts Set.univ := iso.lifts.mp (core_lifts Y')
  obtain ⟨ρ,ρi,pt,adj,loc,great⟩ := core_table sh iso
  have tn := halfway_turn n.ok m n.lone op
  have far (u : Token T.X.ι) := opening_far op (T.X.leaf u)
  -- places above and below
  have locY (u : Token Y.ι) : Y.loc u = move c (T.X.loc (φ (ρ u.1).1,u.2)) := by
    rw [loc]
    change move c (X.loc ((ρ u.1).1,u.2)) = _
    rw [ov.loc ((ρ u.1).1,u.2)]
  have at_new {v : Token T.X.ι} {b} (e : (move c (T.X.loc v)).1 = child c b) :
      (T.X.loc v).1 = c := by
    by_contra d
    rw [move_off d] at e
    exact far v b e
  have back {u v : Token T.X.ι} (r : (raw Γ').Adj (move c (T.X.loc u)) (move c (T.X.loc v))) :
      (raw T.Γ).Adj (T.X.loc u) (T.X.loc v) := tn.back (u:=u) (v:=v) id id r
  have edge {u v : Token Y.ι} (e : Y.C.Adj u v) :
      T.X.C.Adj (φ (ρ u.1).1,u.2) (φ (ρ v.1).1,v.2) := by
    have r := Y.hom e
    rw [locY,locY] at r
    have a := (adj u v).mp e
    change (if (ρ u.1).2 = (ρ v.1).2 then decide (X.C.Adj ((ρ u.1).1,u.2) ((ρ v.1).1,v.2))
      else decide _) = true at a
    split at a
    · exact ov.adj _ _ (of_decide_eq_true a)
    · obtain ⟨_,q⟩ := of_decide_eq_true a
      change (move c (X.loc ((ρ u.1).1,u.2))).1 = child c false ∨
        (move c (X.loc ((ρ u.1).1,u.2))).1 = child c true at q
      rw [← ov.loc ((ρ u.1).1,u.2)] at q
      refine lone_edge n.ok n.lone m ?_ (back r)
      rcases q with q|q <;> exact at_new q
  have ov₁ : Over Y (halfway n.ok m n.lone op).X (fun y => φ (ρ y).1) := by
    refine ⟨fun u => (locY u).symm,fun u v e => ⟨edge e,?_⟩⟩
    have := (Y.hom e).1
    rwa [locY,locY] at this
  refine ⟨fun y => φ (ρ y).1,ov₁,fun inj => ?_⟩
  -- the mark of the only link above
  have sur : Function.Surjective fun y => φ (ρ y).1 := ov₁.sur liY ne whole
  choose w hw using sur
  have hw (k : T.X.ι) : φ (ρ (w k)).1 = k := hw k
  let κ (k : T.X.ι) : Option Bool := (ρ (w k)).2
  have κY (y : Y.ι) : κ (φ (ρ y).1) = (ρ y).2 := by
    change (ρ (w _)).2 = _
    rw [inj (hw (φ (ρ y).1))]
  have deep (u : Token T.X.ι) (e : (T.X.loc u).1 = c) : ∃ s b p, T.X.loc u = (c,s :: b :: p) :=
    op.deep (T.X.leaf u) e
  -- the marks at the cut
  have mark {u : Token T.X.ι} {s b p} (e : T.X.loc u = (c,s :: b :: p)) :
      (κ u.1 = none → s = o) ∧ ∀ b', κ u.1 = some b' → s = (!o) ∧ b = b' := by
    refine part_place (U:=X.table) (k:=(ρ (w u.1)).1) (pt (w u.1)) (r:=u.2) (p:=p) ?_
    change X.loc _ = _
    rw [← ov.loc ((ρ (w u.1)).1,u.2),hw]; exact e
  have pa : Parted T.X c κ := by
    constructor
    · intro u y a r
      have ha : Y.loc (w u.1,u.2) = T.X.loc u := by rw [locY,hw]; exact move_off a
      obtain ⟨v,_,e,d⟩ := liY (Set.mem_univ (w u.1,u.2).1) (y:=y) (by
        rw [ha]; exact (op.away a (far u)).mpr r)
      have rt := (Y.hom e).1
      rw [ha,locY] at rt
      have vc : (T.X.loc (φ (ρ v.1).1,v.2)).1 ≠ c := by
        intro f
        obtain ⟨s,b,p,k⟩ := deep _ f
        rw [k,move_at] at rt
        exact far u b rt
      have e' := edge e
      rw [hw] at e'
      refine ⟨_,?_,e',fun f => d ?_⟩
      · change κ (φ (ρ v.1).1) = (ρ (w u.1)).2
        rw [κY]
        by_contra g
        have a' := (adj _ _).mp e
        change (if (ρ (w u.1)).2 = (ρ v.1).2 then _ else decide _) = true at a'
        rw [if_neg fun h => g h.symm] at a'
        obtain ⟨_,q⟩ := of_decide_eq_true a'
        change (move c (X.loc ((ρ (w u.1)).1,u.2))).1 = child c false ∨
          (move c (X.loc ((ρ (w u.1)).1,u.2))).1 = child c true at q
        rw [← ov.loc ((ρ (w u.1)).1,u.2),hw,move_off a] at q
        rcases q with q|q <;> exact far u _ q
      · rw [locY,move_off vc]
        exact (op.away vc (far _)).mpr f
    · intro u v a b d
      obtain ⟨s,b₁,p,k⟩ := deep u a
      obtain ⟨t,b₂,q,k'⟩ := deep v b
      refine lone_edge n.ok n.lone m a ?_
      have lu := T.X.leaf u
      have lv := T.X.leaf v
      rw [k] at lu ⊢
      rw [k'] at lv ⊢
      obtain ⟨x₁,x₂⟩ := mark k
      obtain ⟨y₁,y₂⟩ := mark k'
      have cross (st : t = !s) : (raw T.Γ).Adj (c,s :: b₁ :: p) (c,t :: b₂ :: q) := by
        subst st; exact op.cross lu lv
      cases ku : κ u.1 with
      | none =>
        cases kv : κ v.1 with
        | none => exact (d (ku.trans kv.symm)).elim
        | some b' => exact cross (by rw [(y₂ b' kv).1,x₁ ku])
      | some b' =>
        cases kv : κ v.1 with
        | none => exact cross (by rw [(x₂ b' ku).1,y₁ kv,Bool.not_not])
        | some b'' =>
          obtain ⟨e₁,rfl⟩ := x₂ b' ku
          obtain ⟨_,rfl⟩ := y₂ b'' kv
          exact (op.apart lu lv fun f => d (by rw [ku,kv,f])).mpr (.inr e₁)
  have keep {u v : Token T.X.ι} (e : T.X.C.Adj u v) (a : (T.X.loc u).1 ≠ c) : κ u.1 = κ v.1 :=
    n.parted pa e a
  constructor
  · -- every link above survives in the part of its mark
    have all_ (k : X.ι) : ∃ y, ρ y = (k,κ (φ k)) := by
      refine great {q | κ (φ q.1) = q.2} ?_ ?_ (k,κ (φ k)) rfl
      · rintro ⟨k,i⟩ h
        have h : κ (φ k) = i := h
        have := pt (w (φ k))
        have e : (ρ (w (φ k))).2 = i := h
        have l (r) : X.loc ((ρ (w (φ k))).1,r) = X.loc (k,r) := by
          rw [← ov.loc ((ρ (w (φ k))).1,r),← ov.loc (k,r),hw]
        rw [show ρ (w (φ k)) = ((ρ (w (φ k))).1,i) from Prod.ext rfl e] at this
        cases i with
        | none =>
          intro r
          have := this r
          change ¬ Hughes.Below c [!o] (X.loc _) at this
          rwa [l r] at this
        | some b =>
          intro r
          have := this r
          change ¬ Hughes.Below c [o] (X.loc _) ∧ ¬ Hughes.Below c [!o,!b] (X.loc _) at this
          rwa [l r] at this
      · rintro ⟨k,i⟩ h b y r
        have h : κ (φ k) = i := h
        change (raw Γ').Adj (move c (X.loc (k,b))) y at r
        rw [← ov.loc (k,b)] at r
        by_cases a : (T.X.loc (φ k,b)).1 = c
        · obtain ⟨s,b₁,p,l⟩ := deep _ a
          rw [l,move_at] at r
          obtain ⟨t,q,rfl⟩ := op.young r
          have r' := op.same.mp r
          obtain ⟨⟨_,l₁⟩,_,l₂⟩ := raw_leaf r'
          obtain ⟨v,lv⟩ := lone_end n.lone (l:=(c,t :: b₁ :: q)) m l₂
          let k₂ := (ρ (w v.1)).1
          have k₂e : φ k₂ = v.1 := hw v.1
          by_cases same : κ v.1 = i
          · -- the end lies in the same half of the same side
            have ts : t = s := by
              obtain ⟨x₁,x₂⟩ := mark l
              obtain ⟨y₁,y₂⟩ := mark lv
              change κ (φ k) = _ → _ at x₁
              cases i with
              | none => rw [x₁ h,y₁ same]
              | some b' => rw [(x₂ b' h).1,(y₂ b' same).1]
            subst ts
            obtain ⟨z,_,e,d⟩ := li (Set.mem_univ (k,b).1) (y:=(c,t :: b₁ :: q)) (by
              rw [← ov.loc (k,b),l]; exact r')
            have e' := X.hom e
            rw [← ov.loc (k,b),l] at e'
            obtain ⟨r₂,lz⟩ := same_half op l₁ l₂ e' d
            have lz' : T.X.loc (φ z.1,z.2) = (c,t :: b₁ :: r₂) := (ov.loc z).trans lz
            have kz : κ (φ z.1) = i := by
              obtain ⟨x₁,x₂⟩ := mark l
              obtain ⟨y₁,y₂⟩ := mark lz'
              change κ (φ k) = _ → _ at x₁
              change ∀ b', κ (φ k) = _ → _ at x₂
              change κ (φ z.1) = _ → _ at y₁
              change ∀ b', κ (φ z.1) = _ → _ at y₂
              have no : o ≠ !o := by cases o <;> simp
              cases kz : κ (φ z.1) with
              | none =>
                cases i with
                | none => rfl
                | some b' => exact (no ((y₁ kz).symm.trans (x₂ b' h).1)).elim
              | some b'' =>
                cases i with
                | none => exact (no ((x₁ h).symm.trans (y₂ b'' kz).1)).elim
                | some b' => rw [← (y₂ b'' kz).2,(x₂ b' h).2]
            refine ⟨(z.1,i),kz,z.2,?_,?_⟩
            · change (if i = i then decide (X.C.Adj (k,b) (z.1,z.2)) else _) = true
              rw [if_pos rfl]; exact decide_eq_true e
            · change ¬ (raw Γ').Adj (move c (X.loc (z.1,z.2))) _
              rw [← ov.loc (z.1,z.2)]
              change ¬ (raw Γ').Adj (move c (T.X.loc (φ z.1,z.2))) _
              rw [lz',move_at]
              intro f
              exact d (by rw [lz]; exact op.same.mp f)
          · refine ⟨(k₂,κ v.1),by change κ (φ k₂) = _; rw [k₂e],v.2,?_,?_⟩
            · change (if i = κ v.1 then _ else decide _) = true
              rw [if_neg fun f => same f.symm]
              refine decide_eq_true ?_
              change (move c (X.loc (k,b))).1 = (move c (X.loc (k₂,v.2))).1 ∧
                ((move c (X.loc (k,b))).1 = child c false ∨ (move c (X.loc (k,b))).1 = child c true)
              rw [← ov.loc (k,b),← ov.loc (k₂,v.2)]
              change (move c (T.X.loc (φ k,b))).1 = (move c (T.X.loc (φ k₂,v.2))).1 ∧ _
              rw [k₂e,l,lv,move_at,move_at]
              refine ⟨rfl,?_⟩
              cases b₁
              · exact .inl rfl
              · exact .inr rfl
            · change ¬ (raw Γ').Adj (move c (X.loc (k₂,v.2))) _
              rw [← ov.loc (k₂,v.2)]
              change ¬ (raw Γ').Adj (move c (T.X.loc (φ k₂,v.2))) _
              rw [k₂e,lv,move_at]
              exact (raw Γ').irrefl
        · rw [move_off a] at r
          have r := (op.away a (far _)).mp r
          rw [ov.loc (k,b)] at r
          obtain ⟨v,_,e,d⟩ := li (Set.mem_univ (k,b).1) r
          have e' := ov.adj _ _ e
          have vc : (T.X.loc (φ v.1,v.2)).1 ≠ c := (T.X.hom e').1 ▸ a
          refine ⟨(v.1,i),?_,v.2,?_,?_⟩
          · exact (keep e' a).symm.trans h
          · change (if i = i then decide (X.C.Adj (k,b) (v.1,v.2)) else _) = true
            rw [if_pos rfl]; exact decide_eq_true e
          · change ¬ (raw Γ').Adj (move c (X.loc (v.1,v.2))) _
            rw [← ov.loc (v.1,v.2),move_off vc]
            intro f
            have := (op.away vc (far _)).mp f
            rw [ov.loc (v.1,v.2)] at this
            exact d this
    intro k l e
    obtain ⟨y,hy⟩ := all_ k
    obtain ⟨z,hz⟩ := all_ l
    have : y = z := inj (by change φ (ρ y).1 = φ (ρ z).1; rw [hy,hz]; exact e)
    subst this
    exact congrArg Prod.fst (hy.symm.trans hz)
  · -- links that hang together have the same mark
    intro u v s t p q e e' h
    have same := conn_same n (fun e a => keep e a) m h
    have e : T.X.loc u = (c,s :: p) := e
    have e' : T.X.loc v = (c,t :: q) := e'
    obtain ⟨s₁,b,p₁,x⟩ := deep u (by rw [e])
    obtain ⟨t₁,b',q₁,y⟩ := deep v (by rw [e'])
    obtain ⟨rfl,rfl⟩ := List.cons.inj (congrArg Prod.snd (e.symm.trans x))
    obtain ⟨rfl,rfl⟩ := List.cons.inj (congrArg Prod.snd (e'.symm.trans y))
    obtain ⟨x₁,x₂⟩ := mark x
    obtain ⟨y₁,y₂⟩ := mark y
    cases ku : κ u.1 with
    | none =>
      have kv := same.symm.trans ku
      have st : s = t := (x₁ ku).trans (y₁ kv).symm
      refine ⟨st,?_⟩
      intro a a' p' q' h h'
      cases h; cases h'
      by_contra d
      push Not at d
      obtain ⟨d,r⟩ := d
      have lu := T.X.leaf u
      have lv := T.X.leaf v
      rw [x] at lu r
      rw [y] at lv r
      rcases (op.apart lu lv d).mp r with f|f
      · exact f st
      · rw [x₁ ku] at f
        cases o <;> cases f
    | some b₀ =>
      have kv := same.symm.trans ku
      obtain ⟨a₁,a₂⟩ := x₂ _ ku
      obtain ⟨b₁,b₂⟩ := y₂ _ kv
      refine ⟨a₁.trans b₁.symm,?_⟩
      intro a a' p' q' h h'
      cases h; cases h'
      exact .inl (a₂.trans b₂.symm)

end Halves

end PWS.LKStar.G12.Mass
