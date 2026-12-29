import ProofsWithoutSyntax.LKStarG12Over

/-!
# Literal steps over a step in place

The literal half of `LKStarG12Over`. Hughes's step copies the guest links for every host. If the
map to the step in place identifies no links, then there was one host, one link per place, and no
edge between the links on the two sides of the cut.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

variable {T : State} {c : Addr} {t : Bool} {h₀ l₀ : T.X.ι}

/-- The end of X that an end of the literal step stands for. -/
def stand {Γ : ASeq} (X : Linking Γ) (c : Addr) (u : Token (X.ι ⊕ X.ι × X.ι)) : Token X.ι :=
  Sum.elim id Prod.snd (X.table.source c u)

theorem over_merged (n : Net T) (m : c ∈ T.cuts) (M : Two T c t h₀ l₀) {X : Linking T.Γ}
    {φ : X.ι → T.X.ι} (ov : Over X T.X φ) (li : X.Lifts Set.univ)
    {Y' Y : Linking (Function.update T.Γ c none)}
    (sh : Y'.Shows ((X.table.literal c).pick
      (Subtype.val : {q // X.table.Slot c t q} → X.ι ⊕ X.ι × X.ι)))
    (iso : Y'.core.Iso Y) (ne : Nonempty Y.ι)
    (whole : ∀ K : Set (merged M).X.ι, K.Nonempty → (merged M).X.Lifts K → K = Set.univ) :
    ∃ φ₁ : Y.ι → (merged M).X.ι, Over Y (merged M).X φ₁ ∧
      (Function.Injective φ₁ → Function.Injective φ ∧ CleanAt T c []) := by
  have liY : Y.Lifts Set.univ := iso.lifts.mp (core_lifts Y')
  obtain ⟨ρ,ρi,slot,adj,loc,great⟩ := core_table sh iso
  -- ends of X at the cut
  have at_ {k b} : (X.loc (k,b)).1 = c ↔ (φ k = h₀ ∧ b = t) ∨ (φ k = l₀ ∧ b = !t) := by
    rw [← ov.loc (k,b)]
    constructor
    · intro e
      rcases M.only _ e with x|x
      · exact .inl (Prod.mk.inj x)
      · exact .inr (Prod.mk.inj x)
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
      · change (T.X.loc (φ k,b)).1 = c; rw [x]; exact M.host
      · change (T.X.loc (φ k,!t)).1 = c; rw [x]; exact M.guest
  have tt : t ≠ !t := by cases t <;> simp
  have bool (b : Bool) : b = t ∨ b = !t := by
    by_cases bt : b = t
    · exact .inl bt
    · exact .inr (opposite bt)
  -- what a slot says about the links below
  have slot_l {k} (s : X.table.Slot c t (.inl k)) : φ k ≠ h₀ ∧ φ k ≠ l₀ :=
    ⟨fun e => s.1 (at_.mpr (.inl ⟨e,rfl⟩)),fun e => s.2 (at_.mpr (.inr ⟨e,rfl⟩))⟩
  have slot_r {h k} (s : X.table.Slot c t (.inr (h,k))) : φ h = h₀ ∧ φ k ≠ h₀ := by
    refine ⟨?_,fun e => s.2.2 (at_.mpr (.inl ⟨e,rfl⟩))⟩
    rcases at_.mp s.1 with x|x
    · exact x.1
    · exact (tt x.2).elim
  have src_l (k b) : X.table.source c (.inl k,b) = .inl (k,b) := rfl
  have src_r (h k b) : X.table.source c (.inr (h,k),b) =
      if (X.loc (k,b)).1 = c then .inl (h,b) else .inr (h,(k,b)) := rfl
  have table_loc (u) : (X.table.literal c).loc u = X.loc (stand X c u) := by
    change Sum.elim X.loc (fun q : X.ι × Token X.ι => X.loc q.2) (X.table.source c u) =
      X.loc (Sum.elim id Prod.snd (X.table.source c u))
    cases X.table.source c u <;> rfl
  have stand_l (k b) : stand X c (.inl k,b) = (k,b) := rfl
  have stand_r (h k b) : stand X c (.inr (h,k),b) =
      if (X.loc (k,b)).1 = c then (h,b) else (k,b) := by
    unfold stand
    rw [src_r]
    split <;> rfl
  have sign (q b) : (stand X c (q,b)).2 = b := by
    rcases q with k|⟨h,k⟩
    · rfl
    · rw [stand_r]; split <;> rfl
  have outside {q} (s : X.table.Slot c t q) (b) : (X.loc (stand X c (q,b))).1 ≠ c := by
    rcases q with k|⟨h,k⟩
    · obtain ⟨x,y⟩ := slot_l s
      rw [stand_l]
      intro e
      rcases at_.mp e with z|z
      · exact x z.1
      · exact y z.1
    · obtain ⟨x,y⟩ := slot_r s
      rw [stand_r]
      split
      · next e =>
        rcases at_.mp e with z|z
        · exact (y z.1).elim
        · intro e
          rcases at_.mp e with w|w
          · exact tt (w.2.symm.trans z.2)
          · exact M.ne (x.symm.trans w.1)
      · next e => exact e
  -- the link below
  let ψ : X.ι ⊕ X.ι × X.ι → (merged M).X.ι := fun q => M.fold (φ (Sum.elim id Prod.snd q))
  have fold_eq : M.fold h₀ = M.fold l₀ := by
    have hh : M.fold h₀ = ⟨h₀,M.ne⟩ := dif_neg M.ne
    have hl : M.fold l₀ = ⟨h₀,M.ne⟩ := dif_pos rfl
    exact hh.trans hl.symm
  have link {q} (s : X.table.Slot c t q) (b) : M.fold (φ (stand X c (q,b)).1) = ψ q := by
    rcases q with k|⟨h,k⟩
    · rfl
    · obtain ⟨x,y⟩ := slot_r s
      rw [stand_r]
      split
      · next e =>
        rcases at_.mp e with z|z
        · exact (y z.1).elim
        · change M.fold (φ h) = M.fold (φ k)
          rw [x,z.1]; exact fold_eq
      · rfl
  -- the end of T below an end of Y
  let low (u : Token Y.ι) : Token T.X.ι := (φ (stand X c (ρ u.1,u.2)).1,u.2)
  have low_loc (u) : T.X.loc (low u) = Y.loc u := by
    have e := ov.loc (stand X c (ρ u.1,u.2))
    rw [sign] at e
    exact e.trans ((table_loc _).symm.trans (loc u).symm)
  have low_out (u) : (T.X.loc (low u)).1 ≠ c := by
    rw [low_loc,loc]
    change ((X.table.literal c).loc _).1 ≠ c
    rw [table_loc]; exact outside (slot u.1) u.2
  have low_seat (u : Token Y.ι) : seat T t h₀ l₀ (ψ (ρ u.1),u.2) = low u := by
    rw [← link (slot u.1) u.2]
    exact seat_fold M (low_out u)
  -- edges stay on one sheet
  have sheets {u v : Token (X.ι ⊕ X.ι × X.ι)} : (X.table.literal c).adj u v = true ↔
      X.C.Adj (stand X c u) (stand X c v) ∧
        ((∃ a b, X.table.source c u = .inl a ∧ X.table.source c v = .inl b) ∨
          ∃ h a b, X.table.source c u = .inr (h,a) ∧ X.table.source c v = .inr (h,b)) := by
    change X.table.sheet (X.table.source c u) (X.table.source c v) = true ↔ _
    unfold stand
    rcases X.table.source c u with a|⟨h,a⟩ <;> rcases X.table.source c v with b|⟨h',b⟩
    · change decide (X.C.Adj a b) = true ↔ _
      rw [decide_eq_true_iff]
      exact ⟨fun e => ⟨e,.inl ⟨a,b,rfl,rfl⟩⟩,fun e => e.1⟩
    · refine iff_of_false (fun e => Bool.false_ne_true e) ?_
      rintro ⟨_,⟨_,_,_,e⟩|⟨_,_,_,e,_⟩⟩ <;> cases e
    · refine iff_of_false (fun e => Bool.false_ne_true e) ?_
      rintro ⟨_,⟨_,_,e,_⟩|⟨_,_,_,_,e⟩⟩ <;> cases e
    · change (decide (h = h') && decide (X.C.Adj a b)) = true ↔ _
      rw [Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
      constructor
      · rintro ⟨rfl,e⟩
        exact ⟨e,.inr ⟨h,a,b,rfl,rfl⟩⟩
      · rintro ⟨e,⟨_,_,f,_⟩|⟨_,_,_,f,g⟩⟩
        · cases f
        · cases f; cases g; exact ⟨rfl,e⟩
  have edge {u v : Token Y.ι} (e : Y.C.Adj u v) : T.X.C.Adj (low u) (low v) := by
    have a := ov.adj _ _ (sheets.mp ((adj u v).mp e)).1
    rwa [sign,sign] at a
  have ov₁ : Over Y (merged M).X (fun y => ψ (ρ y)) := by
    refine ⟨fun u => ?_,fun u v e => ?_⟩
    · change T.X.loc (seat T t h₀ l₀ (ψ (ρ u.1),u.2)) = _
      rw [low_seat]; exact low_loc u
    · change T.X.C.Adj (seat T t h₀ l₀ (ψ (ρ u.1),u.2)) (seat T t h₀ l₀ (ψ (ρ v.1),v.2))
      rw [low_seat,low_seat]; exact edge e
  refine ⟨fun y => ψ (ρ y),ov₁,fun inj => ?_⟩
  have sur : Function.Surjective fun y => ψ (ρ y) := ov₁.sur liY ne whole
  -- the links on the host side
  let κ (k : T.X.ι) : Prop := k = h₀ ∨ ∃ y k₁, ρ y = .inl k₁ ∧ φ k₁ = k
  have κh : κ h₀ := .inl rfl
  have κl : ¬ κ l₀ := by
    rintro (e|⟨y,k₁,e,f⟩)
    · exact M.ne e.symm
    · have s := slot y
      rw [e] at s
      exact (slot_l s).2 f
  have κY (u : Token Y.ι) : κ (low u).1 ↔ ∃ w, X.table.source c (ρ u.1,u.2) = .inl w := by
    have s := slot u.1
    change κ (φ (stand X c (ρ u.1,u.2)).1) ↔ _
    rcases e : ρ u.1 with k|⟨h,k⟩
    · exact iff_of_true (.inr ⟨u.1,k,e,rfl⟩) ⟨_,rfl⟩
    · rw [e] at s
      obtain ⟨x,y⟩ := slot_r s
      rw [stand_r,src_r]
      by_cases f : (X.loc (k,u.2)).1 = c
      · rw [if_pos f,if_pos f]
        exact iff_of_true (by rw [x]; exact κh) ⟨_,rfl⟩
      · rw [if_neg f,if_neg f]
        refine iff_of_false ?_ (fun ⟨_,g⟩ => by cases g)
        rintro (g|⟨y',k₁,e',g⟩)
        · exact y g
        · have : y' = u.1 := inj (by
            change ψ (ρ y') = ψ (ρ u.1)
            rw [e,e']
            exact congrArg M.fold g)
          rw [this,e] at e'
          cases e'
  have pa : Parted T.X c κ := by
    constructor
    · intro u y a r
      obtain ⟨y₁,hy⟩ := sur (M.fold u.1)
      have hy : ψ (ρ y₁) = M.fold u.1 := hy
      have lu : low (y₁,u.2) = u := by
        rw [← low_seat,hy]; exact seat_fold M a
      have ha : Y.loc (y₁,u.2) = T.X.loc u := by rw [← low_loc,lu]
      obtain ⟨v,_,e,d⟩ := liY (Set.mem_univ (y₁,u.2).1) (y:=y) (by
        rw [ha]; exact (raw_update a).mpr r)
      have e' := edge e
      rw [lu] at e'
      refine ⟨low v,?_,e',fun f => d ?_⟩
      · have k₁ := κY (y₁,u.2)
        have k₂ := κY v
        rw [lu] at k₁
        refine propext (k₂.trans (Iff.trans ?_ k₁.symm))
        rcases (sheets.mp ((adj _ _).mp e)).2 with ⟨a,b,x,y⟩|⟨h,a,b,x,y⟩
        · exact iff_of_true ⟨_,y⟩ ⟨_,x⟩
        · refine iff_of_false (fun ⟨_,z⟩ => ?_) fun ⟨_,z⟩ => ?_
          · rw [y] at z; cases z
          · have x : X.table.source c (ρ y₁,u.2) = _ := x
            rw [x] at z; cases z
      · rw [← low_loc]; exact (raw_update (low_out v)).mpr f
    · intro u v a b d
      rcases M.only u a with rfl|rfl <;> rcases M.only v b with rfl|rfl
      · exact (d rfl).elim
      · exact M.edge
      · exact M.edge.symm
      · exact (d rfl).elim
  have keep {u v : Token T.X.ι} (e : T.X.C.Adj u v) (a : (T.X.loc u).1 ≠ c) : κ u.1 = κ v.1 :=
    n.parted pa e a
  constructor
  · -- every link above survives
    have neX : Nonempty X.ι := ⟨(stand X c (ρ ne.some,true)).1⟩
    have surX := ov.sur li neX n.firm.whole
    obtain ⟨h₁,eh⟩ := surX h₀
    obtain ⟨g₁,eg⟩ := surX l₀
    let L : Set (X.ι ⊕ X.ι × X.ι) := {q | (∃ k, q = .inl k ∧ κ (φ k) ∧ φ k ≠ h₀) ∨
      ∃ h k, q = .inr (h,k) ∧ φ h = h₀ ∧ ¬ κ (φ k)}
    have slotL {q} (hq : q ∈ L) : X.table.Slot c t q := by
      rcases hq with ⟨k,rfl,a,b⟩|⟨h,k,rfl,a,b⟩
      · constructor
        · intro e
          rcases at_.mp e with x|x
          · exact b x.1
          · exact tt x.2
        · intro e
          rcases at_.mp e with x|x
          · exact b x.1
          · exact κl (x.1 ▸ a)
      · refine ⟨at_.mpr (.inl ⟨a,rfl⟩),fun e => ?_,fun e => ?_⟩
        · rcases at_.mp e with x|x
          · exact tt x.2.symm
          · exact M.ne (a.symm.trans x.1)
        · rcases at_.mp e with x|x
          · exact b (x.1 ▸ κh)
          · exact tt x.2
    -- an end on the host side stays in L
    have host_ {w : Token X.ι} (a : κ (φ w.1)) (o : (X.loc w).1 ≠ c) :
        ∃ q ∈ L, ∃ b, X.table.source c (q,b) = .inl w := by
      by_cases e : φ w.1 = h₀
      · have wt : w.2 = !t := by
          rcases bool w.2 with x|x
          · exact (o (at_.mpr (.inl ⟨e,x⟩))).elim
          · exact x
        refine ⟨.inr (w.1,g₁),.inr ⟨_,_,rfl,e,by rw [eg]; exact κl⟩,!t,?_⟩
        rw [src_r,if_pos (at_.mpr (.inr ⟨eg,rfl⟩)),← wt]
      · exact ⟨.inl w.1,.inl ⟨_,rfl,a,e⟩,w.2,rfl⟩
    have all_ := great L (fun q hq => slotL hq) (by
      intro q hq b y r
      have so := outside (slotL hq) b
      change (raw (Function.update T.Γ c none)).Adj ((X.table.literal c).loc (q,b)) y at r
      rw [table_loc] at r
      have r := (raw_update so).mp r
      obtain ⟨w,_,e,d⟩ := li (Set.mem_univ (stand X c (q,b)).1) r
      have e' := ov.adj _ _ e
      have so' : (T.X.loc (φ (stand X c (q,b)).1,(stand X c (q,b)).2)).1 ≠ c := by
        rw [ov.loc]; exact so
      have wo : (X.loc w).1 ≠ c := (X.hom e).1 ▸ so
      have kw : κ (φ (stand X c (q,b)).1) = κ (φ w.1) := keep e' so'
      -- it suffices to find an end of L that stands for w on the same sheet
      have finish {q' b'} (hq' : q' ∈ L) (st : stand X c (q',b') = w)
          (sm : (∃ a b₁, X.table.source c (q,b) = .inl a ∧ X.table.source c (q',b') = .inl b₁) ∨
            ∃ h a b₁, X.table.source c (q,b) = .inr (h,a) ∧
              X.table.source c (q',b') = .inr (h,b₁)) :
          ∃ q' ∈ L, ∃ b', (X.table.literal c).adj (q,b) (q',b') = true ∧
            ¬ (raw (Function.update T.Γ c none)).Adj ((X.table.literal c).loc (q',b')) y := by
        refine ⟨q',hq',b',sheets.mpr ⟨by rw [st]; exact e,sm⟩,?_⟩
        rw [table_loc,st]
        exact fun f => d ((raw_update wo).mp f)
      have on_host {a} (x : X.table.source c (q,b) = .inl a) (k : κ (φ (stand X c (q,b)).1)) :
          ∃ q' ∈ L, ∃ b', (X.table.literal c).adj (q,b) (q',b') = true ∧
            ¬ (raw (Function.update T.Γ c none)).Adj ((X.table.literal c).loc (q',b')) y := by
        obtain ⟨q',hq',b',s⟩ := host_ (kw ▸ k) wo
        refine finish (b':=b') hq' ?_ (.inl ⟨_,_,x,s⟩)
        unfold stand; rw [s]; rfl
      rcases hq with ⟨k,rfl,a,_⟩|⟨h,k,rfl,a,b₁⟩
      · exact on_host rfl a
      · by_cases f : (X.loc (k,b)).1 = c
        · refine on_host (a:=(h,b)) (by rw [src_r,if_pos f]) ?_
          rw [stand_r,if_pos f]
          change κ (φ h)
          rw [a]; exact κh
        · have sx : X.table.source c (.inr (h,k),b) = .inr (h,(k,b)) := by rw [src_r,if_neg f]
          rw [stand_r,if_neg f] at kw
          have kw : κ (φ k) = κ (φ w.1) := kw
          refine finish (q':=.inr (h,w.1)) (b':=w.2) (.inr ⟨h,w.1,rfl,a,kw ▸ b₁⟩) ?_
            (.inr ⟨h,_,_,sx,by rw [src_r,if_neg wo]⟩)
          rw [stand_r,if_neg wo])
    have same {q q'} (a : q ∈ L) (b : q' ∈ L) (e : ψ q = ψ q') : q = q' := by
      obtain ⟨y,rfl⟩ := all_ q a
      obtain ⟨z,rfl⟩ := all_ q' b
      rw [inj e]
    intro k l e
    by_cases a : κ (φ k)
    · by_cases b : φ k = h₀
      · have := same (q:=.inr (k,g₁)) (q':=.inr (l,g₁)) (.inr ⟨_,_,rfl,b,by rw [eg]; exact κl⟩)
          (.inr ⟨_,_,rfl,e ▸ b,by rw [eg]; exact κl⟩) rfl
        exact congrArg Prod.fst (Sum.inr.inj this)
      · have := same (q:=.inl k) (q':=.inl l) (.inl ⟨_,rfl,a,b⟩) (.inl ⟨_,rfl,e ▸ a,e ▸ b⟩)
          (congrArg M.fold e)
        exact Sum.inl.inj this
    · have := same (q:=.inr (h₁,k)) (q':=.inr (h₁,l)) (.inr ⟨_,_,rfl,eh,a⟩)
        (.inr ⟨_,_,rfl,eh,e ▸ a⟩) (congrArg M.fold e)
      exact congrArg Prod.snd (Sum.inr.inj this)
  · intro u v s s' p q e e' h
    have sm := conn_same n (fun e a => keep e a) m h
    have e : T.X.loc u = (c,s :: p) := e
    have e' : T.X.loc v = (c,s' :: q) := e'
    obtain ⟨x,hx⟩ := M.flat u (by rw [e])
    have uv : u = v := by
      rcases M.only u (by rw [e]) with rfl|rfl <;> rcases M.only v (by rw [e']) with rfl|rfl
      · rfl
      · exact (κl (sm ▸ κh)).elim
      · exact (κl (sm ▸ κh)).elim
      · rfl
    subst uv
    have a := congrArg Prod.snd (e.symm.trans e')
    have b := congrArg Prod.snd (e.symm.trans hx)
    refine ⟨(List.cons.inj a).1,fun _ _ _ _ h _ => ?_⟩
    rw [h] at b
    simp at b

end PWS.LKStar.G12.Mass
