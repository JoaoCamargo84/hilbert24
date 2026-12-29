import ProofsWithoutSyntax.LKStarG13ProcStart
import ProofsWithoutSyntax.LKStarHughesCompare
import ProofsWithoutSyntax.LKStarUnitECompoundBlank

/-!
# G13 I3: the atomic composition of G7e as an insertion

* `insert_worn`: the composition at a literal cut is Hughes's insertion of the dressed proofs.
* `rest_worn`: to keep a proof with an unused port is to keep its links.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.G13.Proc

open PWS.LKStar.Units PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Image (Site Annals target Signing)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Compound (Frame Blank Keeps Erases)
open PWS.LKStar.Units.Structural.Atomic (Port Allowed compose Wires Verts proj rel graphOf put
  live_proj live_left live_right LiveAt proj_right)
open PWS.LKStar.Units.Structural.G13.Dress
open PWS.LKStar.Hughes (Linking Facing Within)
open PWS.LKStar.Hughes.Linking (Slots origin copy origin_moved origin_kept)

variable {Γ Δ Ω : ASeq} {i j : Addr} {X : Annals Γ} {Z : Annals Ω} {P Q : Port}
  {E E' F : Set ℕ} {d d' : ℕ} {ι : Type}

/-! ## The places of the tokens -/

section Places

variable [Fintype ι] (σ : Signing X ι) (m : d ∈ E) {u : Token ι}

lemma make_at (l : σ.Live u) : (make d σ m).loc u = spot (σ.tip ⟨u,l⟩) := by
  have := seat_at d σ (σ.vertex.symm ⟨u,l⟩)
  rw [σ.e_symm] at this
  exact this

lemma make_off (n : ¬ σ.Live u) : (make d σ m).loc u = (spare d,[]) :=
  seat_away d σ fun h => n ((σ.live u).mp h)

lemma make_home {z : Addr} (h : ((make d σ m).loc u).1 = home z) : σ.Live u := by
  by_contra n
  rw [make_off σ m n] at h
  exact home_spare h.symm

end Places

lemma make_root (P : Port) (m : d ∈ E) (u : Token P.ι) :
    ((make d P.d m).loc u).1 = home P.x ↔ P.atRoot u := by
  by_cases l : P.d.Live u
  · rw [make_at P.d m l]
    exact ⟨fun e => ⟨l,home_inj.mp e⟩,fun ⟨_,e⟩ => congrArg home e⟩
  · rw [make_off P.d m l]
    exact iff_of_false (fun e => home_spare e.symm) fun h => l h.1

/-! ## Insertion -/

section Insert

variable (P Q) (m : d ∈ E) (m' : d' ∈ E')

/-- The wires of the composition are the links of the insertion. -/
def slot : Wires P Q ≃ Slots (make d P.d m) (make d' Q.d m')
    ((make d P.d m).hits (home P.x) P.s) :=
  Equiv.sumCongr (Equiv.subtypeEquivRight fun k => not_congr (make_root P m (k,P.s)).symm)
    ((Equiv.subtypeEquivRight fun k => (make_root P m (k,P.s)).symm).prodCongr (Equiv.refl _))

/-- The origins of the wires. -/
def lift : Atomic.Origin P Q →
    Token P.ι ⊕ ((make d P.d m).hits (home P.x) P.s) × Token Q.ι
  | .inl u => .inl u
  | .inr (k,v) => .inr (⟨k.val,(make_root P m (k.val,P.s)).mpr k.property⟩,v)

lemma origin_slot (w : Atomic.Ends P Q) :
    origin (make d' Q.d m') ((make d P.d m).hits (home P.x) P.s) (home Q.x)
      (slot P Q m m' w.1,w.2) = lift P Q m (proj P Q w) := by
  rcases w with ⟨k|⟨k,v⟩,b⟩
  · rfl
  · by_cases e : Q.atRoot (v,b)
    · rw [show proj P Q (.inr (k,v),b) = .inl (k.val,b) from Atomic.proj_hit k e]
      exact origin_moved (X:=make d P.d m) (Y:=make d' Q.d m') (v:=(v,b))
        ⟨k.val,(make_root P m (k.val,P.s)).mpr k.property⟩ ((make_root Q m' (v,b)).mpr e)
    · rw [show proj P Q (.inr (k,v),b) = .inr (k,(v,b)) from Atomic.proj_cp k e]
      exact origin_kept (X:=make d P.d m) (Y:=make d' Q.d m') (v:=(v,b))
        ⟨k.val,(make_root P m (k.val,P.s)).mpr k.property⟩ (mt (make_root Q m' (v,b)).mp e)

variable {P Q}

/-- **The composition of G7e at a literal cut is the insertion of the dressed proofs.** -/
theorem insert_worn (h : Atomic.Frame P Q Ω) (ok : Allowed P Q)
    (g : Facing (dressSeq E P.Γ) (dressSeq E' Q.Γ) (dressSeq F Ω) (home P.x) (home Q.x) (P.a+1) P.s) :
    Worn ((make d P.d m).insert (make d' Q.d m') g) (compose h ok) := by
  let N := (make d P.d m).insert (make d' Q.d m') g
  let e := slot P Q m m'
  have loc (w : Atomic.Ends P Q) : N.loc (e w.1,w.2) =
      Sum.elim (make d P.d m).loc (fun q => (make d' Q.d m').loc q.2) (lift P Q m (proj P Q w)) :=
    congrArg _ (origin_slot P Q m m' w)
  have adj (w v : Atomic.Ends P Q) : N.C.Adj (e w.1,w.2) (e v.1,v.2) ↔ (graphOf P Q).Adj w v := by
    change (Hughes.Linking.sheet _ _ _).Adj (origin _ _ _ (slot P Q m m' w.1,w.2))
      (origin _ _ _ (slot P Q m m' v.1,v.2)) ↔ rel P Q _ _
    rw [origin_slot P Q m m' w,origin_slot P Q m m' v]
    rcases proj P Q w with u|⟨k,u⟩ <;> rcases proj P Q v with v|⟨l,v⟩
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · refine and_congr ?_ Iff.rfl
      constructor
      · intro e
        have := congrArg (fun q : (make d P.d m).hits (home P.x) P.s => q.val) e
        exact Subtype.ext this
      · rintro rfl; rfl
  have place (x : Verts P Q) : N.loc (e x.1.1,x.1.2) = spot (h.tip x) := by
    rw [loc]
    cases k : proj P Q x.1 with
    | inl u =>
      have l := (live_left k).mp x.2
      rw [h.left_tip k l]
      exact make_at P.d m l
    | inr q =>
      have l := (live_right k).mp x.2
      rw [h.right_tip k l]
      exact make_at Q.d m' l
  refine ⟨Wear.of (L:=N) (X:=compose h ok) (fun x => (e x.1.1,x.1.2)) ?_ ?_ ?_ ?_ place⟩
  · intro x y k
    have k : (e x.1.1,x.1.2) = (e y.1.1,y.1.2) := k
    exact Subtype.ext (Prod.ext (e.injective (congrArg Prod.fst k)) (congrArg (fun q => q.2) k))
  · rintro ⟨w,b⟩
    obtain ⟨w,rfl⟩ := e.surjective w
    constructor
    · rintro ⟨z,k⟩
      refine ⟨⟨(w,b),(live_proj (w,b)).mpr ?_⟩,rfl⟩
      have k := (congrArg Prod.fst (loc (w,b))).symm.trans k
      generalize proj P Q (w,b) = o at k
      rcases o with u|⟨_,u⟩
      · exact make_home P.d m k
      · exact make_home Q.d m' k
    · rintro ⟨x,k⟩
      exact ⟨(h.tip x).z,congrArg Prod.fst ((congrArg N.loc k.symm).trans (place x))⟩
  · exact fun x y => adj x.1 y.1
  · exact fun x y => ⟨fun k => e.injective k,fun k => congrArg e k⟩

end Insert

/-! ## Keeping one proof -/

section Rest

variable {L : Linking (dressSeq E Γ)} (g : Within (dressSeq E Γ) (dressSeq F Ω) (home i))

/-- If X misses i, no link goes. -/
lemma rest_all (w : Wear L X) (b : Blank X i) (u : Token L.ι) : (L.loc u).1 ≠ home i := by
  intro e
  have l := w.loc ⟨u,i,e⟩
  rw [l] at e
  exact b _ (home_inj.mp e)

/-- The vertices of both linkings. -/
def body (all : ∀ u, (L.loc u).1 ≠ home i) : Body (L.rest (home i) g) ≃ Body L where
  toFun u := ⟨(u.1.1.val,u.1.2),u.2⟩
  invFun u := ⟨(⟨u.1.1,fun b => all (u.1.1,b)⟩,u.1.2),u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **To keep a proof with an unused port is to keep its links.** -/
theorem rest_worn (h : Worn L X) (b : Blank X i) : Worn (L.rest (home i) g) Z ↔ Keeps X Z := by
  obtain ⟨w⟩ := h
  have all := rest_all w b
  let β := body g all
  have loc (u : Body (L.rest (home i) g)) : (L.rest (home i) g).loc u.1 = L.loc (β u).1 := rfl
  -- the two targets agree at the roots of X
  have root (x : X.W) : Ω (X.h x).z = Γ (X.h x).z := by
    have n : home (X.h x).z ≠ home i := fun e => b x (home_inj.mp e)
    have live : dressSeq E Γ (home (X.h x).z) ≠ none := by
      rw [dress_home,(X.h x).live]; simp
    have := g n live
    rw [dress_home,dress_home] at this
    exact Option.map_injective dress_inj this
  constructor
  · rintro ⟨v⟩
    refine ⟨(w.e.symm.trans β.symm).trans v.e,fun x y => ?_,fun x y => ?_,fun x => ?_⟩
    · change _ ↔ Z.C.Adj (v.e (β.symm (w.e.symm x))) (v.e (β.symm (w.e.symm y)))
      rw [← v.adj]
      change _ ↔ L.C.Adj (w.e.symm x).1 (w.e.symm y).1
      rw [w.adj,w.e.apply_symm_apply,w.e.apply_symm_apply]
    · change _ ↔ Z.colouring.r (v.e (β.symm (w.e.symm x))) (v.e (β.symm (w.e.symm y)))
      rw [← v.col]
      have : ((β.symm (w.e.symm x)).1.1 = (β.symm (w.e.symm y)).1.1) ↔
          (w.e.symm x).1.1 = (w.e.symm y).1.1 := Subtype.ext_iff
      rw [this,w.col,w.e.apply_symm_apply,w.e.apply_symm_apply]
    · have l : spot (Z.h (v.e (β.symm (w.e.symm x)))) = spot (X.h x) := by
        rw [← v.loc,loc,β.apply_symm_apply,w.loc,w.e.apply_symm_apply]
      have z := home_inj.mp (congrArg Prod.fst l)
      refine ⟨z,?_,congrArg Prod.snd l⟩
      have a := (Z.h (v.e (β.symm (w.e.symm x)))).live
      rw [z,root,(X.h x).live] at a
      exact (Option.some.inj a).symm
  · rintro ⟨e,adj,col,site⟩
    refine ⟨⟨(β.trans w.e).trans e,fun u v => ?_,fun u v => ?_,fun u => ?_⟩⟩
    · exact (w.adj (β u) (β v)).trans (adj _ _)
    · exact Subtype.ext_iff.trans ((w.col (β u) (β v)).trans (col _ _))
    · rw [loc,w.loc]
      obtain ⟨z,_,p⟩ := site (w.e (β u))
      exact Prod.ext (congrArg home z.symm) p.symm

end Rest

end PWS.LKStar.Units.Structural.G13.Proc
