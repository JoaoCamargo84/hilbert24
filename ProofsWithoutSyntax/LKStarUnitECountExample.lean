import ProofsWithoutSyntax.LKStarUnitETables

/-! G7e. All results of two cuts on ⊤ ∧ p against ⊥ ∨ ¬p.

`guarded_mix` and `nested_copies` give results of these cuts. Here every
result is compared with them. The rows of any calculation have known
numbers of copies, by `guard_calculation` and the linear bound. A sound row
with these numbers is one of the listed rows up to the names of its wires.
The first cut has two results and the second one has one, in full LK and
in LK*W. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Collapse collapse_self collapse_exists
  unitOK_plain)
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {Γ Δ Ω : ASeq} {zs ws : List Addr} {l m : Rows} {x y : Slot} {A B : Formula}
  {X : Annals Γ} {Y : Annals Δ} {Z U V : Annals Ω} {i j z : Addr} {g h : Addr → Slot}

namespace Examples

/-! ## The ports -/

lemma guard_tally (i j : ℕ) (π : Path) : (guard i j).tally π =
    match π with
    | [] => 1
    | _ :: π => if π = [] then 1 else 0 := by
  rw [tally_join]
  rcases π with _|⟨_|_,π⟩
  · rfl
  · exact tally_truth i π
  · exact tally_atom 0 false j π

lemma default_tally (i : ℕ) (π : Path) : (default i).tally π =
    if π = [true] then 1 else 0 := by
  rw [tally_par]
  rcases π with _|⟨_|_,π⟩
  · rfl
  · simp
  · simpa using tally_atom 0 true i π

lemma guard_linear (e : x.tally = (guard 1 2).tally) : Linear x := by
  intro π
  rw [e,guard_tally]
  rcases π with _|⟨_,π⟩
  · exact le_rfl
  · dsimp only; split <;> simp

lemma default_linear (e : x.tally = (default 0).tally) : Linear x := by
  intro π
  rw [e,default_tally]
  split <;> simp

/-- The receiving port is ⊥ ∨ v, where v has one wire. -/
lemma default_port (t : x.ty = disj bot P.dual) (e : x.tally = (default 0).tally) :
    ∃ v : Slot, x = par (gap bot) v ∧ v.ty = lit 0 (!false) ∧ v.tally [] = 1 := by
  obtain ⟨u,v,tu,tv,rfl⟩ := split_par t
  obtain rfl := bot_gap tu
  refine ⟨v,rfl,tv,?_⟩
  have := congrFun e [true]
  rw [tally_par,default_tally] at this
  simpa using this

/-! ## A mixed axiom, erased or kept -/

abbrev mixPlaces : List Addr := [[0],[1],[2],[3]]

/-- Every result of the cut in `guarded_mix` is one of its two results. -/
theorem guarded_only (a : Check X [port,[0],[1],[2]] (guard 1 2 :: start))
    (b : Check Y [port,[3]] [default 0,pp 0]) (f : Frame Γ Δ Ω port port (conj top P))
    (c : Check U mixPlaces (lost ++ [pp 0])) (d : Check V mixPlaces (kept ++ [pp 1]))
    (r : Reduce f X Y Z) : U.toData.Iso Z.toData ∨ V.toData.Iso Z.toData := by
  obtain ⟨zs,ws,g,h,r,ez,ew,G,H,K,k⟩ := reduce_tables f (by simp [rank]) r
  obtain ⟨tg,ng⟩ := a.same (G _ a.enum)
  obtain ⟨th,nh⟩ := b.same (H _ b.enum)
  obtain ⟨vr,sr⟩ := K _ c.enum
  have tr : ctx (mixPlaces.map r) = ctx (lost ++ [pp 0]) :=
    List.map_injective_iff.mpr (Option.some_injective _) (vr.1.symm.trans c.view.1)
  have g₀ : (g port).tally = (guard 1 2).tally := tally_at ng 0 rfl rfl
  have g₁ : (g [0]).tally = (qp 0).tally := tally_at ng 1 rfl rfl
  have g₂ : (g [1]).tally = (qn 0).tally := tally_at ng 2 rfl rfl
  have g₃ : (g [2]).tally = (pn 2).tally := tally_at ng 3 rfl rfl
  have h₀ : (h port).tally = (default 0).tally := tally_at nh 0 rfl rfl
  have h₁ : (h [3]).tally = (pp 0).tally := tally_at nh 1 rfl rfl
  have t₀ : (g port).ty = conj top P := type_at tg 0 rfl rfl
  have t₁ : (h port).ty = disj bot P.dual := type_at th 0 rfl rfl
  -- the numbers of copies in the result
  obtain ⟨below,_⟩ := linear_calculation k (by rw [t₀,t₁]; rfl) (guard_linear g₀)
    (default_linear h₀)
  obtain ⟨v,e,tv,hv⟩ := default_port t₁ h₀
  rw [e] at k
  have hx : (g port).val ≠ none := by
    obtain ⟨u,hu⟩ := hit_of g₀
    rw [hu]; simp [Cell.val]
  obtain ⟨_,once⟩ := guard_calculation k t₀ tv hx hv (by rw [g₀,guard_tally,guard_tally]; rfl)
  have once := once (by rw [g₀,guard_tally])
  have in₀ (z : Addr) (n : z ≠ port) (m : z ∈ [port,[0],[1],[2]]) : z ∈ zs :=
    (tail_enum ez z).mpr ⟨n,(a.enum.2 z).mp m⟩
  have in₁ : [3] ∈ ws := (tail_enum ew _).mpr ⟨by decide,(b.enum.2 _).mp (by simp)⟩
  have one (a i : ℕ) (b : Bool) : (hit (atom a b i)).tally [] = 1 := by rw [tally_atom]; rfl
  have r₀ : (r [0]).tally [] ≤ 1 :=
    (below_map below (in₀ _ (by decide) (by simp)) []).trans (by rw [g₁,one])
  have r₁ : (r [1]).tally [] ≤ 1 :=
    (below_map below (in₀ _ (by decide) (by simp)) []).trans (by rw [g₂,one])
  have r₂ : (r [2]).tally [] ≤ 1 :=
    (below_map below (in₀ _ (by decide) (by simp)) []).trans (by rw [g₃,one])
  have r₃ : (r [3]).tally [] = 1 := by
    have := tally_map (n:=1) (once.trans (times_one _).symm) in₁
    rw [this,h₁,Pi.smul_apply,one]; rfl
  -- the four rows of the result
  obtain ⟨w,e₃⟩ := lit_one (type_at tr 3 rfl rfl : (r [3]).ty = lit 0 false) r₃
  have rows : mixPlaces.map r = [r [0],r [1],r [2],r [3]] := rfl
  rw [rows] at vr sr
  obtain ⟨name,nm,mate⟩ := sr.mates
  have lit_name {a i : ℕ} {b : Bool} (m : hit (atom a b i) ∈ [r [0],r [1],r [2],r [3]]) :
      name i = some a := (nm _ m (atom a b i) rfl).atom_name
  have nw : name w = some 0 := lit_name (b:=false) (by simp [e₃])
  -- the partner of a wire at each of the four rows
  have inside {i a : ℕ} {b : Bool} {z : Addr} (m : z ∈ mixPlaces) (e : r z = hit (atom a b i)) :
      name i = some a ∧ (i,!b) ∈ ends [r [0],r [1],r [2],r [3]] := by
    have m : hit (atom a b i) ∈ [r [0],r [1],r [2],r [3]] := by
      rw [← rows,← e]; exact List.mem_map_of_mem m
    have n := lit_name m
    exact ⟨n,mate i b (by rw [n]; simp) (ends_mem m (by rw [ink_atom]; simp))⟩
  have clash {i j : ℕ} (p : name i = some 1) (q : name j = some 0) : i ≠ j := by
    rintro rfl; rw [p] at q; cases q
  have mw := (inside (by simp) e₃).2
  rcases lit_few (type_at tr 2 rfl rfl : (r [2]).ty = lit 0 true) r₂ with e₂|⟨n₂,e₂⟩
  · -- p needs a partner, and only [2] has one
    exfalso
    rcases lit_few (type_at tr 1 rfl rfl : (r [1]).ty = lit 1 true) r₁ with e₁|⟨n₁,e₁⟩ <;>
    rcases lit_few (type_at tr 0 rfl rfl : (r [0]).ty = lit 1 false) r₀ with e₀|⟨n₀,e₀⟩ <;>
    simp [e₀,e₁,e₂,e₃,ends_none,ink_gap,ink_atom] at mw
    all_goals exact clash (inside (by simp) e₁).1 nw mw.symm
  have m₂ : name n₂ = some 0 := (inside (by simp) e₂).1
  rcases lit_few (type_at tr 1 rfl rfl : (r [1]).ty = lit 1 true) r₁ with e₁|⟨n₁,e₁⟩ <;>
  rcases lit_few (type_at tr 0 rfl rfl : (r [0]).ty = lit 1 false) r₀ with e₀|⟨n₀,e₀⟩ <;>
  simp [e₀,e₁,e₂,e₃,ends_none,ink_gap,ink_atom] at mw
  · -- the axiom on q is erased
    subst mw
    left
    obtain ⟨φ,ψ,hφ,hψ,e⟩ := rename_to (L:=[w]) (by simp)
    have e : φ 0 = ψ w := e 0 w rfl
    rw [e₀,e₁,e₂,e₃] at vr
    refine c.view.iso_of vr hφ hψ ?_
    change [gap Q,gap Q.dual,pn (φ 0),pp (φ 0)] = [gap Q,gap Q.dual,pn (ψ w),pp (ψ w)]
    rw [e]
  · obtain ⟨p,q⟩ := inside (by simp) e₀
    simp [e₀,e₁,e₂,e₃,ends_none,ink_gap,ink_atom] at q
    exact (clash p m₂ q).elim
  · obtain ⟨p,q⟩ := inside (by simp) e₁
    simp [e₀,e₁,e₂,e₃,ends_none,ink_gap,ink_atom] at q
    exact (clash p nw q).elim
  · -- the axiom on q is kept
    obtain ⟨p,q⟩ := inside (by simp) e₀
    simp [e₀,e₁,e₂,e₃,ends_none,ink_atom] at q
    have o₁ := q.resolve_left (clash p m₂)
    have o₂ := mw.resolve_right (clash (inside (by simp) e₁).1 nw).symm
    subst o₁; subst o₂
    right
    obtain ⟨φ,ψ,hφ,hψ,e⟩ := rename_to (L:=[n₀,w]) (by simp [clash p nw])
    have e₀' : φ 0 = ψ n₀ := e 0 n₀ rfl
    have e₁' : φ 1 = ψ w := e 1 w rfl
    rw [e₀,e₁,e₂,e₃] at vr
    refine d.view.iso_of vr hφ hψ ?_
    change [qp (φ 0),qn (φ 0),pn (φ 1),pp (φ 1)] = [qp (ψ n₀),qn (ψ n₀),pn (ψ w),pp (ψ w)]
    rw [e₀',e₁']

/-! ## A copied guard -/

abbrev copyPlaces : List Addr := [[0],[1],[2]]
abbrev copied : Rows := [nn 0 1,two 0 0 1,tt₂ 2 3]

lemma guard_gain (i j : ℕ) : (guard i j).gain = 1 := by
  rw [gain_join,gain_truth,gain_atom]; rfl

lemma nn_gain (i j : ℕ) : (nn i j).gain = -1 := by
  rw [gain_join,gain_atom,gain_atom]; rfl

lemma twice_gain : twice.gain = 2 := by
  have h : twice.gain = (guard 0 1).gain + (guard 2 3).gain := AddCell.gain twice_add
  rw [h,guard_gain,guard_gain]; rfl

lemma twice_tally (π : Path) : twice.tally π = 2 * (guard 0 1).tally π := by
  have h : twice.tally π = (guard 0 1).tally π + (guard 2 3).tally π := AddCell.tally twice_add π
  rw [h,guard_tally,guard_tally,two_mul]

/-- Every result of the cut in `nested_copies` is the result given there. -/
theorem nested_only (a : Check X [port,[0]] [twice,nn 1 3])
    (b : Check Y [port,[1],[2]] (default 0 :: right)) (f : Frame Γ Δ Ω port port (conj top P))
    (c : Check U copyPlaces copied) (r : Reduce f X Y Z) : U.toData.Iso Z.toData := by
  obtain ⟨zs,ws,g,h,r,ez,ew,G,H,K,k⟩ := reduce_tables f (by simp [rank]) r
  obtain ⟨tg,ng⟩ := a.same (G _ a.enum)
  obtain ⟨th,nh⟩ := b.same (H _ b.enum)
  obtain ⟨vr,sr⟩ := K _ c.enum
  have tr : ctx (copyPlaces.map r) = ctx copied :=
    List.map_injective_iff.mpr (Option.some_injective _) (vr.1.symm.trans c.view.1)
  have g₀ : (g port).tally = twice.tally := tally_at ng 0 rfl rfl
  have g₁ : (g [0]).tally = (nn 1 3).tally := tally_at ng 1 rfl rfl
  have h₀ : (h port).tally = (default 0).tally := tally_at nh 0 rfl rfl
  have h₁ : (h [1]).tally = (pp 0).tally := tally_at nh 1 rfl rfl
  have h₂ : (h [2]).tally = (tt 1).tally := tally_at nh 2 rfl rfl
  have t₀ : (g port).ty = conj top P := type_at tg 0 rfl rfl
  have t₁ : (h port).ty = disj bot P.dual := type_at th 0 rfl rfl
  -- the premise holding ⊤ ∧ p has no Mix
  have one : credit ((g port,true) :: quiet (zs.map g)) = 1 := by
    rw [credit_table true ez a.enum]
    change (g port).gain + ((g [0]).gain + 0) = 1
    rw [gain_congr (y:=twice) t₀ g₀,gain_congr (y:=nn 1 3) (type_at tg 1 rfl rfl) g₁,
      twice_gain,nn_gain]
    rfl
  obtain ⟨v,e,tv,hv⟩ := default_port t₁ h₀
  rw [e] at k
  have hx : (g port).val ≠ none := by
    obtain ⟨u,hu⟩ := hit_of g₀
    rw [hu]; simp [Cell.val]
  obtain ⟨both,_⟩ := guard_calculation k t₀ tv hx hv
    (by rw [g₀,twice_tally,twice_tally,guard_tally,guard_tally]; rfl)
  obtain ⟨n₁,n₂⟩ := both one
  rw [g₀,twice_tally,guard_tally] at n₂
  have in₀ : [0] ∈ zs := (tail_enum ez _).mpr ⟨by decide,(a.enum.2 _).mp (by simp)⟩
  have in₁ : [1] ∈ ws := (tail_enum ew _).mpr ⟨by decide,(b.enum.2 _).mp (by simp)⟩
  have in₂ : [2] ∈ ws := (tail_enum ew _).mpr ⟨by decide,(b.enum.2 _).mp (by simp)⟩
  have r₀ : (r [0]).tally = (nn 1 3).tally := by
    rw [tally_map (n:=1) (n₁.trans (times_one _).symm) in₀,one_smul,g₁]
  have r₁ : (r [1]).tally [] = 2 := by
    rw [tally_map n₂ in₁,h₁,Pi.smul_apply,tally_atom]; rfl
  have r₂ : (r [2]).tally [] = 2 := by
    rw [tally_map n₂ in₂,h₂,Pi.smul_apply,tally_truth]; rfl
  -- the three rows of the result
  obtain ⟨u,w,tu,tw,e₀⟩ := conj_one
    (type_at tr 0 rfl rfl : (r [0]).ty = conj P.dual P.dual) (by rw [r₀,tally_join])
  obtain ⟨i,hu⟩ := lit_one (x:=hit u) (a:=0) (s:=true) tu (by
    have := congrFun r₀ [false]
    rw [e₀,tally_join,tally_join] at this
    exact this.trans (show (hit (atom 0 true 1)).tally [] = 1 by rw [tally_atom]; rfl))
  obtain ⟨j,hw⟩ := lit_one (x:=hit w) (a:=0) (s:=true) tw (by
    have := congrFun r₀ [true]
    rw [e₀,tally_join,tally_join] at this
    exact this.trans (show (hit (atom 0 true 3)).tally [] = 1 by rw [tally_atom]; rfl))
  have e₀ : r [0] = nn i j := by rw [e₀,Cell.hit.inj hu,Cell.hit.inj hw]
  obtain ⟨c₁,c₂,e₁⟩ := lit_two (type_at tr 1 rfl rfl : (r [1]).ty = lit 0 false) r₁
  obtain ⟨d₁,d₂,e₂⟩ := top_two (type_at tr 2 rfl rfl : (r [2]).ty = top) r₂
  have rows : copyPlaces.map r = [nn i j,two 0 c₁ c₂,tt₂ d₁ d₂] := by
    change [r [0],r [1],r [2]] = _
    rw [e₀,e₁,e₂]; rfl
  rw [rows] at vr sr
  obtain ⟨name,nm,mate⟩ := sr.mates
  have ni : name i = some 0 := ((nm (nn i j) (by simp)).and.1 _ rfl).atom_name
  have nj : name j = some 0 := ((nm (nn i j) (by simp)).and.2 _ rfl).atom_name
  have n₃ : name d₁ = none := ((Named.sum (C:=top) (s:=(truth d₁).2) (t:=(truth d₂).2)
    (nm (tt₂ d₁ d₂) (by simp))).1 _ rfl).truth_name
  have n₄ : name d₂ = none := ((Named.sum (C:=top) (s:=(truth d₁).2) (t:=(truth d₂).2)
    (nm (tt₂ d₁ d₂) (by simp))).2 _ rfl).truth_name
  have E : ends [nn i j,two 0 c₁ c₂,tt₂ d₁ d₂] = {(i,true)} + {(j,true)} +
      ({(c₁,false)} + {(c₂,false)} + ({(d₁,false)} + {(d₂,false)} + 0)) := by
    rw [ends_cons,ends_cons,ends_cons,ends_none,ink_and,ink_atom,ink_atom]
    exact congrArg₂ (fun s t => _ + (s + (t + 0)))
      ((ink_plus P _ _).trans (congrArg₂ (· + ·) (ink_atom 0 false c₁) (ink_atom 0 false c₂)))
      ((ink_plus top _ _).trans (congrArg₂ (· + ·) (ink_truth d₁) (ink_truth d₂)))
  have mi := mate i true (by rw [ni]; simp) (by rw [E]; simp)
  have mj := mate j true (by rw [nj]; simp) (by rw [E]; simp)
  have nd := sr.nd
  rw [E] at mi mj nd
  have clash {i d : ℕ} (p : name i = some 0) (q : name d = none) : i ≠ d := by
    rintro rfl; rw [p] at q; cases q
  simp [clash ni n₃,clash ni n₄,clash nj n₃,clash nj n₄] at mi mj nd
  have same : two 0 c₁ c₂ = two 0 i j := by
    have flip : two 0 j i = two 0 i j :=
      congrArg (fun s : Expansion ℕ => hit ⟨P,s⟩) (exp_ext (add_comm ..))
    rcases mi with rfl|rfl <;> rcases mj with rfl|rfl
    · exact (nd.2.2.2 rfl).elim
    · rfl
    · exact flip
    · exact (nd.2.2.2 rfl).elim
  rw [same] at vr
  obtain ⟨φ,ψ,hφ,hψ,e⟩ := rename_to (L:=[i,j,d₁,d₂]) (by
    simp [nd.2.2.2,nd.1.2.2,clash ni n₃,clash ni n₄,clash nj n₃,clash nj n₄])
  have a₀ : φ 0 = ψ i := e 0 i rfl
  have a₁ : φ 1 = ψ j := e 1 j rfl
  have a₂ : φ 2 = ψ d₁ := e 2 d₁ rfl
  have a₃ : φ 3 = ψ d₂ := e 3 d₂ rfl
  refine c.view.iso_of vr hφ hψ ?_
  change [nn (φ 0) (φ 1),two 0 (φ 0) (φ 1),tt₂ (φ 2) (φ 3)] =
    [nn (ψ i) (ψ j),two 0 (ψ i) (ψ j),tt₂ (ψ d₁) (ψ d₂)]
  rw [a₀,a₁,a₂,a₃]

/-! ## The exact numbers of results -/

/-- The cut of `guarded_mix` has exactly two results, with 2 and 4
vertices. This holds in full LK and in LK*W. -/
theorem guarded_mix_classes : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port (conj top P))
    (X : Annals Γ) (Y : Annals Δ) (Z W : Annals Ω),
      Check X [port,[0],[1],[2]] (guard 1 2 :: start) ∧ Check Y [port,[3]] [default 0,pp 0] ∧
      WeakImage X ∧ WeakImage Y ∧ Nat.card Z.W = 2 ∧ Nat.card W.W = 4 ∧
      (∀ V, Reduce f X Y V ↔ Z.toData.Iso V.toData ∨ W.toData.Iso V.toData) ∧
      (∀ V, WeakReduce f X Y V ↔ Z.toData.Iso V.toData ∨ W.toData.Iso V.toData) ∧
      (cutClasses @Reduce f X Y).ncard = 2 ∧ (cutClasses @WeakReduce f X Y).ncard = 2 := by
  obtain ⟨X,a⟩ := checked (zs:=[port,[0],[1],[2]]) (l:=guard 1 2 :: start)
    ⟨by decide,by simp,rfl⟩ mixed_sound
  obtain ⟨Y,b⟩ := checked (zs:=[port,[3]]) (l:=[default 0,pp 0]) ⟨by decide,by simp,rfl⟩
    default_sound
  have k : Positions ([[0],[1],[2]] ++ [[3]]) (start ++ [pp 0]) := ⟨by decide,by simp,rfl⟩
  obtain ⟨t,e,g⟩ := k.target
  have f := list_frame (A:=conj top P) a.enum b.enum e a.view.1 b.view.1 g rfl rfl
  obtain ⟨Z,c,r⟩ := cut_rows a b f t e erase_axiom
  obtain ⟨W,d,s⟩ := cut_rows a b f t e keep_axiom
  have cz : Nat.card Z.W = 2 := c.size.trans (by decide)
  have cw : Nat.card W.W = 4 := d.size.trans (by decide)
  have full (V) : Reduce f X Y V ↔ Z.toData.Iso V.toData ∨ W.toData.Iso V.toData := by
    refine ⟨guarded_only a b f c d,?_⟩
    rintro (o|o)
    · exact r.map (iso_refl _) (iso_refl _) o
    · exact s.map (iso_refl _) (iso_refl _) o
  have n : ¬ Z.toData.Iso W.toData := by
    rintro ⟨m,_⟩
    have := Nat.card_congr m
    change Nat.card Z.W = Nat.card W.W at this
    omega
  have self {U : Annals (board ([[0],[1],[2]] ++ [[3]]) (ctx (start ++ [pp 0])))} (j : JoinOK U)
      (u : UnitOK U) : Collapse U U :=
    (collapse_self ((unitOK_plain j).mp u)).mpr (iso_refl _)
  have weak := weak_results full (self c.images.graph (c.unit (by decide)).2)
    (self d.images.graph (d.unit (by decide)).2)
  have ux : UnitOK X := a.plain (by
    intro v m p h
    simp only [live,List.filterMap_cons,List.filterMap_nil,Cell.val,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact guard_panels h
    all_goals exact h.elim)
  exact ⟨_,_,_,f,X,Y,Z,W,a,b,a.images.weak.mpr ux,b.images.weak.mpr (b.unit (by decide)).2,
    cz,cw,full,weak,two_results full n,two_results weak n⟩

private abbrev firsts : Set ℕ := {0,1,2}

private lemma choice : Chooses firsts copied := by
  intro v m
  simp only [live,List.filterMap_cons,Cell.val,List.filterMap_nil,List.mem_cons,
    List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · refine ⟨?_,fun p h => by simp [panels,Perm.andVal,atom] at h⟩
    rintro i ⟨t,m,h⟩
    obtain rfl := Multiset.mem_singleton.mp
      (show t ∈ ({(Expansion.one 0,Expansion.one 1)} : Multiset _) from m)
    rcases h with h|h
    · obtain rfl := Multiset.mem_singleton.mp (show i ∈ ({0} : Multiset ℕ) from h)
      simp
    · obtain rfl := Multiset.mem_singleton.mp (show i ∈ ({1} : Multiset ℕ) from h)
      simp
  · refine ⟨fun i h => ?_,fun p h => by simp [panels] at h⟩
    have h : i ∈ ({0} + {1} : Multiset ℕ) := h
    simp only [Multiset.mem_add,Multiset.mem_singleton] at h
    rcases h with rfl|rfl <;> simp
  · refine ⟨fun i h => by simp [literals] at h,?_⟩
    intro p h
    obtain rfl : p = ({2} + {3} : Multiset ℕ) := h
    refine ⟨2,by simp,?_⟩
    rintro i ⟨m,k⟩
    simp only [Multiset.mem_add,Multiset.mem_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at m k
    omega

private lemma sliced : Slices firsts copied [nn 0 1,two 0 0 1,tt 2] := by
  have wire (b : Bool) {i : ℕ} (h : i ∈ firsts) :
      Slice firsts (hit (atom 0 b i)) (hit (atom 0 b i)) := by
    have k := Slice.lit (K:=firsts) 0 b i
    rwa [ite_eq_left h] at k
  have zero : (0:ℕ) ∈ firsts := by simp
  have one : (1:ℕ) ∈ firsts := by simp
  have first : Slice firsts (tt 2) (tt 2) := by
    have k := Slice.one (K:=firsts) 2
    rwa [ite_eq_left (by simp)] at k
  have second : Slice firsts (tt 3) (gap top) := by
    have k := Slice.one (K:=firsts) 3
    rwa [ite_eq_right (by simp)] at k
  exact .cons (.tensor (wire true zero) (wire true one))
    (.cons (.plus (.plus P _ _) (.plus P _ _) (wire false zero) (wire false one))
    (.cons (.plus (.plus top _ _) (.right _) first second) .nil))

/-- The cut of `nested_copies` has exactly one result in each calculus. The
result of full LK has 6 vertices, two of them over the residual ⊤. The
result of LK*W is its collapse and has 5 vertices. -/
theorem nested_copies_classes : ∃ (Γ Δ Ω : ASeq) (f : Frame Γ Δ Ω port port (conj top P))
    (X : Annals Γ) (Y : Annals Δ) (U V : Annals Ω),
      Check X [port,[0]] [twice,nn 1 3] ∧ Check Y [port,[1],[2]] (default 0 :: right) ∧
      WeakImage X ∧ WeakImage Y ∧ Nat.card U.W = 6 ∧ Nat.card V.W = 5 ∧ Collapse U V ∧
      (∀ Z, Reduce f X Y Z ↔ U.toData.Iso Z.toData) ∧
      (∀ Z, WeakReduce f X Y Z ↔ V.toData.Iso Z.toData) ∧
      (cutClasses @Reduce f X Y).ncard = 1 ∧ (cutClasses @WeakReduce f X Y).ncard = 1 := by
  obtain ⟨X,a⟩ := checked (zs:=[port,[0]]) (l:=[twice,nn 1 3]) ⟨by decide,by simp,rfl⟩
    twice_sound
  obtain ⟨Y,b⟩ := checked (zs:=[port,[1],[2]]) (l:=default 0 :: right)
    ⟨by decide,by simp,rfl⟩ right_sound
  have k : Positions ([[0]] ++ [[1],[2]]) ([nn 1 3] ++ right) := ⟨by decide,by simp,rfl⟩
  obtain ⟨t,e,g⟩ := k.target
  have f := list_frame (A:=conj top P) a.enum b.enum e a.view.1 b.view.1 g rfl rfl
  obtain ⟨U,c,r⟩ := cut_rows a b f t e copying_guard
  have so : Sound [nn 0 1,two 0 0 1,tt 2] := choice.sound sliced c.sound
  obtain ⟨V,v,jv⟩ := realize t.inc e (l:=[nn 0 1,two 0 0 1,tt 2]) g so
  have d : Check V ([[0]] ++ [[1],[2]]) [nn 0 1,two 0 0 1,tt 2] := ⟨t,e,v,so,images t jv⟩
  have o : Collapse U V := (collapse_forest t.inc e c.view c.sound).mpr
    ⟨firsts,_,choice,sliced,v⟩
  have full (Z) : Reduce f X Y Z ↔ U.toData.Iso Z.toData :=
    ⟨nested_only a b f c,r.map (iso_refl _) (iso_refl _)⟩
  have weak := weak_result full o
  have ux : UnitOK X := a.plain (by
    intro v m p h
    simp only [live,List.filterMap_cons,List.filterMap_nil,Cell.val,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · obtain ⟨w,m,h⟩ := h
      rcases Multiset.mem_add.mp m with m|m
      · exact guard_panels ⟨w,m,h⟩
      · exact guard_panels ⟨w,m,h⟩
    · obtain ⟨w,_,h|h⟩ := h
      all_goals exact h.elim)
  have uy : UnitOK Y := by
    have ye := b.size
    have yw := b.colours
    rw [PWS.LKStar.Units.Image.vertex_count] at ye
    have e₁ : (ends (default 0 :: right)).card = 3 := by decide
    have e₂ : (wires (default 0 :: right)).card = 2 := by decide
    rw [e₁] at ye
    rw [e₂] at yw
    exact (unitOK_plain b.images.graph).mpr (plain_of_one (by omega))
  exact ⟨_,_,_,f,X,Y,U,V,a,b,a.images.weak.mpr ux,b.images.weak.mpr uy,c.size.trans (by decide),
    d.size.trans (by decide),o,full,weak,one_result full,one_result weak⟩

end Examples

end PWS.LKStar.Units.Structural.Compound
