import ProofsWithoutSyntax.LKStarUnitECompoundMeasure

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Site Annals JoinOK UnitOK Covers joins pairs singles signing)
open PWS.LKStar.Units.Structural.Image (HasConj HasTensor)

/-! ## Small fixed targets for the regression theorems -/

namespace Examples

open PWS.LKStar.Units.Structural.Atomic (StrongAt)
variable {Γ Δ Ω : ASeq} {zs ws : List Addr} {l m p q : Rows} {x y : Slot}
  {A B : Formula} {X : Annals Γ}

def board : List Addr → Seq → ASeq
  | z::zs,A::t => fun w => if w = z then some A else board zs t w
  | _,_ => fun _ => none

structure Positions (zs : List Addr) (l : Rows) : Prop where
  unique : zs.Nodup
  short : ∀ z ∈ zs, z.length = 1
  length : zs.length = l.length

lemma board_spec (n : zs.Nodup) (len : zs.length = l.length) :
    Enumerates (board zs (ctx l)) zs ∧ FitsAt (board zs (ctx l)) zs l := by
  induction zs generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨⟨n,by simp [board]⟩,rfl⟩
    | cons => cases len
  | cons z zs ih =>
    cases l with
    | nil => cases len
    | cons x l =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp n
      obtain ⟨e,k⟩ := ih v (Nat.succ.inj len)
      have g (w) (m : w ∈ zs) : board (z::zs) (ctx (x::l)) w = board zs (ctx l) w := by
        simp [board,show w ≠ z from fun a => u (a ▸ m)]
      refine ⟨⟨n,?_⟩,?_⟩
      · intro w
        by_cases b : w = z
        · subst w; simp [board]
        simp [board,b,e.2]
      · unfold FitsAt
        rw [List.map_cons,List.map_congr_left g,ctx_cons,List.map_cons]
        exact congrArg₂ List.cons (by simp [board]) k

lemma Positions.target (d : Positions zs l) :
    Target (board zs (ctx l)) ∧ Enumerates (board zs (ctx l)) zs ∧
    FitsAt (board zs (ctx l)) zs l := by
  obtain ⟨e,t⟩ := board_spec d.unique d.length
  exact ⟨⟨fun a b h k r => r.eq_of_length ((d.short a ((e.2 _).mpr h)).trans
    (d.short b ((e.2 _).mpr k)).symm),finite_of_enum e⟩,e,t⟩

abbrev port : Addr := [9]

lemma case_frame (i : Enumerates Γ (port :: zs)) (j : Enumerates Δ (port :: ws))
    (e : Enumerates Ω (zs ++ ws)) (u : FitsAt Γ (port :: zs) (x :: l))
    (v : FitsAt Δ (port :: ws) (y :: m)) (g : FitsAt Ω (zs ++ ws) (l ++ m))
    (a : x.ty = conj A B) (b : y.ty = (conj A B).dual) :
    Frame Γ Δ Ω port port (conj A B) := by
  have c : Γ port = some (conj A B) ∧ zs.map Γ = (ctx l).map some := by
    simpa only [FitsAt,List.map_cons,ctx_cons,a,List.cons.injEq] using u
  have d : Δ port = some (conj A B).dual ∧ ws.map Δ = (ctx m).map some := by
    simpa only [FitsAt,List.map_cons,ctx_cons,b,List.cons.injEq] using v
  rw [FitsAt,List.map_append,ctx_app,List.map_append,← c.2,← d.2] at g
  have h := List.append_inj g (by simp)
  have n := (List.nodup_append.mp e.1).2.2
  refine ⟨c.1,d.1,fun f k => List.map_inj_left.mp h.1 _ ((tail_enum i _).mpr ⟨f,k⟩),
    fun f k => List.map_inj_left.mp h.2 _ ((tail_enum j _).mpr ⟨f,k⟩),?_,?_⟩
  · intro z r t w k
    exact n z ((tail_enum i _).mpr ⟨r,t⟩) z ((tail_enum j _).mpr ⟨w,k⟩) rfl
  · intro z m
    exact (List.mem_append.mp ((e.2 _).mpr m)).imp (tail_enum i _).mp (tail_enum j _).mp

structure Check (X : Annals Γ) (zs : List Addr) (l : Rows) : Prop where
  target : Target Γ
  enum : Enumerates Γ zs
  view : View X zs l
  sound : Sound l
  images : Images X

lemma Check.size (h : Check X zs l) : Nat.card X.W = (ends l).card :=
  h.view.card h.enum.1 h.sound
lemma Check.count (h : Check X zs l) : joins X = weight l :=
  h.view.joins h.target.inc h.enum h.sound
lemma Check.colours (h : Check X zs l) : pairs X + singles X = (wires l).card :=
  h.view.colours h.enum.1
lemma Check.mixes (h : Check X zs l) (a : AllLive l) (k : ℕ) :
    StrongAt X k ↔ (wires l).card = 1 + weight l + k := by
  rw [h.images.count,h.colours,h.count,and_iff_right ((h.view.covered h.enum).mpr a)]

/-- With two vertices of every colour there are no singletons. -/
lemma Check.unit (h : Check X zs l) (e : (ends l).card = 2 * (wires l).card) :
    singles X = 0 ∧ UnitOK X := by
  have a := h.size
  have b := h.colours
  rw [Units.Image.vertex_count] at a
  have z : singles X = 0 := by omega
  exact ⟨z,(Units.Image.unitOK_plain h.images.graph).mpr (Units.Image.plain_of_pairs z)⟩

structure Trial (A B : Formula) (zs ws : List Addr) (x y : Slot) (l m p q : Rows)
    (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω) : Prop where
  first : Check X (port :: zs) (x :: l)
  second : Check Y (port :: ws) (y :: m)
  result : Check Z (zs ++ ws) (p ++ q)
  step : ∃ f : Frame Γ Δ Ω port port (conj A B), Reduce f X Y Z

theorem trial (i : Positions (port :: zs) (x :: l)) (j : Positions (port :: ws) (y :: m))
    (k : Positions (zs ++ ws) (l ++ m))
    (a : x.ty = conj A B) (b : y.ty = (conj A B).dual)
    (s : Sound (x::l)) (t : Sound (y::m)) (r : Calculate forest x l y m p q) :
    ∃ (X : Annals (board (port :: zs) (ctx (x :: l))))
      (Y : Annals (board (port :: ws) (ctx (y :: m))))
      (Z : Annals (board (zs ++ ws) (ctx (l ++ m)))),
      Trial A B zs ws x y l m p q X Y Z := by
  obtain ⟨ai,e,u⟩ := i.target
  obtain ⟨bj,d,v⟩ := j.target
  obtain ⟨ck,h,g⟩ := k.target
  have f := case_frame e d h u v g a b
  obtain ⟨X,U,hx⟩ := realize ai.inc e u s
  obtain ⟨Y,V,hy⟩ := realize bj.inc d v t
  obtain ⟨hp,hq,w⟩ := calculate_safe r (by rw [a,b]) s t
  have eq : ctx (p ++ q) = ctx (l ++ m) := by rw [ctx_app,ctx_app,hp,hq]
  obtain ⟨Z,W,hz⟩ := realize ck.inc h (g.replace eq) w
  rw [← graph_forest] at r
  refine ⟨X,Y,Z,⟨ai,e,U,s,images ai hx⟩,⟨bj,d,V,t,images bj hy⟩,
    ⟨ck,h,W,w,images ck hz⟩,f,?_⟩
  exact (show Large graphs port port X Y Z from ⟨_,_,_,_,_,_,_,_,e,d,U,s,V,t,r,W⟩)

end Examples

end PWS.LKStar.Units.Structural.Compound
