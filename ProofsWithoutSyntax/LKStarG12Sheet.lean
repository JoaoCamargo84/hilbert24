import ProofsWithoutSyntax.LKStarUnitEProgramStore
import ProofsWithoutSyntax.LKStarDerivationUnitLaws

/-!
# b4 · A stored proof as a figure

A sheet is read as a figure: its vertices, edges, colours and places. A list of rows describes a
sheet if it draws this figure. The steps of the cut program are operations on such lists.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token)
open PWS.LKStar.Units (Formula)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq)
open PWS.LKStar.Units.Structural.Wide (Enumerates)
open PWS.LKStar.Units.Image (Annals Site JoinOK)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot ctx blanks live ends Sound View Target FitsAt
  present ctx_app ctx_blanks sound_live live_app live_blanks)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named inks links recs inks_app links_app recs_app
  view_drawn)
open PWS.LKStar.Units.Structural.Gentzen (boundary_of_fit)

variable {Γ : ASeq} {X : Annals Γ} {g h : Sheet} {zs E : List Addr} {l m : Rows} {A : Figure ℕ}

/-- The figure of a sheet. -/
def fig (g : Sheet) : Figure ℕ where
  V := {u // u ∈ g.vs}
  adj u v := g.adj u.1 v.1 = true
  same u v := u.1 = v.1 ∨ g.mate u.1 = some v.1
  spot u := g.site u.1

/-- Mates are stored, and no vertex is its own mate. -/
def Closed (g : Sheet) : Prop := ∀ u ∈ g.vs, ∀ v, g.mate u = some v → v ∈ g.vs ∧ v ≠ u

/-- The rows l describe the sheet g. -/
structure Draws (g : Sheet) (l : Rows) : Prop where
  seq : ctx l = g.seq
  closed : Closed g
  drawn : Drawn (fig g) (l.map Cell.draw)

/-! ## Blank rows at the end -/

lemma draw_blanks {u : Token ℕ} (D : List Formula) : ¬ inks ((blanks D : Rows).map Cell.draw) u := by
  rintro ⟨g,m,k⟩
  obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
  obtain ⟨A,_,rfl⟩ := List.mem_map.mp (show x ∈ D.map Cell.gap from w)
  simp [Cell.draw,PWS.LKStar.Graph.empty,PWS.LKStar.Graph.support] at k

lemma links_blanks {u v : Token ℕ} (D : List Formula) : ¬ links ((blanks D : Rows).map Cell.draw) u v := by
  rintro ⟨g,m,k⟩
  obtain ⟨x,w,rfl⟩ := List.mem_map.mp m
  obtain ⟨A,_,rfl⟩ := List.mem_map.mp (show x ∈ D.map Cell.gap from w)
  simp [Cell.draw,PWS.LKStar.Graph.empty,PWS.LKStar.Graph.Linked] at k

lemma recs_blanks {u : Token ℕ} {s : ℕ × Path} (D : List Formula) :
    ¬ recs ((blanks D : Rows).map Cell.draw) u s := by
  rintro ⟨g,m,k⟩
  exact draw_blanks D ⟨g,List.mem_of_getElem? m,PWS.LKStar.Graph.mem_support.mpr ⟨_,k⟩⟩

theorem drawn_pad (D : List Formula) :
    Drawn A ((l ++ blanks D).map Cell.draw) ↔ Drawn A (l.map Cell.draw) := by
  rw [List.map_append]
  constructor
  · intro h
    refine h.change id (fun u => ?_) (fun u v => ?_) (fun u s r => ⟨s,recs_app.mpr (.inl r),rfl⟩)
    · rw [inks_app,or_iff_left (draw_blanks D)]
    · rw [links_app,or_iff_left (links_blanks D)]
  · intro h
    refine h.change id (fun u => ?_) (fun u v => ?_) (fun u s r => ⟨s,?_,rfl⟩)
    · rw [inks_app,or_iff_left (draw_blanks D)]
    · rw [links_app,or_iff_left (links_blanks D)]
    · rcases recs_app.mp r with r|⟨_,_,r⟩
      · exact r
      · exact (recs_blanks D r).elim

lemma blanks_of (h : ∀ x ∈ l, x.val = none) : l = blanks (ctx l) := by
  induction l with
  | nil => rfl
  | cons x l i =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    cases x with
    | hit => cases a
    | gap A => exact congrArg (List.cons _) (i b)

lemma Draws.low (d : Draws g l) {u : Name} (m : u ∈ g.vs) : g.root u < l.length := by
  obtain ⟨F,d⟩ := d.drawn
  obtain ⟨x,e,_⟩ := d.here ⟨u,m⟩
  have k := (List.getElem?_eq_some_iff.mp e).1
  rw [List.length_map] at k
  exact k

/-! ## Stored proofs -/

lemma stores_fig (a : Stores g zs X) (n : (zs ++ E).Nodup) :
    (fig g).Iso (Figure.read (zs ++ E) X) := by
  obtain ⟨_,_,e,r,s,h⟩ := a
  refine ⟨e,r,s,fun u => Prod.ext ?_ (h u).2.symm⟩
  have k := (h u).1
  have k' : (zs ++ E)[(g.site u.1).1]? = some (X.h (e u)).z := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp k).1]; exact k
  obtain ⟨i,q⟩ := List.getElem?_eq_some_iff.mp k'
  change (zs ++ E).idxOf (X.h (e u)).z = _
  rw [← q]; exact n.idxOf_getElem _ _

lemma stores_of (t : zs.map Γ = g.seq.map some) (c : Closed g)
    (low : ∀ u ∈ g.vs, g.root u < zs.length) (e : Enumerates Γ (zs ++ E))
    (i : (fig g).Iso (Figure.read (zs ++ E) X)) : Stores g zs X := by
  obtain ⟨f,a,b,s⟩ := i
  refine ⟨t,c,f,a,b,fun u => ?_⟩
  have k := s u
  have key (x : X.W) (n : ℕ) (r : n < zs.length) (j : (zs ++ E).idxOf (X.h x).z = n) :
      zs[n]? = some (X.h x).z := by
    have m : (X.h x).z ∈ zs ++ E := (e.2 _).mpr (by rw [(X.h _).live]; simp)
    have w : (zs ++ E)[n]? = some (X.h x).z := by
      rw [← j]; exact List.getElem?_idxOf m
    rwa [List.getElem?_append_left r] at w
  exact ⟨key _ _ (low u.1 u.2) (congrArg Prod.fst k),(congrArg Prod.snd k).symm⟩

/-- Every stored proof in the image of full LK has rows. E lists the roots that are not stored. -/
theorem rows_of (a : Stores g zs X) (t : Target Γ) (j : JoinOK X) (n : zs.Nodup) :
    ∃ (E : List Addr) (l : Rows) (D : List Formula), Enumerates Γ (zs ++ E) ∧ Draws g l ∧ Sound l ∧
      View X (zs ++ E) (l ++ blanks D) := by
  obtain ⟨all,e⟩ := PWS.LKStar.Units.Structural.Wide.enumerate t.fin
  have sub : ∀ z ∈ zs, Γ z ≠ none := by
    intro z m
    have k : Γ z ∈ g.seq.map some := a.1 ▸ List.mem_map_of_mem m
    obtain ⟨B,_,k⟩ := List.mem_map.mp k
    rw [← k]; simp
  let E := all.filter (· ∉ zs)
  have enum : Enumerates Γ (zs ++ E) := by
    constructor
    · refine List.nodup_append.mpr ⟨n,e.1.filter _,fun z p w q r => ?_⟩
      subst r
      simpa [p] using (List.mem_filter.mp q).2
    · intro z
      rw [List.mem_append]
      constructor
      · rintro (m|m)
        · exact sub z m
        · exact (e.2 z).mp (List.mem_filter.mp m).1
      · intro m
        by_cases k : z ∈ zs
        · exact .inl k
        · exact .inr (List.mem_filter.mpr ⟨(e.2 z).mpr m,by simpa using k⟩)
  obtain ⟨r,v,s⟩ := present t.inc enum j
  have d := (view_drawn (boundary_of_fit t.inc enum v.1) v).map (stores_fig a enum.1).symm
  have len : (zs ++ E).length = r.length := v.1.length
  rw [List.length_append] at len
  obtain ⟨l,m,rfl,hl⟩ : ∃ l m : Rows, r = l ++ m ∧ l.length = zs.length :=
    ⟨r.take zs.length,r.drop zs.length,(List.take_append_drop ..).symm,by
      rw [List.length_take]; omega⟩
  have blank : ∀ x ∈ m, x.val = none := by
    intro x mx
    cases x with
    | gap => rfl
    | hit b =>
      obtain ⟨k,q⟩ := List.mem_iff_getElem?.mp mx
      obtain ⟨u,hu⟩ := PWS.LKStar.Units.Structural.extract_nonempty b.1 b.2
      obtain ⟨σ,hu⟩ := PWS.LKStar.Graph.mem_support.mp hu
      obtain ⟨F,d⟩ := d
      have re : recs ((l ++ m).map Cell.draw) u (l.length + k,σ) := by
        refine ⟨Cell.draw (Cell.hit b),?_,hu⟩
        rw [List.getElem?_map,List.getElem?_append_right (Nat.le_add_right ..),
          Nat.add_sub_cancel_left,q]; rfl
      obtain ⟨c,rfl⟩ := (d.range u).mp (PWS.LKStar.Units.Structural.Derivation.recs_ink.mpr ⟨_,re⟩)
      have sp := d.spot c _ re
      obtain ⟨_,_,f,_,_,o⟩ := a
      have low := (List.getElem?_eq_some_iff.mp (o c).1).1
      have : (g.site c.1).1 = l.length + k := congrArg Prod.fst sp
      omega
  rw [blanks_of blank] at d v s
  refine ⟨E,l,ctx m,enum,⟨?_,a.2.1,(drawn_pad _).mp d⟩,(sound_live (by simp)).mp s,v⟩
  have t' := v.1
  unfold FitsAt at t'
  rw [List.map_append,ctx_app,List.map_append] at t'
  have t' := (List.append_inj t' (by simp [ctx,hl])).1
  rw [a.1] at t'
  exact (PWS.LKStar.Units.Structural.Gentzen.map_some_inj t').symm

end PWS.LKStar.Units.Structural.Program.Check
