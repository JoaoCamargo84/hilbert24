import ProofsWithoutSyntax.LKStarUnitECollapseFirst
import ProofsWithoutSyntax.LKStarUnitEGuard

/-! G7e. Rows as tables, and slots with few wires.

A cut may list the roots of its premises in any order. Reading every row
as a function of the address removes this choice. Two listings of one proof
then have the same formulas and the same numbers of copies at every root.
The second part reads small slots off these numbers, and finds the partner
of a literal wire in a sound row. -/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Collapse collapse_self unitOK_plain)
open PWS.LKStar.Units.Structural.Atomic (WeakImage FullImage)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Cell

variable {Γ Δ Ω : ASeq} {zs ws : List Addr} {l m : Rows} {x y : Slot} {A B : Formula}
  {X : Annals Γ} {Y : Annals Δ} {Z U V : Annals Ω} {i j z : Addr} {a : ℕ} {s : Bool}
  {N : NetAt ℕ} {g h : Addr → Slot}

/-! ## Rows as functions of the address -/

/-- The slot drawn at an address. -/
def slotAt (Γ : ASeq) (N : NetAt ℕ) (z : Addr) : Slot := match N z with
  | none => gap ((Γ z).getD top)
  | some v => hit v

lemma table_of (h : zs.map N = l.map Cell.val) (t : FitsAt Γ zs l) :
    l = zs.map (slotAt Γ N) := by
  induction zs generalizing l with
  | nil => cases l with
    | nil => rfl
    | cons => cases h
  | cons z zs ih => cases l with
    | nil => cases h
    | cons x l =>
      obtain ⟨a,h'⟩ := List.cons.inj h
      obtain ⟨b,t'⟩ := List.cons.inj t
      refine congrArg₂ List.cons ?_ (ih h' t')
      cases x with
      | gap A =>
        have a : N z = none := a
        have b : Γ z = some A := b
        simp [slotAt,a,b]
      | hit v =>
        have a : N z = some v := a
        simp [slotAt,a]

/-- A listing is a function of the address. Its order is immaterial. -/
theorem View.table (v : View X zs l) (e : Enumerates Γ zs) (s : Sound l) :
    ∃ g : Addr → Slot, l = zs.map g ∧
      ∀ ws, Enumerates Γ ws → View X ws (ws.map g) ∧ Sound (ws.map g) := by
  obtain ⟨t,N,d,k⟩ := v
  have o := table_of d.slots t
  refine ⟨slotAt Γ N,o,fun ws e' => ?_⟩
  obtain ⟨l',t',d'⟩ := layout_of_sub e' (d.sub t)
  obtain rfl := table_of d'.slots t'
  have q : zs.Perm ws :=
    (List.perm_ext_iff_of_nodup e.1 e'.1).mpr fun z => (e.2 z).trans (e'.2 z).symm
  rw [o] at s
  exact ⟨⟨t',N,d',k⟩,s.perm (q.map _)⟩

/-- A cut on a compound formula, with every row given by its address. -/
theorem reduce_tables (f : Frame Γ Δ Ω i j A) (c : 1 < rank A) (r : Reduce f X Y Z) :
    ∃ (zs ws : List Addr) (g h r : Addr → Slot),
      Enumerates Γ (i :: zs) ∧ Enumerates Δ (j :: ws) ∧
      (∀ vs, Enumerates Γ vs → View X vs (vs.map g) ∧ Sound (vs.map g)) ∧
      (∀ vs, Enumerates Δ vs → View Y vs (vs.map h) ∧ Sound (vs.map h)) ∧
      (∀ vs, Enumerates Ω vs → View Z vs (vs.map r) ∧ Sound (vs.map r)) ∧
      Calculate forest (g i) (zs.map g) (h j) (ws.map h) (zs.map r) (ws.map r) := by
  have L : Large graphs i j X Y Z := by
    cases A with
    | lit | top | bot => simp [rank] at c
    | conj | disj => exact r
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,o⟩ := L
  rw [graph_forest] at k
  have ty : y.ty = x.ty.dual := by rw [(f.tail e u.1).1,(f.swap.tail d v.1).1]
  obtain ⟨hp,hq,w⟩ := calculate_safe k ty s t
  obtain ⟨g,hg,G⟩ := u.table e s
  obtain ⟨h,hh,H⟩ := v.table d t
  obtain ⟨r',hr,K⟩ := o.table (f.enumerates e d) w
  obtain ⟨rfl,rfl⟩ := List.cons.inj hg
  obtain ⟨rfl,rfl⟩ := List.cons.inj hh
  rw [List.map_append] at hr
  obtain ⟨rfl,rfl⟩ := List.append_inj hr (by simpa using len_ctx hp)
  exact ⟨zs,ws,g,h,r',e,d,G,H,K,k⟩

/-! ## Numbers of copies at an address -/

/-- Two listings of one proof have the same types and numbers of copies. -/
lemma Examples.Check.same (a : Examples.Check X zs l)
    (h : View X zs (zs.map g) ∧ Sound (zs.map g)) :
    ctx (zs.map g) = ctx l ∧ counts (zs.map g) = counts l := by
  obtain ⟨φ,ψ,_,_,e⟩ := h.1.names a.view a.target.inc a.enum h.2 a.sound
  exact ⟨by simpa using congrArg ctx e,by simpa using congrArg counts e⟩

lemma tally_at (e : counts (zs.map g) = counts l) (k : ℕ) (u : zs[k]? = some z)
    (v : l[k]? = some x) : (g z).tally = x.tally := by
  have := congrArg (fun L => L[k]?) e
  simpa [counts,u,v] using this

lemma type_at (e : ctx (zs.map g) = ctx l) (k : ℕ) (u : zs[k]? = some z)
    (v : l[k]? = some x) : (g z).ty = x.ty := by
  have := congrArg (fun L => L[k]?) e
  simpa [ctx,u,v] using this

lemma tally_map {n : ℕ} (e : counts (zs.map g) = times n (counts (zs.map h))) (m : z ∈ zs) :
    (g z).tally = n • (h z).tally := by
  rw [counts,counts,times,List.map_map,List.map_map,List.map_map] at e
  exact List.map_inj_left.mp e z m

lemma below_map (b : Below (zs.map g) (zs.map h)) (m : z ∈ zs) (π : Path) :
    (g z).tally π ≤ (h z).tally π := by
  rw [Below,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same] at b
  exact b z m π

lemma gain_congr (e : x.ty = y.ty) (o : x.tally = y.tally) : x.gain = y.gain := by
  unfold Cell.gain; rw [e,o]

/-- The credit of a premise does not depend on the order of its rows. -/
lemma credit_table (b : Bool) (e : Enumerates Γ (i :: zs)) (e' : Enumerates Γ ws) :
    credit ((g i,b) :: quiet (zs.map g)) = (ws.map fun z => (g z).gain).sum := by
  have q : (i :: zs).Perm ws :=
    (List.perm_ext_iff_of_nodup e.1 e'.1).mpr fun z => (e.2 z).trans (e'.2 z).symm
  rw [← (q.map fun z => (g z).gain).sum_eq,credit_mark,List.map_cons,List.sum_cons]
  simp [credit,quiet,Function.comp_def]

/-! ## Slots with few wires -/

lemma exp_one {α : Type} {t : Expansion α} (h : Multiset.card t.terms = 1) : ∃ i, t = .one i :=
  let ⟨i,e⟩ := Multiset.card_eq_one.mp h
  ⟨i,exp_ext e⟩

lemma exp_two {α : Type} {t : Expansion α} (h : Multiset.card t.terms = 2) :
    ∃ i j, t = .plus (.one i) (.one j) :=
  let ⟨i,j,e⟩ := Multiset.card_eq_two.mp h
  ⟨i,j,exp_ext (e.trans (Multiset.singleton_add i {j}).symm)⟩

lemma lit_one (e : x.ty = lit a s) (o : x.tally [] = 1) : ∃ i, x = hit (atom a s i) := by
  rcases x with C|⟨C,t⟩
  · cases o
  · change C = _ at e
    subst e
    obtain ⟨i,rfl⟩ := exp_one (t:=t) o
    exact ⟨i,rfl⟩

lemma lit_few (e : x.ty = lit a s) (o : x.tally [] ≤ 1) :
    x = gap (lit a s) ∨ ∃ i, x = hit (atom a s i) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp o with o|o
  · left
    rcases x with C|⟨C,t⟩
    · exact congrArg gap e
    · change C = _ at e
      subst e
      exact ((Multiset.card_pos.mpr (Expansion.nonempty (α:=ℕ) t)).ne' o).elim
  · exact .inr (lit_one e o)

lemma lit_two (e : x.ty = lit a s) (o : x.tally [] = 2) :
    ∃ i j, x = Examples.plus (lit a s) (atom a s i).2 (atom a s j).2 := by
  rcases x with C|⟨C,t⟩
  · cases o
  · change C = _ at e
    subst e
    obtain ⟨i,j,rfl⟩ := exp_two (t:=t) o
    exact ⟨i,j,rfl⟩

lemma top_two (e : x.ty = top) (o : x.tally [] = 2) :
    ∃ i j, x = Examples.plus top (truth i).2 (truth j).2 := by
  rcases x with C|⟨C,t⟩
  · cases o
  · change C = _ at e
    subst e
    obtain ⟨i,j,rfl⟩ := exp_two (t:=t) o
    exact ⟨i,j,rfl⟩

lemma conj_one (e : x.ty = conj A B) (o : x.tally [] = 1) :
    ∃ u v : Val ℕ, u.1 = A ∧ v.1 = B ∧ x = hit (Perm.andVal u v) := by
  rcases x with C|⟨C,t⟩
  · cases o
  · change C = _ at e
    subst e
    obtain ⟨⟨u,v⟩,rfl⟩ := exp_one (t:=t) o
    exact ⟨⟨A,u⟩,⟨B,v⟩,rfl,rfl,rfl⟩

/-! ## Wires in sound rows -/

/-- Literal wires have both ends in a sound row. -/
lemma Sound.mates (s : Sound l) : ∃ name : ℕ → Option ℕ, (∀ c ∈ l, Named name c) ∧
    ∀ i b, name i ≠ none → (i,b) ∈ ends l → (i,!b) ∈ ends l := by
  obtain ⟨name,r⟩ := s.raw
  exact ⟨name,fun c m => sound_named r m,
    fun i b n m => r.paired (i,b) m (Option.isSome_iff_ne_none.mpr n)⟩

lemma ink_gap (A : Formula) : (gap (ι:=ℕ) A).draw.support = 0 := rfl

lemma ink_plus (A : Formula) (s t : Tree ℕ A) : (Examples.plus A s t).draw.support =
    (hit ⟨A,s⟩).draw.support + (hit ⟨A,t⟩).draw.support := (AddCell.plus A s t).ink

lemma ends_none : ends ([] : Rows) = 0 := rfl

/-- Finitely many wires can be renamed to their positions in a list. -/
lemma rename_to {L : List ℕ} (n : L.Nodup) :
    ∃ h k : ℕ → ℕ, Function.Injective h ∧ Function.Injective k ∧
      ∀ (j a : ℕ), L[j]? = some a → h j = k a := by
  obtain ⟨h,k,p,q,e⟩ := amalgam (f:=fun j : Fin L.length => (j:ℕ)) Fin.val_injective
    (List.nodup_iff_injective_get.mp n)
  refine ⟨h,k,p,q,fun j a o => ?_⟩
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp o
  exact congrFun e ⟨j,u⟩

lemma View.iso_of (u : View U zs l) (v : View Z zs m) {h k : ℕ → ℕ} (hh : Function.Injective h)
    (hk : Function.Injective k) (e : tag h l = tag k m) : U.toData.Iso Z.toData :=
  (u.rename hh).iso (e ▸ v.rename hk)

lemma rename_atom (f : ℕ → ℕ) (a : ℕ) (s : Bool) (i : ℕ) :
    (hit (atom a s i)).rename f = hit (atom a s (f i)) := rfl

/-- One result in full LK gives one in LK*W. -/
lemma weak_result {f : Frame Γ Δ Ω i j A} (h : ∀ Z, Reduce f X Y Z ↔ U.toData.Iso Z.toData)
    (c : Collapse U V) (Z : Annals Ω) : WeakReduce f X Y Z ↔ V.toData.Iso Z.toData := by
  constructor
  · rintro ⟨W,k,o⟩
    exact c.unique (o.map (iso_symm ((h W).mp k)) (iso_refl _))
  · exact fun e => ⟨U,(h U).mpr (iso_refl _),c.map (iso_refl _) e⟩

end PWS.LKStar.Units.Structural.Compound
