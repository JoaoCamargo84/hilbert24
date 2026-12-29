import ProofsWithoutSyntax.LKStarUnitEStepwiseWork
import ProofsWithoutSyntax.LKStarUnitEGentzenAgreement

/-! # Literal packets, their receivers and the copies they still owe

The box of a literal edge has one pending link for each selected hit.
A receiver is a painted proof whose wires are those of the chosen
signing. The marked sockets of a packet carry the selected hits. This
file splits that information at each rule of a receiver, and finds a
receiver in which both premises of every contraction are hit. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Stepwise

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen PWS.LKStar.Units.Structural.Gentzen.Graft
open PWS.LKStar.Units.Structural.Perm (Val)
open PWS.LKStar.Units.Structural.Elementary (Fresh)

variable {ι κ μ : Type} {x y z : Cell ι} {l m : Row ι} {α β γ : Roster ι} {A B : Formula}
  {p q r Q : Code} {w t : Mask} {D : Seq}

/-! ## Contractions of two hits -/

/-- Painting with two hits above every contraction. -/
inductive Firm {ι : Type} : Code → Row ι → Prop
  | one (i : ι) : Firm .one [hit (truth i)]
  | ax (a : ℕ) (i : ι) : Firm (.ax a) [hit (atom a false i),hit (atom a true i)]
  | ex (s : Shuffle) {p : Code} {l : Row ι} : Firm p l → Firm (.ex s p) (s.act l)
  | wk (A : Formula) {p : Code} {l : Row ι} : Firm p l → Firm (.wk A p) (gap A :: l)
  | par {p : Code} {x y : Cell ι} {l : Row ι} :
      Firm p (x::y::l) → Firm (.par p) (Compound.par x y :: l)
  | ctr {p : Code} {x y z : Cell ι} {l : Row ι} : AddCell x y z → x.val ≠ none →
      y.val ≠ none → Firm p (x::y::l) → Firm (.ctr p) (z::l)
  | tensor {p q : Code} {a b : Val ι} {l m : Row ι} : Firm p (hit a::l) → Firm q (hit b::m) →
      Firm (.tensor l.length p q) (hit (Perm.andVal a b) :: (l ++ m))
  | mix {p q : Code} {l m : Row ι} : Firm p l → Firm q m → Firm (.mix l.length p q) (l ++ m)

theorem Firm.paint (h : Firm p l) : Paint p l := by
  induction h with
  | one i => exact .one i
  | ax a i => exact .ax a i
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr a _ _ _ i => exact .ctr a i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j

theorem firm_code {l : Rows} (h : Factor l) : ∃ p, Firm p l := by
  induction h with
  | one i => exact ⟨_,.one i⟩
  | ax a i => exact ⟨_,.ax a i⟩
  | perm e _ i =>
    obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm e
    exact ⟨_,.ex s i.choose_spec⟩
  | gap A _ i => exact ⟨_,.wk A i.choose_spec⟩
  | par _ i => exact ⟨_,.par i.choose_spec⟩
  | sum a h g _ i => exact ⟨_,.ctr a h g i.choose_spec⟩
  | tensor _ _ _ _ i j => exact ⟨_,.tensor i.choose_spec j.choose_spec⟩
  | mix _ _ i j => exact ⟨_,.mix i.choose_spec j.choose_spec⟩

lemma val_rename (f : ι → κ) (h : x.val ≠ none) : (x.rename f).val ≠ none := by
  cases x with
  | gap => exact (h rfl).elim
  | hit v => simp [Cell.rename,Cell.val]

theorem Firm.rename (h : Firm p l) (f : ι → κ) : Firm p (tag f l) := by
  induction h with
  | one i => exact .one (f i)
  | ax a i => exact .ax a (f i)
  | ex s _ i => rw [tag_ex]; exact .ex _ i
  | wk A _ i => exact .wk A i
  | par _ i => rw [tag_cons,tag_par]; exact .par i
  | ctr u a b _ i => exact .ctr (tag_add f u) (val_rename f a) (val_rename f b) i
  | @tensor p q a b l m _ _ i j =>
    rw [tag_cons,tag_app,← tag_len f l]
    exact .tensor i j
  | mix _ _ i j => simpa using Firm.mix i j

/-! ## Operands named by the wires of a signing -/

/-- The operand represents the row, up to the equations of G8e. The
names are those of the signing, encoded by natural numbers. -/
def Holds [Fintype ι] (p : Code) (l : Row ι) : Prop := Rep p (tag serial l)

section
variable [Fintype ι]

lemma untag [Nonempty ι] (l : Row ι) :
    tag (Function.invFun (serial (ι:=ι))) (tag serial l) = l :=
  cancel_tag (Function.leftInverse_invFun serial_inj) l

lemma Holds.paint [Nonempty ι] (h : Holds p l) (c : Clean p (ctx l)) : Paint p l := by
  have k := (Rep.clean h (by rwa [ctx_tag])).rename (Function.invFun (serial (ι:=ι)))
  rwa [untag] at k

lemma Holds.change (h : Holds p l) (u : Convert (ctx l) p q) : Holds q l :=
  Rep.change h (by rwa [ctx_tag])

lemma holds_of (h : Paint p l) (n : (ends l).Nodup) : Holds p l := by
  refine (h.rename serial).rep ((h.rename serial).sound ?_)
  rw [Fresh,ends_tag]
  exact n.map (serial_inj.prodMap Function.injective_id)

/-- One equation gives a receiver with two hits above each contraction. -/
theorem Holds.firm [Nonempty ι] (h : Holds p l) : ∃ q, Convert (ctx l) p q ∧ Firm q l := by
  obtain ⟨q,k⟩ := firm_code h.sound.factor
  have u := Rep.equate h (k.paint.rep h.sound)
  have v := k.rename (Function.invFun (serial (ι:=ι)))
  rw [ctx_tag] at u
  rw [untag] at v
  exact ⟨q,u,v⟩

end

/-! ## The data that stay fixed during a literal phase -/

/-- The chosen sign, what becomes of a wire of the receiver, the bank
of new wires reserved for each hit, and the painted other operand. -/
structure Stock (ι κ μ : Type) where
  atom : ℕ
  sign : Bool
  move : ι → Expansion μ
  copy : ι → κ → μ
  head : Expansion κ
  row : Row κ
  code : Code
  paint : Paint code (hit ⟨lit atom (!sign),head⟩ :: row)

/-- The formula of the marked sockets. -/
def Stock.face (P : Stock ι κ μ) : Formula := lit P.atom P.sign

variable {P : Stock ι κ μ}

/-- What is required of the sockets of one packet. Marks sit on hits
of the cut literal. An unmarked wire with the chosen sign is kept and
a marked wire has its own bank. -/
structure Good (P : Stock ι κ μ) (α : Roster ι) : Prop where
  charged : Charged P.face (stamp α)
  vital : ∀ x ∈ α, x.2 = true → x.1.val ≠ none
  idle : Idle P.sign P.move α
  active : Graft.Active P.move P.copy P.head α
  nd : (ends (whole α)).Nodup

lemma ctx_whole (α : Roster ι) : ctx (whole α) = source (stamp α) := by
  simp [ctx,whole,source,stamp,Function.comp_def]

lemma ends_act (s : Shuffle) (l : Row ι) : ends (s.act l) = ends l :=
  (bag_perm ((s.perm l).filterMap Cell.val)).symm

lemma good_ex (s : Shuffle) : Good P (s.act α) ↔ Good P α := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨by rwa [stamp_ex,charged_ex] at a,fun x m => b x ((s.perm α).mem_iff.mp m),?_,?_,?_⟩
    · exact (idle_ex s).mp c
    · simpa only [Graft.Active,lots_ex] using d
    · rwa [whole_ex,ends_act] at e
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨by rwa [stamp_ex,charged_ex],fun x m => b x ((s.perm α).mem_iff.mpr m),?_,?_,?_⟩
    · exact (idle_ex s).mpr c
    · simpa only [Graft.Active,lots_ex] using d
    · rwa [whole_ex,ends_act]

lemma Good.wk (h : Good P ((gap B,false)::α)) : Good P α where
  charged := charged_false.mp h.charged
  vital x m := h.vital x (List.mem_cons_of_mem _ m)
  idle := ⟨by simpa [Cell.draw] using h.idle.1,fun x m => h.idle.2 x (List.mem_cons_of_mem _ m)⟩
  active := by simpa [Graft.Active] using h.active
  nd := by simpa [Cell.draw] using h.nd

lemma Good.par (h : Good P ((Compound.par x y,false)::α)) :
    Good P ((x,false)::(y,false)::α) where
  charged := charged_false.mpr (charged_false.mpr (charged_false.mp h.charged))
  vital := by
    intro u m e
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · cases e
    · cases e
    · exact h.vital u (List.mem_cons_of_mem _ m) e
  idle := by
    refine ⟨by simpa only [kept_false,par_ends] using h.idle.1,?_⟩
    have s := h.idle.2
    rw [kept_false,List.forall_mem_cons] at s
    rw [kept_false,kept_false,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨(solo_par s.1).1,(solo_par s.1).2,s.2⟩
  active := by simpa only [Graft.Active,lots_false] using h.active
  nd := by simpa only [whole_cons,par_ends] using h.nd

lemma Good.ctr (a : AddCell x y z) (h : Good P ((z,false)::α)) :
    Good P ((x,false)::(y,false)::α) where
  charged := charged_false.mpr (charged_false.mpr (charged_false.mp h.charged))
  vital := by
    intro u m e
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · cases e
    · cases e
    · exact h.vital u (List.mem_cons_of_mem _ m) e
  idle := by
    refine ⟨by simpa only [kept_false,ends_cons,a.draw,support_merge,add_assoc] using h.idle.1,?_⟩
    have s := h.idle.2
    rw [kept_false,List.forall_mem_cons] at s
    rw [kept_false,kept_false,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨(solo_add a s.1).1,(solo_add a s.1).2,s.2⟩
  active := by simpa only [Graft.Active,lots_false] using h.active
  nd := by simpa only [whole_cons,ends_cons,a.draw,support_merge,add_assoc] using h.nd

lemma Good.split (a : AddCell x y z) (i : x.val ≠ none) (j : y.val ≠ none)
    (h : Good P ((z,true)::α)) : Good P ((x,true)::(y,true)::α) where
  charged := by
    obtain ⟨e,k⟩ := charged_true.mp h.charged
    exact charged_true.mpr ⟨a.types.2.symm.trans e,
      charged_true.mpr ⟨(a.types.1.symm.trans a.types.2.symm).trans e,k⟩⟩
  vital := by
    intro u m e
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · exact i
    · exact j
    · exact h.vital u (List.mem_cons_of_mem _ m) e
  idle := h.idle
  active := by simpa only [Graft.Active,lots_sum a] using h.active
  nd := by simpa only [whole_cons,ends_cons,a.draw,support_merge,add_assoc] using h.nd

lemma Good.mix (h : Good P (α ++ β)) : Good P α ∧ Good P β := by
  obtain ⟨a,b,c,d,e⟩ := h
  rw [stamp_app,charged_app] at a
  obtain ⟨u,v⟩ := idle_app.mp c
  obtain ⟨u',v'⟩ := active_app.mp d
  rw [whole_app,ends_app,Multiset.nodup_add] at e
  exact ⟨⟨a.1,fun x m => b x (List.mem_append_left _ m),u,u',e.1⟩,
    ⟨a.2,fun x m => b x (List.mem_append_right _ m),v,v',e.2.1⟩⟩

lemma Good.tensor {a b : Val ι} (h : Good P ((hit (Perm.andVal a b),false)::(α ++ β))) :
    Good P ((hit a,false)::α) ∧ Good P ((hit b,false)::β) := by
  obtain ⟨u,v,i,j,k⟩ := h
  rw [stamp_cons,charged_false,stamp_app,charged_app] at u
  obtain ⟨s,t⟩ := idle_tensor i
  have j' : Graft.Active P.move P.copy P.head (α ++ β) := by simpa only [Graft.Active,lots_false] using j
  obtain ⟨g,h⟩ := active_app.mp j'
  simp only [whole_cons,whole_app,ends_cons,ends_app,Cell.draw,graph_and,support_fork] at k
  rw [add_add_add_comm,Multiset.nodup_add] at k
  refine ⟨⟨charged_false.mpr u.1,?_,s,by simpa only [Graft.Active,lots_false] using g,
    by simpa only [whole_cons,ends_cons,Cell.draw] using k.1⟩,
    ⟨charged_false.mpr u.2,?_,t,by simpa only [Graft.Active,lots_false] using h,
    by simpa only [whole_cons,ends_cons,Cell.draw] using k.2.1⟩⟩
  · intro x m e
    rcases List.mem_cons.mp m with rfl|m
    · cases e
    · exact v x (List.mem_cons_of_mem _ (List.mem_append_left _ m)) e
  · intro x m e
    rcases List.mem_cons.mp m with rfl|m
    · cases e
    · exact v x (List.mem_cons_of_mem _ (List.mem_append_right _ m)) e

/-! ## The way from a packet to its hits -/

/-- A receiver with marks in which every rule can be crossed. -/
inductive Path {ι : Type} : Code → Roster ι → Prop
  | one (i : ι) : Path .one [(hit (truth i),false)]
  | ax (a : ℕ) (i : ι) (b b' : Bool) :
      Path (.ax a) [(hit (atom a false i),b),(hit (atom a true i),b')]
  | ex (s : Shuffle) {p : Code} {α : Roster ι} : Path p α → Path (.ex s p) (s.act α)
  | wk (A : Formula) {p : Code} {α : Roster ι} : Path p α → Path (.wk A p) ((gap A,false)::α)
  | par {p : Code} {x y : Cell ι} {α : Roster ι} : Path p ((x,false)::(y,false)::α) →
      Path (.par p) ((Compound.par x y,false)::α)
  | ctr {p : Code} {x y z : Cell ι} {α : Roster ι} {b : Bool} : AddCell x y z →
      x.val ≠ none → y.val ≠ none → Path p ((x,b)::(y,b)::α) → Path (.ctr p) ((z,b)::α)
  | tensor {p q : Code} {a b : Val ι} {α β : Roster ι} : Path p ((hit a,false)::α) →
      Path q ((hit b,false)::β) →
      Path (.tensor α.length p q) ((hit (Perm.andVal a b),false)::(α ++ β))
  | mix {p q : Code} {α β : Roster ι} : Path p α → Path q β →
      Path (.mix α.length p q) (α ++ β)

theorem Path.paint (h : Path p α) : Paint p (whole α) := by
  induction h with
  | one i => exact .one i
  | ax a i => exact .ax a i
  | ex s _ i => rw [whole_ex]; exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr a _ _ _ i => exact .ctr a i
  | tensor _ _ i j => rw [whole_cons,whole_app,← whole_len]; exact .tensor i j
  | mix _ _ i j => rw [whole_app,← whole_len]; exact .mix i j

theorem path_of (h : Firm p l) (e : whole α = l) (g : Good P α) : Path p α := by
  induction h generalizing α with
  | one i =>
    obtain ⟨b,_,rfl,f⟩ := whole_cons_inv e
    obtain rfl := List.map_eq_nil_iff.mp f
    cases b with
    | true => exact (Formula.noConfusion (charged_true.mp g.charged).1)
    | false => exact .one i
  | ax a i =>
    obtain ⟨b,_,rfl,f⟩ := whole_cons_inv e
    obtain ⟨b',_,rfl,k⟩ := whole_cons_inv f
    obtain rfl := List.map_eq_nil_iff.mp k
    exact .ax a i b b'
  | @ex s p l _ i =>
    have k : whole (s.rev.act α) = l := by rw [whole_ex,e,Shuffle.rev_act]
    have j := i k ((good_ex s).mp (by rwa [Shuffle.act_rev]))
    have := Path.ex s j
    rwa [Shuffle.act_rev] at this
  | wk A _ i =>
    obtain ⟨b,_,rfl,f⟩ := whole_cons_inv e
    cases b with
    | true => exact (g.vital _ (List.mem_cons_self ..) rfl rfl).elim
    | false => exact .wk A (i f g.wk)
  | par _ i =>
    obtain ⟨b,_,rfl,f⟩ := whole_cons_inv e
    cases b with
    | true =>
      have := (charged_true.mp g.charged).1
      rw [par_ty] at this
      cases this
    | false => exact .par (i (by rw [whole_cons,whole_cons,f]) g.par)
  | ctr a u v _ i =>
    obtain ⟨b,_,rfl,f⟩ := whole_cons_inv e
    refine .ctr a u v (i (by rw [whole_cons,whole_cons,f]) ?_)
    cases b with
    | true => exact g.split a u v
    | false => exact g.ctr a
  | tensor _ _ i j =>
    obtain ⟨b,_,rfl,f⟩ := whole_cons_inv e
    cases b with
    | true => exact (Formula.noConfusion (charged_true.mp g.charged).1)
    | false =>
      obtain ⟨u,v,rfl,rfl,rfl⟩ := whole_split f
      rw [whole_len]
      exact .tensor (i rfl g.tensor.1) (j rfl g.tensor.2)
  | mix _ _ i j =>
    obtain ⟨u,v,rfl,rfl,rfl⟩ := whole_split e
    rw [whole_len]
    exact .mix (i rfl g.mix.1) (j rfl g.mix.2)

end PWS.LKStar.Units.Structural.Stepwise
