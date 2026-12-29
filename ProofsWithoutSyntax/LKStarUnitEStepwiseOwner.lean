import ProofsWithoutSyntax.LKStarUnitEStepwiseMatch
import ProofsWithoutSyntax.LKStarUnitEGentzenCount

/-! # Who owns a cut

The erased code of a state contains ordinary binary cuts. Each one is
claimed by one frame. In a packet the claim also names the marked
socket, and the right premise is the stored template. The claims list
all cuts of the code and no cut twice. The panel has the same owners
at the same addresses. -/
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
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Units.Structural.Elementary (Panel Link Branch)

/-! ## The cuts of a code -/

/-- A cut node. Its path records the premise taken at every binary rule
above it. Unary rules are not recorded. -/
structure Site where
  path : List Bool
  formula : Formula
  right : Code

def Site.under (b : List Bool) (s : Site) : Site := ⟨b ++ s.path,s.formula,s.right⟩

def sites : Code → List Site
  | .one | .ax _ => []
  | .ex _ p | .wk _ p | .par p | .ctr p => sites p
  | .mix _ p q | .tensor _ p q => (sites p).map (.under [false]) ++ (sites q).map (.under [true])
  | .cut A p q => ⟨[],A,q⟩ :: ((sites p).map (.under [false]) ++ (sites q).map (.under [true]))

variable {A B : Formula} {L M D E : Seq} {p q r Q : Code} {w : Mask} {c c' : Ctl}
  {U V : Mask} {a b : Panel} {s : Site}

@[simp] lemma under_nil : Site.under [] s = s := rfl
@[simp] lemma under_under (b d : List Bool) : Site.under b (Site.under d s) = .under (b ++ d) s := by
  simp [Site.under]

lemma under_id : Site.under [] = id := rfl

@[simp] lemma under_comp (b d : List Bool) :
    Site.under b ∘ Site.under d = Site.under (b ++ d) := funext fun _ => under_under _ _

/-- The list is as long as the number of cuts counted by G8e. -/
theorem sites_length (p : Code) : (sites p).length = p.cuts := by
  induction p with
  | one | ax => rfl
  | ex _ _ i | wk _ _ i | par _ i | ctr _ i => exact i
  | mix _ _ _ i j | tensor _ _ _ i j => simp [sites,Code.cuts,i,j]
  | cut _ _ _ i j => simp [sites,Code.cuts,i,j]

lemma sites_free (h : Free p L) : sites p = [] :=
  List.length_eq_zero_iff.mp ((sites_length p).trans h.zero)

/-- A path determines the cut. -/
theorem sites_nodup (p : Code) : ((sites p).map Site.path).Nodup := by
  have under (b : List Bool) (l : List Site) (h : (l.map Site.path).Nodup) :
      ((l.map (.under b)).map Site.path).Nodup := by
    rw [List.map_map,show Site.path ∘ Site.under b = (b ++ ·) ∘ Site.path from rfl,
      ← List.map_map]
    exact h.map fun _ _ => List.append_cancel_left
  have apart (l m : List Site) (h : (l.map Site.path).Nodup) (g : (m.map Site.path).Nodup) :
      ((l.map (Site.under [false]) ++ m.map (Site.under [true])).map Site.path).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨under _ _ h,under _ _ g,?_⟩
    simp only [List.mem_map,Site.under]
    rintro _ ⟨_,⟨_,_,rfl⟩,rfl⟩ _ ⟨_,⟨_,_,rfl⟩,rfl⟩ e
    cases (List.cons.inj e).1
  induction p with
  | one | ax => exact .nil
  | ex _ _ i | wk _ _ i | par _ i | ctr _ i => exact i
  | mix _ _ _ i j | tensor _ _ _ i j => exact apart _ _ i j
  | cut _ _ _ i j =>
    refine List.nodup_cons.mpr ⟨?_,apart _ _ i j⟩
    simp [Site.under]

/-! Return ports and contractions do not move a cut. -/

@[simp] lemma sites_roll (n m : ℕ) : sites (p.roll n m) = sites p := rfl
@[simp] lemma sites_pivot (n : ℕ) : sites (p.pivot n) = sites p := rfl
@[simp] lemma sites_pad (D : Seq) : sites (p.pad D) = sites p := by
  induction D <;> simp_all [Code.pad,sites]
@[simp] lemma sites_fill (n : ℕ) (D : Seq) : sites (p.fill n D) = sites p := sites_pad D
@[simp] lemma sites_gather (n : ℕ) : sites (p.gather n) = sites p := by
  induction n generalizing p <;> simp_all [Code.gather,sites]
@[simp] lemma sites_collect (n m : ℕ) : sites (p.collect n m) = sites p := by
  simp [Code.collect]
@[simp] lemma sites_combine (n m d : ℕ) : sites (p.combine n m d) = sites p := by
  simp [Code.combine,Code.weave,sites]
@[simp] lemma sites_triple (n m d : ℕ) : sites (p.triple n m d) = sites p := by
  simp [Code.triple]
@[simp] lemma sites_seam (r : Bool) (K H D : Seq) : sites (seam r K H D p) = sites p := by
  cases r <;> simp [seam]

/-! ## The cuts of a packet -/

/-- The marked positions of a word. The last one comes first, because
its cut is the outer one in the packet. -/
def spots : List Bool → List ℕ
  | [] => []
  | b::w => (spots w).map (·+1) ++ if b then [0] else []

lemma spots_mem {w : List Bool} {i : ℕ} : i ∈ spots w ↔ w[i]? = some true := by
  induction w generalizing i with
  | nil => simp [spots]
  | cons b w ih =>
    cases i with
    | zero => cases b <;> simp [spots]
    | succ i => cases b <;> simp [spots,ih]

lemma spots_nodup (w : List Bool) : (spots w).Nodup := by
  induction w with
  | nil => exact .nil
  | cons b w i =>
    refine List.nodup_append.mpr ⟨i.map fun _ _ => Nat.succ.inj,by cases b <;> simp,?_⟩
    simp only [List.mem_map]
    rintro _ ⟨_,_,rfl⟩ m h rfl
    cases b <;> simp at h

lemma spots_length (w : Mask) : (spots (flags w)).length = charges w := by
  induction w with
  | nil => rfl
  | cons x w i =>
    rcases x with ⟨_,_|_⟩ <;>
      simpa [flags,spots,charges] using i

/-- The cuts of a packet of k marks, the outer one first. -/
def tower (A : Formula) (Q : Code) (k : ℕ) : List Site :=
  (List.range k).map fun i => ⟨List.replicate i false,A,Q⟩

lemma tower_succ (A : Formula) (Q : Code) (k : ℕ) :
    tower A Q (k+1) = tower A Q k ++ [⟨List.replicate k false,A,Q⟩] := by
  simp [tower,List.range_succ]

theorem sites_stack (g : sites Q = []) : sites (stack A D Q w E p) =
    tower A Q (charges w) ++ (sites p).map (.under (List.replicate (charges w) false)) := by
  induction w generalizing E p with
  | nil => simp [stack,tower,charges,under_id]
  | cons x w i =>
    rcases x with ⟨X,_|_⟩
    · rw [stack,sites_pivot,i,sites_roll]; rfl
    · have key : sites (.cut A p Q) = ⟨[],A,Q⟩ :: (sites p).map (.under [false]) := by
        simp [sites,g]
      rw [stack]
      split
      · rw [sites_collect,i,key,charges,tower_succ]
        simp only [List.map_cons,List.map_map,under_comp,List.append_assoc,List.singleton_append,
          ← List.replicate_succ']
        simp [Site.under]
      · rename_i b
        have o : charges w = 0 := charges_idle (Bool.eq_false_iff.mpr b)
        rw [key,charges,o]
        simp [tower]

/-! ## Claims -/

/-- The address of a frame, and the marked socket of a packet. The
second part is empty for the cut that belongs to the frame itself. -/
structure Owner where
  frame : List Bool
  socket : Option ℕ

def Owner.under (b : Bool) (o : Owner) : Owner := ⟨b::o.frame,o.socket⟩

abbrev Claim := Owner × Site

def Claim.under (b : Bool) (d : List Bool) (t : Claim) : Claim := (t.1.under b,t.2.under d)

def Ctl.claims : Ctl → List Claim
  | .done _ => []
  | .cut A _ _ _ q => [(⟨[],none⟩,⟨[],A,q⟩)]
  | .send A _ Q w _ => (spots (flags w)).zip (tower A Q (charges w)) |>.map fun t =>
      (⟨[],some t.1⟩,t.2)
  | .ex _ _ c | .wk _ c | .par c | .ctr c | .turn _ _ c | .seal _ _ _ _ c =>
      c.claims.map (Claim.under false [])
  | .mix _ _ _ a b | .tensor _ _ _ a b =>
      a.claims.map (Claim.under false [false]) ++ b.claims.map (Claim.under true [true])
  | .fire A _ _ _ Q a b => (⟨[],none⟩,⟨[],A,Q⟩) ::
      (a.claims.map (Claim.under false [false,false]) ++
        b.claims.map (Claim.under true [false,true]))
  | .wait _ B K _ D _ c => (⟨[],none⟩,⟨[],B,c.code.pivot (K ++ D).length⟩) ::
      c.claims.map (Claim.under false [true])

lemma snd_under (b : Bool) (d : List Bool) (l : List Claim) :
    (l.map (Claim.under b d)).map Prod.snd = (l.map Prod.snd).map (Site.under d) := by
  simp [Function.comp_def,Claim.under]

lemma fst_under (b : Bool) (d : List Bool) (l : List Claim) :
    (l.map (Claim.under b d)).map Prod.fst = (l.map Prod.fst).map (Owner.under b) := by
  simp [Function.comp_def,Claim.under]

/-- Coverage. The claims are the cuts of the present code, in order. -/
theorem claims_cover (h : Fine c L M) : c.claims.map Prod.snd = sites c.code := by
  induction h with
  | done h => exact (sites_free h).symm
  | cut h g => simp [Ctl.claims,Ctl.code,sites,sites_free h,sites_free g]
  | send _ h g _ =>
    rw [Ctl.code,packet,sites_stack (sites_free g),sites_free h]
    simp only [Ctl.claims,List.map_nil,List.append_nil,List.map_map,Function.comp_def]
    exact List.map_snd_zip (by simp [tower,spots_length])
  | ex _ _ _ i | wk _ i | par _ i | ctr _ i =>
    rw [Ctl.claims,snd_under,i,under_id,List.map_id]; rfl
  | turn _ _ _ i => rw [Ctl.claims,snd_under,i,under_id,List.map_id,Ctl.code,sites_roll]
  | «seal» _ _ _ _ i => rw [Ctl.claims,snd_under,i,under_id,List.map_id,Ctl.code,sites_seam]
  | mix _ _ _ _ _ _ i j =>
    rw [Ctl.claims,List.map_append,snd_under,snd_under,i,j,Ctl.code,Code.fuse,sites_combine]; rfl
  | tensor _ _ _ _ _ _ i j =>
    rw [Ctl.claims,List.map_append,snd_under,snd_under,i,j,Ctl.code,Code.rebuild,sites_combine]
    rfl
  | fire _ _ g _ _ i j =>
    rw [Ctl.claims,List.map_cons,List.map_append,snd_under,snd_under,i,j,Ctl.code,focus,
      sites_triple]
    simp [sites,sites_free g]
  | wait _ _ _ g _ i =>
    rw [Ctl.claims,List.map_cons,snd_under,i,Ctl.code,sites_seam]
    simp [sites,sites_free g]

/-- The paths of the claims are distinct, so no cut is claimed twice. -/
theorem claims_disjoint (h : Fine c L M) : (c.claims.map fun t => t.2.path).Nodup := by
  have e : c.claims.map (fun t => t.2.path) = (c.claims.map Prod.snd).map Site.path := by
    rw [List.map_map]; rfl
  rw [e,claims_cover h]
  exact sites_nodup _

def Ctl.owners (c : Ctl) : List Owner := c.claims.map Prod.fst

/-- One owner for each marked socket. -/
lemma owners_send : (Ctl.send A D Q w p).owners =
    (spots (flags w)).map fun i => ⟨[],some i⟩ := by
  have e : ((spots (flags w)).zip (tower A Q (charges w))).map Prod.fst = spots (flags w) :=
    List.map_fst_zip (by simp [tower,spots_length])
  conv_rhs => rw [← e]
  simp [Ctl.owners,Ctl.claims,Function.comp_def]

lemma under_nodup (b : Bool) {l : List Owner} (h : l.Nodup) : (l.map (Owner.under b)).Nodup :=
  h.map fun x y e => by
    cases x; cases y
    simp only [Owner.under,Owner.mk.injEq,List.cons.injEq,true_and] at e
    rw [e.1,e.2]

lemma both_nodup {l m : List Owner} (h : l.Nodup) (g : m.Nodup) :
    (l.map (Owner.under false) ++ m.map (Owner.under true)).Nodup := by
  refine List.nodup_append.mpr ⟨under_nodup _ h,under_nodup _ g,?_⟩
  simp only [List.mem_map]
  rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩ e
  cases (List.cons.inj (Owner.mk.inj e).1).1

/-- The owners of a frame are read below it. -/
theorem owners_nodup (c : Ctl) : c.owners.Nodup := by
  induction c with
  | done => exact .nil
  | cut => simp [Ctl.owners,Ctl.claims]
  | send A D Q w p =>
    rw [owners_send]
    exact (spots_nodup _).map fun _ _ h => by simpa using h
  | ex _ _ _ i | wk _ _ i | par _ i | ctr _ i | turn _ _ _ i | «seal» _ _ _ _ _ i =>
    rw [Ctl.owners,Ctl.claims,fst_under]; exact under_nodup _ i
  | mix _ _ _ _ _ i j | tensor _ _ _ _ _ i j =>
    rw [Ctl.owners,Ctl.claims,List.map_append,fst_under,fst_under]; exact both_nodup i j
  | fire _ _ _ _ _ _ _ i j =>
    rw [Ctl.owners,Ctl.claims,List.map_cons,List.map_append,fst_under,fst_under]
    refine List.nodup_cons.mpr ⟨?_,both_nodup i j⟩
    simp [Owner.under]
  | wait _ _ _ _ _ _ _ i =>
    rw [Ctl.owners,Ctl.claims,List.map_cons,fst_under]
    refine List.nodup_cons.mpr ⟨?_,under_nodup _ i⟩
    simp [Owner.under]

/-! ## The same owners in the drawing -/

/-- The owners of a panel. A cut, a principal link and a waiting link
own one cut each. A send link owns one for each mark. -/
def owners : Panel → List Owner
  | .cut .. => [⟨[],none⟩]
  | .send _ _ _ _ w => (spots (w.map Prod.snd)).map fun i => ⟨[],some i⟩
  | .one (.wait ..) a => ⟨[],none⟩ :: (owners a).map (Owner.under false)
  | .one _ a => (owners a).map (Owner.under false)
  | .two (.fire ..) a b => ⟨[],none⟩ ::
      ((owners a).map (Owner.under false) ++ (owners b).map (Owner.under true))
  | .two _ a b => (owners a).map (Owner.under false) ++ (owners b).map (Owner.under true)
  | _ => []

/-- Bookkeeping owns no cut. -/
lemma book_owners (h : Book a) : owners a = [] := by
  induction a with
  | val | zip | joint | loss => rfl
  | one o a i => cases o <;> first | exact h.1.elim | simp [owners,i h.2]
  | _ => exact h.elim

/-- Related states have the same owners in the same order. So the cuts
of the present code are the cuts and marked sockets of the drawing. -/
theorem Match.owners (h : Match c a U V) : Stepwise.owners a = c.owners := by
  induction h with
  | done o => exact book_owners o
  | cut => rfl
  | @send _ _ _ _ w _ _ _ α _ _ _ e =>
    subst e
    rw [owners_send,Stepwise.owners]
    congr 2
    simp [flags,pattern,Function.comp_def]
  | ex _ _ _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ i | turn _ _ _ i | «seal» _ _ _ _ _ i =>
    rw [Ctl.owners,Ctl.claims,fst_under]
    exact congrArg (List.map (Owner.under false)) i
  | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j =>
    rw [Ctl.owners,Ctl.claims,List.map_append,fst_under,fst_under]
    exact congrArg₂ (fun l m => l.map (Owner.under false) ++ m.map (Owner.under true)) i j
  | fire _ _ _ _ _ _ _ _ _ _ _ i j =>
    rw [Ctl.owners,Ctl.claims,List.map_cons,List.map_append,fst_under,fst_under]
    exact congrArg₂ (fun l m => (⟨[],none⟩ : Owner) :: (l.map (Owner.under false) ++
      m.map (Owner.under true))) i j
  | wait _ _ _ _ _ _ _ _ _ i =>
    rw [Ctl.owners,Ctl.claims,List.map_cons,fst_under]
    exact congrArg (fun l => (⟨[],none⟩ : Owner) :: l.map (Owner.under false)) i

/-- The link at an address of a panel. -/
def part : Panel → List Bool → Option Panel
  | a,[] => some a
  | .one _ a,false::π => part a π
  | .two _ a _,false::π => part a π
  | .two _ _ b,true::π => part b π
  | _,_ => none

/-- What a claim says about the drawing. The formula of the cut is the
type of the marked socket, and the right premise of the cut represents
the row stored with the link. A waiting cut has the row on its left,
because its right premise is still being computed. -/
inductive Owned (a : Panel) : Claim → Prop
  | cut {π : List Bool} {n : ℕ} {x y : Slot} {l m : Rows} {s : Site} :
      part a π = some (.cut n x l y m) → s.formula = x.ty → Rep s.right (y::m) →
      Owned a (⟨π,none⟩,s)
  | copy {π : List Bool} {n i : ℕ} {A : Formula} {z x : Slot} {f : Rows} {w : Marks} {s : Site} :
      part a π = some (.send n A z f w) → w[i]? = some (x,true) → x.ty = s.formula →
      A = s.formula → Rep s.right (z::f) → Owned a (⟨π,some i⟩,s)
  | fire {π : List Bool} {n : ℕ} {z : Slot} {f : Rows} {b d : Panel} {s : Site} :
      part a π = some (.two (.fire n z f) b d) → s.formula.dual = z.ty → Rep s.right (z::f) →
      Owned a (⟨π,none⟩,s)
  | wait {π : List Bool} {r : Bool} {n : ℕ} {L D M E : Seq} {y : Slot} {m : Rows} {b : Panel}
      {s : Site} : part a π = some (.one (.wait r n L D M E y m) b) → s.formula = y.ty →
      Owned a (⟨π,none⟩,s)

lemma Owned.one {o : Link} {t : Claim} (h : Owned a t) (d : List Bool) :
    Owned (.one o a) (t.under false d) := by
  cases h with
  | cut e h g => exact .cut (π:=false::_) e h g
  | copy e i h k g => exact .copy (π:=false::_) e i h k g
  | fire e h g => exact .fire (π:=false::_) e h g
  | wait e h => exact .wait (π:=false::_) e h

lemma Owned.left {o : Branch} {t : Claim} (h : Owned a t) (d : List Bool) :
    Owned (.two o a b) (t.under false d) := by
  cases h with
  | cut e h g => exact .cut (π:=false::_) e h g
  | copy e i h k g => exact .copy (π:=false::_) e i h k g
  | fire e h g => exact .fire (π:=false::_) e h g
  | wait e h => exact .wait (π:=false::_) e h

lemma Owned.right {o : Branch} {t : Claim} (h : Owned b t) (d : List Bool) :
    Owned (.two o a b) (t.under true d) := by
  cases h with
  | cut e h g => exact .cut (π:=true::_) e h g
  | copy e i h k g => exact .copy (π:=true::_) e i h k g
  | fire e h g => exact .fire (π:=true::_) e h g
  | wait e h => exact .wait (π:=true::_) e h

/-- Every claimed cut of a related state stands at its marked socket
with a proof of its template copy. -/
theorem Match.owned (h : Match c a U V) : ∀ t ∈ c.claims, Owned a t := by
  induction h with
  | done => exact fun _ m => by cases m
  | cut hp hq hx =>
    intro t m
    cases List.mem_singleton.mp m
    exact .cut (π:=[]) rfl hx.symm hq
  | @send A D Q p w n z f α U V hp e hc hq hz =>
    subst e
    intro t m
    obtain ⟨⟨i,s⟩,m',rfl⟩ := List.mem_map.mp m
    have k := (List.of_mem_zip m').1
    have k' := (List.of_mem_zip m').2
    obtain ⟨j,-,rfl⟩ := List.mem_map.mp k'
    have k := spots_mem.mp k
    simp only [flags,pattern,List.map_map,List.getElem?_map,Option.map_eq_some_iff,
      Function.comp_apply] at k
    obtain ⟨⟨x,b⟩,k,e⟩ := k
    simp only at e
    subst e
    refine .copy (π:=[]) (n:=n) (w:=α) rfl k (hc _ ?_) rfl hq
    exact List.mem_map.mpr ⟨_,List.mem_of_getElem? k,rfl⟩
  | ex _ _ _ _ _ i | wk _ _ i | par _ _ i | ctr _ _ i | turn _ _ _ i | «seal» _ _ _ _ _ i =>
    intro t m
    obtain ⟨t',m',rfl⟩ := List.mem_map.mp m
    exact (i t' m').one _
  | mix _ _ _ _ _ _ i j | tensor _ _ _ _ _ _ i j =>
    intro t m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨t',m',rfl⟩ := List.mem_map.mp m
      exact (i t' m').left _
    · obtain ⟨t',m',rfl⟩ := List.mem_map.mp m
      exact (j t' m').right _
  | fire hA _ _ _ _ hQ hz _ _ _ _ i j =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact .fire (π:=[]) rfl hz.symm hQ
    rcases List.mem_append.mp m with m|m
    · obtain ⟨t',m',rfl⟩ := List.mem_map.mp m
      exact (i t' m').left _
    · obtain ⟨t',m',rfl⟩ := List.mem_map.mp m
      exact (j t' m').right _
  | wait _ _ _ _ _ hy _ _ _ i =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact .wait (π:=[]) rfl hy.symm
    · obtain ⟨t',m',rfl⟩ := List.mem_map.mp m
      exact (i t' m').one _

/-- The present code has as many cuts as the drawing has owners. -/
theorem Match.cuts (h : Match c a U V) : c.code.cuts = (Stepwise.owners a).length := by
  rw [h.owners,← sites_length,← claims_cover h.fine,Ctl.owners,List.length_map,List.length_map]

end PWS.LKStar.Units.Structural.Stepwise
