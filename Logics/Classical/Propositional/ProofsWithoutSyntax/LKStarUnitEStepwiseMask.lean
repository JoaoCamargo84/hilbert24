import ProofsWithoutSyntax.LKStarUnitEStepwiseBook
import ProofsWithoutSyntax.LKStarUnitEGentzenRouting

/-! # Interfaces with one bit per socket

A bank of sockets is described by its formulas and by a bit for each
of them. A socket whose bit is false has no hit now and will never
return one. The bits decide how a suspended exchange returns. Two
sockets of the same formula can only be confused when both are blank,
and then both returned cells are blank as well. -/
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
open PWS.LKStar.Units.Structural.Elementary (Fresh SimpleRow joinOrder)

variable {x y z u v : Slot} {l m d e p q f k a b c g : Rows} {A B : Formula} {K : Set ℕ}
  {U V W T : Mask} {α β : Marks} {s : Shuffle}

/-- The formulas agree, and only a socket with bit true may have a hit. -/
def Within (l : Rows) (U : Mask) : Prop :=
  List.Forall₂ (fun x u => x.ty = u.1 ∧ (bit x = true → u.2 = true)) l U

/-- The bits that a row has now. -/
def look (l : Rows) : Mask := l.map fun x => (x.ty,bit x)

@[simp] lemma look_cons : look (x::l) = (x.ty,bit x)::look l := rfl
@[simp] lemma look_nil : look [] = [] := rfl
@[simp] lemma look_app : look (l ++ m) = look l ++ look m := List.map_append
@[simp] lemma source_look : source (look l) = ctx l := by simp [source,look,ctx,Function.comp_def]
@[simp] lemma source_nil : source [] = [] := rfl

@[simp] lemma within_nil : Within [] [] := .nil

@[simp] lemma within_cons {j : Bool} : Within (x::l) ((A,j)::U) ↔
    (x.ty = A ∧ (bit x = true → j = true)) ∧ Within l U := by
  simp [Within]

lemma within_look (l : Rows) : Within l (look l) := by
  induction l with
  | nil => exact .nil
  | cons x l i => exact .cons ⟨rfl,id⟩ i

lemma Within.types (h : Within l U) : ctx l = source U := by
  induction h with
  | nil => rfl
  | cons a _ i => exact congrArg₂ List.cons a.1 i

lemma Within.size (h : Within l U) : l.length = U.length := List.Forall₂.length_eq h

lemma Within.app (h : Within l U) (g : Within m V) : Within (l ++ m) (U ++ V) := by
  induction h with
  | nil => exact g
  | cons a _ i => exact .cons a i

lemma Within.split (h : Within p (U ++ V)) :
    ∃ l m, p = l ++ m ∧ Within l U ∧ Within m V := by
  induction U generalizing p with
  | nil => exact ⟨[],p,rfl,.nil,h⟩
  | cons u U i =>
    cases h with
    | cons a h =>
      obtain ⟨l,m,rfl,b,c⟩ := i h
      exact ⟨_::l,m,rfl,.cons a b,c⟩

lemma Within.parts (h : Within (l ++ m) (U ++ V)) (e : ctx l = source U) :
    Within l U ∧ Within m V := by
  obtain ⟨a,b,c,i,j⟩ := h.split
  obtain ⟨rfl,rfl⟩ := split_unique (e.trans i.types.symm) c
  exact ⟨i,j⟩

/-- Bits can only decrease along a return. -/
lemma Within.through (h : Within l (look m)) (g : Within m U) : Within l U := by
  induction g generalizing l with
  | nil => exact h
  | cons a _ i =>
    cases h with
    | cons b h => exact .cons ⟨b.1.trans a.1,a.2 ∘ b.2⟩ (i h)

@[simp] lemma bit_rename (r : ℕ → ℕ) (x : Slot) : bit (x.rename r) = bit x := by
  cases x <;> rfl

lemma Within.tag (h : Within l U) (r : ℕ → ℕ) : Within (tag r l) U := by
  induction h with
  | nil => exact .nil
  | cons a _ i => exact .cons ⟨by rw [ty_rename]; exact a.1,by rw [bit_rename]; exact a.2⟩ i

lemma within_blanks (U : Mask) : Within (blanks (source U)) U := by
  induction U with
  | nil => exact .nil
  | cons u U i => exact .cons ⟨rfl,by simp⟩ i

lemma Within.add {i j : Bool} (h : Within (x::y::l) ((A,i)::(B,j)::U)) (a : AddCell x y z) :
    Within (z::l) ((A,i || j)::U) := by
  rw [within_cons,within_cons] at h
  rw [within_cons,bit_add a,a.types.2]
  refine ⟨⟨h.1.1,?_⟩,h.2.2⟩
  simp only [Bool.or_eq_true]
  exact Or.imp h.1.2 h.2.1.2

lemma Within.par {i j : Bool} (h : Within (x::y::l) ((A,i)::(B,j)::U)) :
    Within (par x y::l) ((disj A B,i || j)::U) := by
  rw [within_cons,within_cons] at h
  rw [within_cons,bit_par,par_ty,h.1.1,h.2.1.1]
  refine ⟨⟨rfl,?_⟩,h.2.2⟩
  simp only [Bool.or_eq_true]
  exact Or.imp h.1.2 h.2.1.2

lemma Within.fold (h : Within d V) (g : Within e V) (t : Fold d e k) : Within k V := by
  induction t generalizing V with
  | nil => exact h
  | cons a _ i =>
    cases h with
    | cons b h =>
      cases g with
      | cons c g =>
        refine .cons ⟨a.types.2.trans b.1,fun r => ?_⟩ (i h g)
        rw [bit_add a,Bool.or_eq_true] at r
        exact r.elim b.2 c.2

lemma slice_bit (h : Slice K x y) (r : bit y = true) : bit x = true := by
  cases x with
  | hit => rfl
  | gap A =>
    cases y with
    | gap => exact r
    | hit v =>
      have e : (hit v : Slot).draw = keep K (gap (ι:=ℕ) A).draw := h.spec.2
      rw [show (gap (ι:=ℕ) A).draw = Graph.empty from rfl,keep_empty] at e
      exact (inactive_empty (e ▸ (show (hit v : Slot).draw.Active from
        extract_nonempty v.1 v.2))).elim

lemma Within.slices (h : Within l U) (t : Slices K l m) : Within m U := by
  induction t generalizing U with
  | nil => exact h
  | cons a _ i =>
    cases h with
    | cons b h => exact .cons ⟨a.spec.1.trans b.1,fun r => b.2 (slice_bit a r)⟩ (i h)

lemma Within.spin (h : Within l U) (g : Within m V) (t : Spin x l y m z k) :
    Within k (U ++ V) := by
  cases t with
  | join => exact h.app g
  | left _ t => exact h.app (Within.slices g t)
  | right _ t => exact (Within.slices h t).app g

lemma Within.parallel (h : Within l U) (i : Within d V) (g : Within m W) (j : Within e V)
    (t : Parallel l d m e p k) : Within p (U ++ W) ∧ Within k V := by
  obtain ⟨rfl,t⟩ := t
  exact ⟨(h.tag _).app (g.tag _),(i.tag _).fold (j.tag _) t⟩

lemma Within.rejoin (h : Within l U) (i : Within d V) (g : Within m W) (j : Within e V)
    (t : Rejoin x l d y m e z p k) : Within p (U ++ W) ∧ Within k V := by
  obtain ⟨a,b,c,g',s,ha,hb,hc,hg,rfl,t⟩ := t
  have w := Within.spin ((h.tag even).app (i.tag even)) ((g.tag odd).app (j.tag odd)) s
  obtain ⟨u,v⟩ := w.parts (by rw [ctx_app,ha,hb,h.types,i.types]; simp [source])
  obtain ⟨u,u'⟩ := u.parts (ha.trans h.types)
  obtain ⟨v,v'⟩ := v.parts (hc.trans g.types)
  exact ⟨u.app v,u'.fold v' t⟩

lemma Within.order (r : Bool) (h : Within l U) (g : Within m V) :
    Within (joinOrder r l m) (joinOrder r U V) := by
  cases r <;> simp only [joinOrder,Bool.false_eq_true,ite_true,ite_false]
  · exact h.app g
  · exact g.app h

/-! ## A suspended exchange has one return -/

/-- Marks at different places of a fresh row carry different hits. -/
lemma fresh_tickets {t : List Ticket} (h : Fresh (input (t.map Prod.fst))) :
    ∀ r ∈ t, ∀ w ∈ t, r ≠ w → Disjoint r.1.1.draw.support w.1.1.draw.support := by
  have n : t.Pairwise fun r w => Disjoint r.1.1.draw.support w.1.1.draw.support := by
    induction t with
    | nil => exact .nil
    | cons r t i =>
      rw [List.map_cons,input,List.map_cons,Fresh,ends_cons,Multiset.nodup_add] at h
      refine .cons (fun w m => ?_) (i h.2.1)
      have sub : ∀ (l : Rows) (y : Slot), y ∈ l → y.draw.support ≤ ends l := by
        intro l y m
        induction l with
        | nil => cases m
        | cons x l i =>
          rw [ends_cons]
          rcases List.mem_cons.mp m with rfl|m
          · exact Multiset.le_add_right _ _
          · exact (i m).trans (Multiset.le_add_left _ _)
      exact h.2.2.mono_right (sub _ _ (List.mem_map_of_mem (List.mem_map_of_mem m)))
  have : Std.Symm fun r w : Ticket => Disjoint r.1.1.draw.support w.1.1.draw.support :=
    ⟨fun _ _ h => h.symm⟩
  intro r hr w hw e
  exact n.forall hr hw e

lemma ticket_bits {t : List Ticket} (i : ∀ r ∈ t, Fits r)
    (h : Within (t.filterMap Prod.snd) (look (stay (t.map Prod.fst)))) :
    ∀ r ∈ t, ∀ y, r.2 = some y → bit y = true → bit r.1.1 = true := by
  induction t with
  | nil => simp
  | cons r t j =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp i
    rcases r with ⟨⟨x,_|_⟩,_|y⟩
    · cases a
    · simp only [List.filterMap_cons,List.map_cons,stay_false,look_cons,within_cons] at h
      refine List.forall_mem_cons.mpr ⟨?_,j b h.2⟩
      rintro _ ⟨⟩ e
      exact h.1.2 e
    · exact List.forall_mem_cons.mpr ⟨by simp,j b h⟩
    · cases a.1

/-- Equal marks have equal tickets, so the sockets determine the return. -/
lemma tickets_unique {t : List Ticket} (i : ∀ r ∈ t, Fits r)
    (n : Fresh (input (t.map Prod.fst)))
    (h : Within (t.filterMap Prod.snd) (look (stay (t.map Prod.fst))))
    {r w : Ticket} (hr : r ∈ t) (hw : w ∈ t) (e : r.1 = w.1) : r = w := by
  by_contra o
  have d := fresh_tickets n r hr w hw o
  rw [← e] at d
  have ne : r.1.1.draw.support = 0 := by
    simpa using d
  have blank : bit r.1.1 = false := by
    cases a : r.1.1 with
    | gap => rfl
    | hit v =>
      obtain ⟨u,m⟩ := extract_nonempty v.1 v.2
      rw [a] at ne
      exact (Multiset.notMem_zero u (ne ▸ m)).elim
  have hx := i r hr
  have hy := i w hw
  have cell : ∀ r ∈ t, bit r.1.1 = false → r.2 = if r.1.2 then none else some (gap r.1.1.ty) := by
    intro r hr blank
    have hx := i r hr
    have b := ticket_bits i h r hr
    rcases r with ⟨⟨x,j⟩,_|y⟩
    · change j = true at hx; subst j; rfl
    · obtain ⟨rfl,o⟩ := (show j = false ∧ y.ty = x.ty from hx)
      cases y with
      | gap A => exact congrArg (fun A => some (gap A)) o
      | hit v => exact (Bool.false_ne_true (blank.symm.trans (b _ rfl rfl))).elim
  apply o
  apply Prod.ext e
  rw [cell r hr blank,cell w hw (by rw [← e]; exact blank),e]

lemma perm_unique {t a b : List Ticket} (i : ∀ r ∈ t, ∀ w ∈ t, r.1 = w.1 → r = w)
    (ha : ∀ r ∈ a, r ∈ t) (hb : ∀ r ∈ b, r ∈ t) (e : a.map Prod.fst = b.map Prod.fst) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases e
  | cons r a j =>
    cases b with
    | nil => cases e
    | cons w b =>
      obtain ⟨u,v⟩ := List.cons.inj e
      rw [i r (ha r (by simp)) w (hb w (by simp)) u,
        j (fun r m => ha r (by simp [m])) (fun r m => hb r (by simp [m])) v]

/-- The return of an exchange is the action of the stored word. A return
to the other one of two equal sockets does not satisfy the bits. -/
theorem route_fixed (n : Fresh (input α)) (h : Within l (look (stay α)))
    (e : s.act α = β) (r : Route α β l m) :
    m = (s.residual (flags (pattern α))).act l := by
  obtain ⟨t,b,o,i,rfl,g,rfl,rfl⟩ := r
  subst e
  have q : b = s.act t := by
    refine perm_unique (t:=t) (fun r hr w hw => tickets_unique i n h hr hw)
      (fun r m => o.mem_iff.mpr m) (fun r m => (s.perm t).mem_iff.mpr m) ?_
    rw [g,Shuffle.map]
  rw [q,ticket_action i s]

/-- What an exchange returns still respects the bits of its own bank. -/
lemma route_within (r : Route α β l m) (h : Within l (look (stay α)))
    (g : Within (stay β) U) : Within m U := by
  refine Within.through ?_ g
  obtain ⟨t,b,o,i,rfl,rfl,rfl,rfl⟩ := r
  have c := ticket_bits i h
  have i' : ∀ r ∈ b, Fits r := fun r m => i r (o.mem_iff.mpr m)
  have c' : ∀ r ∈ b, ∀ y, r.2 = some y → bit y = true → bit r.1.1 = true :=
    fun r m => c r (o.mem_iff.mpr m)
  clear o i c h g
  induction b with
  | nil => exact .nil
  | cons r b j =>
    obtain ⟨a,i⟩ := List.forall_mem_cons.mp i'
    obtain ⟨d,c⟩ := List.forall_mem_cons.mp c'
    rcases r with ⟨⟨x,_|_⟩,_|y⟩
    · cases a
    · simp only [List.filterMap_cons,List.map_cons,stay_false,look_cons,within_cons]
      exact ⟨⟨a.2,d y rfl⟩,j i c⟩
    · exact j i c
    · cases a.1

end PWS.LKStar.Units.Structural.Stepwise
