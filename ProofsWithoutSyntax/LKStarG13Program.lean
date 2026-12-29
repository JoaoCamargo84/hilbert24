import ProofsWithoutSyntax.LKStarG13Listing
import Mathlib.Data.List.Permutation

/-!
# G13 E2: all results of the calculation of G8b

`results` is the finite list of all results of the calculation for two given inputs in rows. It is
computed by recursion on the rank of the cut formula and, for each rank, on the size of the marks.
-/

namespace PWS.LKStar.Compound.Side

open PWS.LKStar.Formula Graph
open Image hiding hit blanks
open Perm (Val)
open Cell

variable {A B : Formula} {x y z u v : Slot} {l m k d e p q r f : Rows} {w t : Marks} {R : Cut}
  {n : ℕ}

/-! ## Joining two premises -/

/-- The results of `Spin`. -/
def spins (x : Slot) (l : Rows) (y : Slot) (m : Rows) :
    Listing (fun r : Slot × Rows => Spin x l y m r.1 r.2) :=
  match x,y with
  | hit a,hit b => (Listing.one (hit (Perm.andVal a b),l ++ m)).congr fun r => by
      constructor
      · rintro rfl; exact .join a b l m
      · rintro h; obtain ⟨z,p⟩ := r; cases h; rfl
  | gap A,hit b => (Listing.one (gap (conj A b.1),l ++ prune (hit b) m)).congr fun r => by
      constructor
      · rintro rfl; exact .left (y:=hit b) A (prune_iff.mpr rfl)
      · rintro h; obtain ⟨z,p⟩ := r; cases h with | left _ h => rw [prune_iff.mp h]; rfl
  | hit a,gap B => (Listing.one (gap (conj a.1 B),prune (hit a) l ++ m)).congr fun r => by
      constructor
      · rintro rfl; exact .right (x:=hit a) B (prune_iff.mpr rfl)
      · rintro h; obtain ⟨z,p⟩ := r; cases h with | right _ h => rw [prune_iff.mp h]; rfl
  | gap A,gap B => ((Listing.one (gap (conj A B),l ++ prune (gap B) m)).or
      (Listing.one (gap (conj A B),prune (gap A) l ++ m))).congr fun r => by
      constructor
      · rintro (rfl|rfl)
        · exact .left (y:=gap B) A (prune_iff.mpr rfl)
        · exact .right (x:=gap A) B (prune_iff.mpr rfl)
      · rintro h; obtain ⟨z,p⟩ := r
        cases h with
        | left _ h => rw [prune_iff.mp h]; exact .inl rfl
        | right _ h => rw [prune_iff.mp h]; exact .inr rfl

lemma len_of (h : ctx l = ctx m) : l.length = m.length := by
  simpa [ctx] using congrArg List.length h

/-- The four blocks of a list with given lengths. -/
def block (l d m : ℕ) (r : Rows) : Rows × Rows × Rows × Rows :=
  (r.take l,(r.drop l).take d,(r.drop (l+d)).take m,r.drop (l+d+m))

lemma block_app {a b c g : Rows} (ha : a.length = n) {i j : ℕ} (hb : b.length = i)
    (hc : c.length = j) : block n i j (a ++ b ++ (c ++ g)) = (a,b,c,g) := by
  subst ha hb hc
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [block,List.append_assoc]
  · simp [block,List.append_assoc]
  · have : (a ++ b ++ (c ++ g)).drop (a.length + b.length) = c ++ g := by
      rw [← List.length_append]; exact List.drop_left ..
    simp only [block,this]; simp
  · have : (a ++ b ++ (c ++ g)).drop (a.length + b.length + c.length) = g := by
      rw [← List.length_append,← List.length_append,← List.append_assoc]
      exact List.drop_left ..
    simp only [block,this]

/-- The results of `Rejoin`. -/
def rejoins (x : Slot) (l d : Rows) (y : Slot) (m e : Rows) :
    Listing (fun r : Slot × Rows × Rows => Rejoin x l d y m e r.1 r.2.1 r.2.2) :=
  ((spins (x.rename even) (tag even l ++ tag even d) (y.rename odd) (tag odd m ++ tag odd e)).bind
    (S:=fun s r => ∃ k, fold (block l.length d.length m.length s.2).2.1
        (block l.length d.length m.length s.2).2.2.2 = some k ∧
      r = (s.1,(block l.length d.length m.length s.2).1 ++
        (block l.length d.length m.length s.2).2.2.1,k))
    fun s => (Listing.option _).bind fun k => .one _).congr fun r => by
  obtain ⟨z,p,k⟩ := r
  constructor
  · rintro ⟨⟨z',s⟩,h,k',hk,e⟩
    cases e
    have hr : ctx s = ctx (l ++ d) ++ ctx (m ++ e) := by simpa using h.types.2
    obtain ⟨a,b,c,g,rfl,ha,hb,hc,hg⟩ := ctx_pieces hr
    rw [block_app (len_of ha) (len_of hb) (len_of hc)] at hk ⊢
    exact ⟨a,b,c,g,h,ha,hb,hc,hg,rfl,fold_iff.mp hk⟩
  · rintro ⟨a,b,c,g,h,ha,hb,hc,hg,rfl,hk⟩
    refine ⟨(z,a ++ b ++ (c ++ g)),h,k,?_,?_⟩ <;>
      dsimp only <;> rw [block_app (len_of ha) (len_of hb) (len_of hc)]
    exact fold_iff.mpr hk

/-- The results of `Parallel`. -/
def parallels (l d m e : Rows) : Listing (fun r : Rows × Rows => Parallel l d m e r.1 r.2) :=
  ((Listing.option (fold (tag even d) (tag odd e))).bind
    (S:=fun k r => r = (tag even l ++ tag odd m,k)) fun k => .one _).congr fun r => by
  obtain ⟨p,k⟩ := r
  simp only [fold_iff,Parallel,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact ⟨_,h,rfl,rfl⟩

/-! ## Two smaller cuts -/

/-- All results of a cut. -/
abbrev Cuts (R : Cut) := ∀ x l y m, Listing (fun r : Rows × Rows => R x l y m r.1 r.2)

def uncons : (s : Rows) → Listing (fun c : Slot × Rows => s = c.1 :: c.2)
  | [] => .empty (by simp)
  | w::b => (Listing.one (w,b)).congr fun c => by
      constructor
      · rintro rfl; rfl
      · intro h; obtain ⟨rfl,rfl⟩ := List.cons.inj h; rfl

def chains (E : Cuts R) (x : Slot) (l : Rows) (y : Slot) (m : Rows) (u v : Slot) (d : Rows) :
    Listing (fun r : Rows × Rows × Rows => Chain R x l y m u v d r.1 r.2.1 r.2.2) :=
  ((E x l u (v::d)).bind (S:=fun s r => ∃ c : Slot × Rows, s.2 = c.1 :: c.2 ∧
      ∃ t : Rows × Rows, R y m c.1 (s.1 ++ c.2) t.1 t.2 ∧ ctx (t.2.take l.length) = ctx l ∧
        r = (t.2.take l.length,t.1,t.2.drop l.length))
    fun s => (uncons s.2).bind fun c => (E y m c.1 (s.1 ++ c.2)).bind fun t => .when _ fun _ => .one _).congr fun r => by
  obtain ⟨p,q,e⟩ := r
  constructor
  · rintro ⟨⟨a,s⟩,h,⟨w,b⟩,hs,⟨q',t⟩,h',ht,e⟩
    cases e
    dsimp only at hs
    subst hs
    exact ⟨a,w,b,h,by rwa [List.take_append_drop],ht⟩
  · rintro ⟨a,w,b,h,h',hp⟩
    have len := len_of hp
    refine ⟨(a,w::b),h,(w,b),rfl,(q,p ++ e),h',?_,?_⟩ <;>
      dsimp only <;> rw [← len] <;> simp [hp]

def orders (E : Cuts R) (x : Slot) (l : Rows) (y : Slot) (m : Rows) (u v : Slot) (d : Rows) :
    Listing (fun r : Rows × Rows × Rows => Orders R x l y m u v d r.1 r.2.1 r.2.2) :=
  (chains E x l y m u v d).or (((chains E y m x l v u d).bind
    (S:=fun s r => r = (s.2.1,s.1,s.2.2)) fun s => .one _).congr fun r => by
      obtain ⟨p,q,e⟩ := r
      constructor
      · rintro ⟨⟨q',p',e'⟩,h,k⟩; cases k; exact h
      · intro h; exact ⟨(q,p,e),h,rfl⟩)

def principals (E : Cuts R) (x : Slot) (l d : Rows) (y : Slot) (m e : Rows) (z : Slot) (f : Rows) :
    Listing (fun r : Rows × Rows => Principal R x l d y m e z f r.1 r.2) :=
  ((Listing.option (unpar z)).bind (S:=fun c r => ∃ s : Rows × Rows × Rows,
      Orders R x (l ++ d) y (m ++ e) c.1 c.2 f s.1 s.2.1 s.2.2 ∧
      (ctx (s.1.take l.length) = ctx l ∧ ctx (s.2.1.take m.length) = ctx m) ∧
      ∃ g, fold (s.1.drop l.length) (s.2.1.drop m.length) = some g ∧
      ∃ k, fold g s.2.2 = some k ∧ r = (s.1.take l.length ++ s.2.1.take m.length,k))
    fun c => (orders E x (l ++ d) y (m ++ e) c.1 c.2 f).bind fun s => .when _ fun _ =>
      (Listing.option _).bind fun g => (Listing.option _).bind fun k => .one _).congr fun r => by
  obtain ⟨out,k⟩ := r
  constructor
  · rintro ⟨⟨u,v⟩,hz,⟨p,q,c⟩,h,⟨hp,hq⟩,g,hg,k',hk,e⟩
    cases e
    refine ⟨u,v,p.take l.length,q.take m.length,p.drop l.length,q.drop m.length,c,g,
      unpar_iff.mp hz,?_,hp,hq,rfl,fold_iff.mp hg,fold_iff.mp hk⟩
    rwa [List.take_append_drop,List.take_append_drop]
  · rintro ⟨u,v,p,q,a,b,c,g,hz,h,hp,hq,rfl,hg,hk⟩
    refine ⟨(u,v),unpar_iff.mpr hz,(p ++ a,q ++ b,c),h,?_,g,?_,k,fold_iff.mpr hk,?_⟩ <;>
      dsimp only <;> rw [← len_of hp,← len_of hq] <;> simp [hp,hq,fold_iff.mpr hg]

/-! ## Rows in another order -/

def tickets : Marks → Rows → Option (List Ticket)
  | [],[] => some []
  | [],_::_ => none
  | (x,false)::w,y::l => if y.ty = x.ty then (tickets w l).map (((x,false),some y) :: ·) else none
  | (_,false)::_,[] => none
  | (x,true)::w,l => (tickets w l).map (((x,true),none) :: ·)

lemma tickets_iff {a : List Ticket} : tickets w l = some a ↔
    (∀ p ∈ a, Fits p) ∧ a.map Prod.fst = w ∧ a.filterMap Prod.snd = l := by
  induction w generalizing l a with
  | nil =>
    cases l with
    | nil =>
      constructor
      · intro h; cases h; simp
      · rintro ⟨_,h,_⟩; cases a <;> [rfl; cases h]
    | cons y l =>
      constructor
      · intro h; cases h
      · rintro ⟨_,h,k⟩
        cases a with
        | nil => cases k
        | cons => cases h
  | cons c w i =>
    obtain ⟨x,_|_⟩ := c
    · cases l with
      | nil =>
        constructor
        · intro h; cases h
        · rintro ⟨g,h,k⟩
          cases a with
          | nil => cases h
          | cons c a =>
            obtain ⟨c,o⟩ := c
            obtain ⟨rfl,h⟩ := List.cons.inj h
            have := g _ (List.mem_cons_self ..)
            cases o with
            | none => cases this
            | some => cases k
      | cons y l =>
        rw [tickets]
        constructor
        · intro h
          split at h
          · next e =>
            obtain ⟨a,j,rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨g,rfl,rfl⟩ := i.mp j
            exact ⟨List.forall_mem_cons.mpr ⟨⟨rfl,e⟩,g⟩,rfl,rfl⟩
          · cases h
        · rintro ⟨g,h,k⟩
          cases a with
          | nil => cases h
          | cons c a =>
            obtain ⟨c,o⟩ := c
            obtain ⟨rfl,j⟩ := List.cons.inj h
            obtain ⟨g₁,g₂⟩ := List.forall_mem_cons.mp g
            cases o with
            | none => cases g₁
            | some =>
              obtain ⟨rfl,k₂⟩ := List.cons.inj k
              rw [ite_eq_left g₁.2,i.mpr ⟨g₂,j,k₂⟩]; rfl
    · rw [tickets]
      constructor
      · intro h
        obtain ⟨a,j,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨g,rfl,rfl⟩ := i.mp j
        exact ⟨List.forall_mem_cons.mpr ⟨rfl,g⟩,rfl,rfl⟩
      · rintro ⟨g,h,k⟩
        cases a with
        | nil => cases h
        | cons c a =>
          obtain ⟨c,o⟩ := c
          obtain ⟨rfl,j⟩ := List.cons.inj h
          obtain ⟨g₁,g₂⟩ := List.forall_mem_cons.mp g
          cases o with
          | some => cases g₁.1
          | none => rw [i.mpr ⟨g₂,j,k⟩]; rfl

def routes (w t : Marks) (l : Rows) : Listing (fun m : Rows => Route w t l m) :=
  ((Listing.option (tickets w l)).bind (S:=fun a m => ∃ b : List Ticket,
      (b ∈ (a.permutations : Multiset (List Ticket)) ∧
      b.map Prod.fst = t) ∧ m = b.filterMap Prod.snd)
    fun a => ((Listing.of _).filter _).bind fun b => .one _).congr fun m => by
  constructor
  · rintro ⟨a,h,b,⟨hb,rfl⟩,rfl⟩
    obtain ⟨g,rfl,rfl⟩ := tickets_iff.mp h
    exact ⟨a,b,((List.mem_permutations ..).mp (Multiset.mem_coe.mp hb)).symm,g,rfl,rfl,rfl,rfl⟩
  · rintro ⟨a,b,hb,g,rfl,rfl,rfl,rfl⟩
    exact ⟨a,tickets_iff.mpr ⟨g,rfl,rfl⟩,b,
      ⟨Multiset.mem_coe.mpr ((List.mem_permutations ..).mpr hb.symm),rfl⟩,rfl⟩

/-- All ways to cut a list in two. -/
def cutsOf {α : Type} (w : List α) : Listing (fun p : List α × List α => w = p.1 ++ p.2) where
  all := ((List.range (w.length+1)).map fun n => (w.take n,w.drop n) : List _)
  spec p := by
    rw [Multiset.mem_coe,List.mem_map]
    constructor
    · rintro ⟨n,_,rfl⟩; exact (List.take_append_drop ..).symm
    · intro h
      refine ⟨p.1.length,by simp [h],?_⟩
      subst h
      simp

/-! ## One rule -/

/-- All results for given marks. -/
abbrev Marked (S : Marks → Rows → Rows → Prop) := ∀ w, Listing (fun r : Rows × Rows => S w r.1 r.2)

variable {S : Marks → Rows → Rows → Prop}

/-- A list with a head for which `f` gives a list. -/
def heads {α : Type} (o : Bool) {T : Slot → Marks → α → Prop} (w : Marks)
    (f : ∀ u t, Listing (T u t)) : Listing (fun r => ∃ u t, w = (u,o)::t ∧ T u t r) :=
  match w with
  | [] => .empty (by simp)
  | (u,o')::t => (Listing.when (o' = o) fun _ => f u t).congr fun r => by
      constructor
      · rintro ⟨rfl,h⟩; exact ⟨u,t,rfl,h⟩
      · rintro ⟨u',t',h,k⟩
        obtain ⟨e,rfl⟩ := List.cons.inj h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨rfl,k⟩

/-- The three rules for axioms. -/
def leaves (o o' : Bool) (w : Marks) : Listing
    (fun p : ℕ × ℕ => w = [(hit (atom p.1 false p.2),o),(hit (atom p.1 true p.2),o')]) :=
  ((heads o w fun u t => (unatom u).bind fun a => Listing.when
    (a.2.1 = false ∧ t = [(hit (atom a.1 true a.2.2),o')]) fun _ => .one (a.1,a.2.2)).congr
    fun p => by
  constructor
  · rintro ⟨u,t,rfl,⟨a,s,i⟩,rfl,⟨rfl,rfl⟩,rfl⟩; rfl
  · rintro rfl; exact ⟨_,_,rfl,(p.1,false,p.2),rfl,⟨rfl,rfl⟩,rfl⟩)

/-- Rules with one premise and a row in use at the head. -/
def pars (F : Marked S) (w : Marks) : Listing (fun r : Rows × Rows => ∃ x y a b w' l d,
    (x.val ≠ none ∨ y.val ≠ none) ∧ S ((x,false)::(y,false)::w') (a::b::l) d ∧
      w = (Compound.par x y,false)::w' ∧ r = (Compound.par a b::l,d)) :=
  (heads false w fun u t => (Listing.option (unpar u)).bind fun c =>
    Listing.when (c.1.val ≠ none ∨ c.2.val ≠ none) fun _ =>
      (F ((c.1,false)::(c.2,false)::t)).bind fun s => (uncons s.1).bind fun a =>
        (uncons a.2).bind fun b => .one (Compound.par a.1 b.1::b.2,s.2)).congr fun r => by
  constructor
  · rintro ⟨u,t,rfl,⟨x,y⟩,hu,o,⟨s,d⟩,h,⟨a,s'⟩,hs,⟨b,l⟩,hs',rfl⟩
    dsimp only at hs hs' h o
    subst hs hs'
    obtain rfl := unpar_iff.mp hu
    exact ⟨x,y,a,b,t,l,d,o,h,rfl,rfl⟩
  · rintro ⟨x,y,a,b,t,l,d,o,h,rfl,rfl⟩
    exact ⟨_,t,rfl,(x,y),unpar_iff.mpr rfl,o,(a::b::l,d),h,(a,b::l),rfl,(b,l),rfl,rfl⟩

def sums (F : Marked S) (w : Marks) : Listing (fun r : Rows × Rows => ∃ x y u a b c w' l d,
    (x.val ≠ none ∧ y.val ≠ none) ∧ AddCell x y u ∧ AddCell a b c ∧
      S ((x,false)::(y,false)::w') (a::b::l) d ∧ w = (u,false)::w' ∧ r = (c::l,d)) :=
  (heads false w fun u t => (summands u).bind fun c =>
    Listing.when (c.1.val ≠ none ∧ c.2.val ≠ none) fun _ =>
      (F ((c.1,false)::(c.2,false)::t)).bind fun s => (uncons s.1).bind fun a =>
        (uncons a.2).bind fun b => (Listing.option (plus a.1 b.1)).bind fun c =>
          .one (c::b.2,s.2)).congr fun r => by
  constructor
  · rintro ⟨u,t,rfl,⟨x,y⟩,hu,o,⟨s,d⟩,h,⟨a,s'⟩,hs,⟨b,l⟩,hs',c,hc,rfl⟩
    dsimp only at hs hs' h o hu hc
    subst hs hs'
    exact ⟨x,y,u,a,b,c,t,l,d,o,hu,plus_iff.mp hc,h,rfl,rfl⟩
  · rintro ⟨x,y,u,a,b,c,t,l,d,o,hu,hc,h,rfl,rfl⟩
    exact ⟨_,t,rfl,(x,y),hu,o,(a::b::l,d),h,(a,b::l),rfl,(b,l),rfl,c,plus_iff.mpr hc,rfl⟩

def splits (F : Marked S) (w : Marks) : Listing (fun r : Rows × Rows => ∃ x y u w' l d,
    (x.val ≠ none ∧ y.val ≠ none) ∧ AddCell x y u ∧
      S ((x,true)::(y,true)::w') l d ∧ w = (u,true)::w' ∧ r = (l,d)) :=
  (heads true w fun u t => (summands u).bind fun c =>
    Listing.when (c.1.val ≠ none ∧ c.2.val ≠ none) fun _ =>
      F ((c.1,true)::(c.2,true)::t)).congr fun r => by
  constructor
  · rintro ⟨u,t,rfl,⟨x,y⟩,hu,o,h⟩
    exact ⟨x,y,u,t,_,_,o,hu,h,rfl,rfl⟩
  · rintro ⟨x,y,u,t,l,d,o,hu,h,rfl,rfl⟩
    exact ⟨_,t,rfl,(x,y),hu,o,h⟩

def mixes (F : Marked S) (w : Marks) : Listing (fun r : Rows × Rows => ∃ w₁ w₂ l m d e,
    S w₁ l d ∧ S w₂ m e ∧ Parallel l d m e r.1 r.2 ∧ w = w₁ ++ w₂) :=
  ((cutsOf w).bind fun c => (F c.1).bind fun s => (F c.2).bind fun s' =>
    parallels s.1 s.2 s'.1 s'.2).congr fun r => by
  constructor
  · rintro ⟨⟨w₁,w₂⟩,rfl,⟨l,d⟩,h,⟨m,e⟩,h',k⟩; exact ⟨w₁,w₂,l,m,d,e,h,h',k,rfl⟩
  · rintro ⟨w₁,w₂,l,m,d,e,h,h',k,rfl⟩; exact ⟨(w₁,w₂),rfl,(l,d),h,(m,e),h',k⟩

/-- Both premises of a conjunction. -/
def pairs (F : Marked S) (o : Bool) (w : Marks) :
    Listing (fun r : (Val ℕ × Val ℕ) × (Slot × Rows × Rows) × (Slot × Rows × Rows) => ∃ w₁ w₂,
      S ((hit r.1.1,false)::w₁) (r.2.1.1::r.2.1.2.1) r.2.1.2.2 ∧
      S ((hit r.1.2,false)::w₂) (r.2.2.1::r.2.2.2.1) r.2.2.2.2 ∧
      w = (hit (Perm.andVal r.1.1 r.1.2),o)::(w₁ ++ w₂)) :=
  (heads o w fun u t => (unand u).bind fun a => (cutsOf t).bind fun c =>
    (F ((hit a.1,false)::c.1)).bind fun s => (uncons s.1).bind fun x =>
      (F ((hit a.2,false)::c.2)).bind fun s' => (uncons s'.1).bind fun y =>
        .one (a,(x.1,x.2,s.2),(y.1,y.2,s'.2))).congr fun r => by
  constructor
  · rintro ⟨u,t,rfl,⟨a,b⟩,rfl,⟨w₁,w₂⟩,rfl,⟨s,d⟩,h,⟨x,l⟩,hs,⟨s',e⟩,h',⟨y,m⟩,hs',rfl⟩
    dsimp only at hs hs' h h'
    subst hs hs'
    exact ⟨w₁,w₂,h,h',rfl⟩
  · obtain ⟨⟨a,b⟩,⟨x,l,d⟩,⟨y,m,e⟩⟩ := r
    rintro ⟨w₁,w₂,h,h',rfl⟩
    exact ⟨_,_,rfl,(a,b),rfl,(w₁,w₂),rfl,(x::l,d),h,(x,l),rfl,(y::m,e),h',(y,m),rfl,rfl⟩

def tensors (F : Marked S) (w : Marks) : Listing (fun r : Rows × Rows => ∃ a b x y u w₁ w₂ l m d e p,
    S ((hit a,false)::w₁) (x::l) d ∧ S ((hit b,false)::w₂) (y::m) e ∧
      Rejoin x l d y m e u p r.2 ∧ w = (hit (Perm.andVal a b),false)::(w₁ ++ w₂) ∧ r.1 = u::p) :=
  ((pairs F false w).bind (S:=fun s r => ∃ t : Slot × Rows × Rows,
      Rejoin s.2.1.1 s.2.1.2.1 s.2.1.2.2 s.2.2.1 s.2.2.2.1 s.2.2.2.2 t.1 t.2.1 t.2.2 ∧
        r = (t.1::t.2.1,t.2.2))
    fun s => (rejoins ..).bind fun t => .one _).congr fun r => by
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨x,l,d⟩,⟨y,m,e⟩⟩,⟨w₁,w₂,h,h',rfl⟩,⟨u,p,k⟩,j,rfl⟩
    exact ⟨a,b,x,y,u,w₁,w₂,l,m,d,e,p,h,h',j,rfl,rfl⟩
  · obtain ⟨_,k⟩ := r
    rintro ⟨a,b,x,y,u,w₁,w₂,l,m,d,e,p,h,h',j,rfl,rfl⟩
    exact ⟨((a,b),(x,l,d),(y,m,e)),⟨w₁,w₂,h,h',rfl⟩,(u,p,k),j,rfl⟩

def fires (E : Cuts R) (F : Marked S) (A : Formula) (z : Slot) (f : Rows) (w : Marks) :
    Listing (fun r : Rows × Rows => ∃ a b x y w₁ w₂ l m d e, conj a.1 b.1 = A ∧
      S ((hit a,false)::w₁) (x::l) d ∧ S ((hit b,false)::w₂) (y::m) e ∧
      Principal R x l d y m e z f r.1 r.2 ∧ w = (hit (Perm.andVal a b),true)::(w₁ ++ w₂)) :=
  ((pairs F true w).bind (S:=fun s r => conj s.1.1.1 s.1.2.1 = A ∧
      Principal R s.2.1.1 s.2.1.2.1 s.2.1.2.2 s.2.2.1 s.2.2.2.1 s.2.2.2.2 z f r.1 r.2)
    fun s => .when _ fun _ => principals E ..).congr fun r => by
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨x,l,d⟩,⟨y,m,e⟩⟩,⟨w₁,w₂,h,h',rfl⟩,j,i⟩
    exact ⟨a,b,x,y,w₁,w₂,l,m,d,e,j,h,h',i,rfl⟩
  · rintro ⟨a,b,x,y,w₁,w₂,l,m,d,e,j,h,h',i,rfl⟩
    exact ⟨((a,b),(x,l,d),(y,m,e)),⟨w₁,w₂,h,h',rfl⟩,j,i⟩

/-- The results of one rule. -/
def steps (E : Cuts R) (F : Marked S) (A : Formula) (z : Slot) (f : Rows) :
    Marked (Step S R A z f) := fun w =>
  (((leaves false false w).bind (S:=fun p r => r = ([hit (atom p.1 false p.2),
      hit (atom p.1 true p.2)],blanks (ctx f))) fun p => .one _).or <|
    ((leaves true false w).bind (S:=fun p r => lit p.1 false = A ∧ r = ([z],f))
      fun p => .when _ fun _ => .one _).or <|
    ((leaves false true w).bind (S:=fun p r => lit p.1 true = A ∧ r = ([z],f))
      fun p => .when _ fun _ => .one _).or <|
    (pars F w).or <| (sums F w).or <| (splits F w).or <| (mixes F w).or <| (tensors F w).or <|
      fires E F A z f w).congr fun r => by
  obtain ⟨p,k⟩ := r
  constructor
  · rintro (⟨⟨a,i⟩,rfl,h⟩|⟨⟨a,i⟩,rfl,e,h⟩|⟨⟨a,i⟩,rfl,e,h⟩|⟨x,y,a,b,w,l,d,o,h,rfl,k⟩|
      ⟨x,y,u,a,b,c,w,l,d,o,h₁,h₂,h,rfl,k⟩|⟨x,y,u,w,l,d,o,h₁,h,rfl,k⟩|⟨w₁,w₂,l,m,d,e,h,h',j,rfl⟩|
      ⟨a,b,x,y,u,w₁,w₂,l,m,d,e,p,h,h',j,rfl,k⟩|⟨a,b,x,y,w₁,w₂,l,m,d,e,i,h,h',j,rfl⟩)
    · cases h; exact .ax a i
    · cases h; exact .plugL i e
    · cases h; exact .plugR i e
    · cases k; exact .par o h
    · cases k; exact .sum o.1 o.2 h₁ h₂ h
    · cases k; exact .split o.1 o.2 h₁ h
    · exact .mix h h' j
    · dsimp only at k; subst k; exact .tensor h h' j
    · exact .fire i h h' j
  · intro h
    cases h with
    | ax a i => exact .inl ⟨(a,i),rfl,rfl⟩
    | plugL i e => exact .inr (.inl ⟨(_,i),rfl,e,rfl⟩)
    | plugR i e => exact .inr (.inr (.inl ⟨(_,i),rfl,e,rfl⟩))
    | par o h => exact .inr (.inr (.inr (.inl ⟨_,_,_,_,_,_,_,o,h,rfl,rfl⟩)))
    | sum o o' a b h =>
      exact .inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,⟨o,o'⟩,a,b,h,rfl,rfl⟩))))
    | split o o' a h =>
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,_,_,⟨o,o'⟩,a,h,rfl,rfl⟩)))))
    | mix h h' j =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,_,_,h,h',j,rfl⟩))))))
    | tensor h h' j =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,h',j,rfl,rfl⟩)))))))
    | fire i h h' j =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr ⟨_,_,_,_,_,_,_,_,_,_,i,h,h',j,rfl⟩)))))))

/-! ## The traversal -/

/-- The marks in front of blank rows. -/
def trailing (t : Marks) : Option Seq :=
  if quiet (blanks (ctx (input t))) = t then some (ctx (input t)) else none

lemma trailing_iff {Δ : Seq} : trailing t = some Δ ↔ t = quiet (blanks Δ) := by
  unfold trailing
  constructor
  · intro h
    split at h
    · next e => rw [← Option.some.inj h,e]
    · cases h
  · rintro rfl
    rw [input_quiet,ctx_blanks,ite_eq_left rfl]

def norms (E : Cuts R) (A : Formula) (z : Slot) (f : Rows) : ∀ n, Marked (Norm R A z f n)
  | 0 => fun _ => .empty fun _ h => h
  | n+1 => fun w => ((Listing.of (w.permutations : Multiset Marks)).bind
      (S:=fun w' r => ∃ c : Marks × Marks, w' = c.1 ++ c.2 ∧ ∃ Δ, trailing c.2 = some Δ ∧
        ∃ s : Rows × Rows, Step (Norm R A z f n) R A z f c.1 s.1 s.2 ∧
          ∃ p, Route w' w (s.1 ++ blanks Δ) p ∧ r = (p,s.2))
      fun w' => (cutsOf w').bind fun c => (Listing.option (trailing c.2)).bind fun Δ =>
        (steps E (norms E A z f n) A z f c.1).bind fun s =>
          (routes w' w (s.1 ++ blanks Δ)).bind fun p => .one _).congr fun r => by
    obtain ⟨p,k⟩ := r
    constructor
    · rintro ⟨w',_,⟨t,t'⟩,rfl,Δ,h,⟨l,d⟩,j,p',i,e⟩
      cases e
      dsimp only at h
      rw [trailing_iff.mp h] at i
      exact ⟨t,l,Δ,i,j⟩
    · rintro ⟨t,l,Δ,i,j⟩
      exact ⟨t ++ quiet (blanks Δ),Multiset.mem_coe.mpr
        ((List.mem_permutations ..).mpr (route_perm i)),(t,_),rfl,Δ,trailing_iff.mpr rfl,
        (l,k),j,p,i,rfl⟩

/-! ## All ranks -/

/-- The cut on dual formulas only. -/
def Duly (R : Cut) : Cut := fun x l y m p q => y.ty = x.ty.dual ∧ R x l y m p q

lemma chain_duly (s : Typed R) (a : u.ty = x.ty.dual) (b : v.ty = y.ty.dual) :
    Chain R x l y m u v d p q e ↔ Chain (Duly R) x l y m u v d p q e := by
  constructor
  · rintro ⟨g,w,c,h,k,i⟩
    have t := (s _ _ _ _ _ _ h a).2
    rw [ctx_cons,ctx_cons] at t
    exact ⟨g,w,c,⟨a,h⟩,⟨(List.cons.inj t).1.trans b,k⟩,i⟩
  · rintro ⟨g,w,c,h,k,i⟩; exact ⟨g,w,c,h.2,k.2,i⟩

lemma principal_duly (s : Typed R) (a : z.ty = (conj x.ty y.ty).dual) :
    Principal R x l d y m e z f p k ↔ Principal (Duly R) x l d y m e z f p k := by
  unfold Principal
  refine exists_congr fun u => exists_congr fun v => exists_congr fun p => exists_congr fun q =>
    exists_congr fun a' => exists_congr fun b => exists_congr fun c => exists_congr fun g =>
    and_congr_right fun e => and_congr_left fun _ => ?_
  rw [e,par_ty,dual,disj.injEq] at a
  exact or_congr (chain_duly s a.1 a.2) (chain_duly s a.2 a.1)

theorem norm_duly (s : Typed R) (hz : z.ty = A.dual) {p k : Rows} :
    Norm R A z f n w p k ↔ Norm (Duly R) A z f n w p k := by
  induction n generalizing w p k with
  | zero => rfl
  | succ n i =>
    refine exists_congr fun t => exists_congr fun l => exists_congr fun Δ => and_congr_right fun _ => ?_
    have typ {a b : Val ℕ} {x y : Slot} {t t' : Marks} {l m d d' : Rows} (e : conj a.1 b.1 = A)
        (h : Norm R A z f n ((hit a,false)::t) (x::l) d)
        (h' : Norm R A z f n ((hit b,false)::t') (y::m) d') : z.ty = (conj x.ty y.ty).dual := by
      have tx := (List.cons.inj (h.types s hz)).1
      have ty := (List.cons.inj (h'.types s hz)).1
      rw [tx,ty]; exact hz.trans (congrArg dual e.symm)
    constructor
    · intro h
      cases h with
      | ax a j => exact .ax a j
      | plugL j e => exact .plugL j e
      | plugR j e => exact .plugR j e
      | par o h => exact .par o (i.mp h)
      | sum o o' a b h => exact .sum o o' a b (i.mp h)
      | split o o' a h => exact .split o o' a (i.mp h)
      | mix h h' r => exact .mix (i.mp h) (i.mp h') r
      | tensor h h' r => exact .tensor (i.mp h) (i.mp h') r
      | fire e h h' r => exact .fire e (i.mp h) (i.mp h') ((principal_duly s (typ e h h')).mp r)
    · intro h
      cases h with
      | ax a j => exact .ax a j
      | plugL j e => exact .plugL j e
      | plugR j e => exact .plugR j e
      | par o h => exact .par o (i.mpr h)
      | sum o o' a b h => exact .sum o o' a b (i.mpr h)
      | split o o' a h => exact .split o o' a (i.mpr h)
      | mix h h' r => exact .mix (i.mpr h) (i.mpr h') r
      | tensor h h' r => exact .tensor (i.mpr h) (i.mpr h') r
      | fire e h h' r =>
        exact .fire e (i.mpr h) (i.mpr h') ((principal_duly s (typ e (i.mpr h) (i.mpr h'))).mpr r)

instance : DecidablePred Positive
  | .lit _ _ => isTrue trivial
  | .conj _ _ => isTrue trivial
  | .disj _ _ => isFalse fun h => h

/-- One side receives copies of the other. -/
lemma receive_iff (n : ℕ) (a : y.ty = x.ty.dual) : Receive forest (run forest n) x l y m p q ↔
    Positive x.ty ∧ Norm (Duly (run forest n)) x.ty y m (load ((x,true)::quiet l))
      ((x,true)::quiet l) p q :=
  and_congr_right fun _ => (norm_iff (run_typed n) (gone_pass n) a).trans (norm_duly (run_typed n) a)

/-- All results of the calculation up to rank n. -/
def runs : ∀ n, Cuts (Duly (run forest n))
  | 0 => fun _ _ _ _ => .empty fun _ h => h.2
  | n+1 => fun x l y m => (Listing.when (y.ty = x.ty.dual) fun _ =>
      ((Listing.when (x.val = none) fun _ => .one (l,blanks (ctx m))).or <|
        (Listing.when (y.val = none) fun _ => .one (blanks (ctx l),m)).or <|
        (Listing.when (x.val ≠ none ∧ y.val ≠ none ∧ Positive x.ty) fun _ =>
          norms (runs n) x.ty y m (load ((x,true)::quiet l)) ((x,true)::quiet l)).or
        (Listing.when (x.val ≠ none ∧ y.val ≠ none ∧ Positive y.ty) fun _ =>
          (norms (runs n) y.ty x l (load ((y,true)::quiet m)) ((y,true)::quiet m)).bind
            (S:=fun s r => r = (s.2,s.1)) fun s => .one _))).congr fun r => by
    obtain ⟨p,q⟩ := r
    refine and_congr_right fun a => ?_
    have a' : x.ty = y.ty.dual := turn a
    constructor
    · rintro (⟨o,e⟩|⟨o,e⟩|⟨⟨o,o',h⟩,e⟩|⟨⟨o,o',h⟩,⟨q',p'⟩,e,k⟩)
      · cases e
        cases x with
        | hit => cases o
        | gap A => exact .erase (.left A l y m)
      · cases e
        cases y with
        | hit => cases o
        | gap B => exact .erase (.right x l B m)
      · exact .left o o' ((receive_iff n a).mpr ⟨h,e⟩)
      · cases k; exact .right o o' ((receive_iff n a').mpr ⟨h,e⟩)
    · intro h
      cases h with
      | erase h =>
        cases h with
        | left => exact .inl ⟨rfl,rfl⟩
        | right => exact .inr (.inl ⟨rfl,rfl⟩)
      | left o o' h =>
        obtain ⟨h,e⟩ := (receive_iff n a).mp h
        exact .inr (.inr (.inl ⟨⟨o,o',h⟩,e⟩))
      | right o o' h =>
        obtain ⟨h,e⟩ := (receive_iff n a').mp h
        exact .inr (.inr (.inr ⟨⟨o,o',h⟩,(q,p),e,rfl⟩))

/-- **All results of the calculation of G8b** for given rows. -/
def results (x : Slot) (l : Rows) (y : Slot) (m : Rows) (a : y.ty = x.ty.dual) :
    Listing (fun r : Rows × Rows => Calculate forest x l y m r.1 r.2) :=
  (runs (rank x.ty) x l y m).congr fun _ => and_iff_right a

end PWS.LKStar.Compound.Side
