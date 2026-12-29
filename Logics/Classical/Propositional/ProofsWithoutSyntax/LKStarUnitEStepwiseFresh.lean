import ProofsWithoutSyntax.LKStarUnitEStepwiseEdge
import ProofsWithoutSyntax.LKStarUnitECutIso

/-! # Fresh names in the box of a literal edge

The box stores the drawings of its two components. Their vertices and
the names of their axiom links are chosen, and another choice gives
another box. The relation does not depend on the choice. It passes from
one box to the other in the middle of a phase, and the pending copies
only get their new names. -/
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
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open PWS.LKStar.Units.Structural.Atomic (Port Wires Allowed Allocation Rename allocate terms grow glue combineTrees Decodes)
open PWS.LKStar.Units.Structural.Elementary (Batch Fresh)

/-! ## Rows and trees -/

section
variable {ι κ μ ι' κ' μ' : Type} {f : ι → ι'} {g : κ → κ'} {h : μ → μ'}
  {m : ι → Expansion μ} {m' : ι' → Expansion μ'} {c : ι → κ → μ} {c' : ι' → κ' → μ'}

lemma exp_ext {α : Type} {s t : Expansion α} (e : s.terms = t.terms) : s = t := by
  cases s; cases t; cases e; rfl

lemma support_rename (g : Graph ι) (f : ι → κ) :
    (g.rename f).support = g.support.map (Prod.map f id) := by
  simp only [support,Graph.rename,Multiset.map_map]; rfl

lemma grow_carry (e : ∀ i, m' (f i) = (m i).map h) (A : Formula) (t : Tree ι A) :
    grow m' A (Tree.rename f A t) = Tree.rename h A (grow m A t) := by
  induction A with
  | bot => exact t.elim
  | lit | top =>
    refine exp_ext ?_
    change (t.terms.map f).bind (fun i => (m' i).terms) =
      (t.terms.bind fun i => (m i).terms).map h
    rw [Multiset.bind_map,Multiset.map_bind]
    exact Multiset.bind_congr fun i _ => by rw [e]; rfl
  | conj A B i j =>
    refine exp_ext ?_
    change (t.terms.map _).map _ = (t.terms.map _).map _
    rw [Multiset.map_map,Multiset.map_map]
    exact Multiset.map_congr rfl fun t _ => Prod.ext (i t.1) (j t.2)
  | disj A B i j => cases t <;> simp [grow,Tree.rename,i,j] <;> rfl

lemma dye_carry (e : ∀ i, m' (f i) = (m i).map h) (x : Cell ι) :
    dye m' (x.rename f) = (dye m x).rename h := by
  cases x with
  | gap => rfl
  | hit v => exact congrArg (fun t => hit ⟨v.1,t⟩) (grow_carry e v.1 v.2)

lemma rename_twice (f : ι → κ) (g : κ → μ) (A : Formula) (t : Tree ι A) :
    Tree.rename g A (Tree.rename f A t) = Tree.rename (g ∘ f) A t := by
  induction A with
  | bot => exact t.elim
  | lit | top => exact exp_ext (Multiset.map_map _ _ _)
  | conj A B i j =>
    refine exp_ext ?_
    change (t.terms.map _).map _ = t.terms.map _
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun t _ => Prod.ext (i t.1) (j t.2)
  | disj A B i j => cases t <;> simp [Tree.rename,i,j] <;> rfl

lemma rename_glue (h : μ → μ') (A : Formula) (a b : Tree μ A) :
    Tree.rename h A (glue A a b) = glue A (Tree.rename h A a) (Tree.rename h A b) := by
  simp only [← Atomic.grow_rename,grow_glue]

lemma combine_rename (h : μ → μ') {A : Formula} (F : ι → Tree μ A) (xs : List ι) :
    (combineTrees A F xs).map (Tree.rename h A) =
      combineTrees A (fun i => Tree.rename h A (F i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [combineTrees,Option.map_some,← ih]
    cases combineTrees A F xs with
    | none => rfl
    | some t => simp [rename_glue]

lemma combine_names {A : Formula} (F : ι' → Tree μ A) (f : ι → ι') (xs : List ι) :
    combineTrees A F (xs.map f) = combineTrees A (fun i => F (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,combineTrees,ih]

lemma pool_carry (e : ∀ i j, c' (f i) (g j) = h (c i j)) (A : Formula) (t : Tree κ A)
    (s : Multiset ι) : pool (fun i => Tree.rename (c' i) A (Tree.rename g A t)) (s.map f) =
      (pool (fun i => Tree.rename (c i) A t) s).map (Tree.rename h A) := by
  induction s using Quot.inductionOn with
  | h xs =>
    change pool _ (Multiset.map f (xs : Multiset ι)) = (pool _ (xs : Multiset ι)).map _
    rw [Multiset.map_coe,pool_list,pool_list,combine_names,combine_rename]
    refine congrArg (fun F => combineTrees A F xs) (funext fun i => ?_)
    rw [rename_twice,rename_twice]
    exact congrArg (fun f => Tree.rename f A t) (funext fun j => e i j)

lemma cell_rename {A : Formula} (h : μ → μ') (o : Option (Tree μ A)) :
    (cellAt A o).rename h = cellAt A (o.map (Tree.rename h A)) := by cases o <;> rfl

lemma clones_carry (e : ∀ i j, c' (f i) (g j) = h (c i j)) (s : Multiset ι) (l : Row κ) :
    clones c' (s.map f) (tag g l) = tag h (clones c s l) := by
  unfold clones tag
  rw [List.map_map,List.map_map]
  refine List.map_congr_left ?_
  rintro (A|⟨A,t⟩) _
  · rfl
  · change cellAt A (pool _ _) = (cellAt A (pool _ _)).rename h
    rw [cell_rename,← pool_carry e]

/-! ## Marked rows -/

/-- Rename the wires of a marked row. -/
def relabel (f : ι → κ) (α : Roster ι) : Roster κ := α.map fun t => (t.1.rename f,t.2)

variable {α : Roster ι}

@[simp] lemma relabel_stamp (f : ι → κ) : stamp (relabel f α) = stamp α := by
  simp only [stamp,relabel,List.map_map]
  refine List.map_congr_left ?_
  rintro ⟨_|_,_⟩ _ <;> rfl

@[simp] lemma relabel_whole (f : ι → κ) : whole (relabel f α) = tag f (whole α) := by
  simp [whole,relabel,tag,Function.comp_def]

@[simp] lemma relabel_kept (f : ι → κ) : kept (relabel f α) = tag f (kept α) := by
  induction α with
  | nil => rfl
  | cons x α i =>
    rcases x with ⟨x,_|_⟩
    · exact congrArg (List.cons _) i
    · exact i

@[simp] lemma relabel_lots (f : ι → κ) : lots (relabel f α) = (lots α).map f := by
  induction α with
  | nil => rfl
  | cons x α i =>
    rcases x with ⟨x,_|_⟩
    · change lots ((_,false)::relabel f α) = _
      rw [lots_false,lots_false,i]
    · change lots ((x.rename f,true)::relabel f α) = _
      rw [lots_true,lots_true,i,Multiset.map_add]
      congr 1
      cases x with
      | gap => rfl
      | hit v =>
        change (graph (v.rename f)).support.map _ = ((graph v).support.map _).map _
        rw [show graph (v.rename f) = (graph v).rename f from (extract_rename f v.1 v.2).symm,
          support_rename,Multiset.map_map,Multiset.map_map]
        rfl

lemma relabel_act (f : ι → κ) (s : Shuffle) : relabel f (s.act α) = s.act (relabel f α) :=
  Shuffle.map ..

/-! ## The pending copies of one phase -/

variable {P : Stock ι κ μ} {P' : Stock ι' κ' μ'} {p : Code} {l : Row ι} {I : Row ι}
  {S T : Multiset ι} {d : Ctl}

/-- Two collections of fixed data that differ by three renamings. -/
structure Carries (P : Stock ι κ μ) (P' : Stock ι' κ' μ') (f : ι → ι') (g : κ → κ')
    (h : μ → μ') : Prop where
  atom : P'.atom = P.atom
  sign : P'.sign = P.sign
  move : ∀ i, P'.move (f i) = (P.move i).map h
  copy : ∀ i j, P'.copy (f i) (g j) = h (P.copy i j)
  head : P'.head = P.head.map g
  row : P'.row = tag g P.row
  code : P'.code = P.code

lemma Carries.face (F : Carries P P' f g h) : P'.face = P.face := by
  rw [Stock.face,Stock.face,F.atom,F.sign]

lemma Carries.width (F : Carries P P' f g h) : P'.row.length = P.row.length := by
  rw [F.row,tag_len]

theorem Holds.carry [Fintype ι] [Nonempty ι] [Fintype ι'] (h : Holds p l)
    (i : Function.Injective f) : Holds p (tag f l) := by
  obtain ⟨q,u,v⟩ := h.firm
  have n : (ends l).Nodup := by
    have t : (ends (tag serial l)).Nodup := (Rep.sound h).nd
    rw [ends_tag] at t
    exact t.of_map _
  have k := holds_of (v.rename f).paint (by
    rw [ends_tag]; exact n.map (i.prodMap Function.injective_id))
  exact k.change (by rw [ctx_tag]; exact u.symm)

lemma solo_carry (e : ∀ i, P'.move (f i) = (P.move i).map h) (x : Cell ι)
    (s : SoloCell P.move x) : SoloCell P'.move (x.rename f) := by
  cases x with
  | gap => intro v e; cases e
  | hit a =>
    intro v q u w m r
    cases q
    rw [show graph (a.rename f) = (graph a).rename f from (extract_rename f a.1 a.2).symm] at m
    obtain ⟨⟨u',w'⟩,n,k⟩ := Multiset.mem_map.mp m
    cases k
    obtain ⟨j,o⟩ := s a rfl u' _ n r
    exact ⟨h j,by change P'.move (f u'.1) = _; rw [e,o]; rfl⟩

theorem Good.carry (F : Carries P P' f g h) (i : Function.Injective f) (a : Good P α) :
    Good P' (relabel f α) where
  charged := by rw [relabel_stamp,F.face]; exact a.charged
  vital := by
    intro x m e
    obtain ⟨y,n,rfl⟩ := List.mem_map.mp m
    exact val_rename f (a.vital y n e)
  idle := by
    refine ⟨?_,?_⟩
    · intro j m
      rw [relabel_kept,ends_tag] at m
      obtain ⟨⟨j',b⟩,n,e⟩ := Multiset.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨k,e⟩ := a.idle.1 j' (by rwa [← F.sign])
      exact ⟨h k,by rw [F.move,e]; rfl⟩
    · intro x m
      rw [relabel_kept] at m
      obtain ⟨y,n,rfl⟩ := List.mem_map.mp m
      exact solo_carry F.move y (a.idle.2 y n)
  active := by
    intro j m
    rw [relabel_lots] at m
    obtain ⟨j',n,rfl⟩ := Multiset.mem_map.mp m
    rw [F.move,a.active j' n,F.head]
    refine exp_ext ?_
    change (P.head.terms.map _).map _ = (P.head.terms.map _).map _
    rw [Multiset.map_map,Multiset.map_map]
    exact Multiset.map_congr rfl fun k _ => (F.copy j' k).symm
  nd := by
    rw [relabel_whole,ends_tag]
    exact a.nd.map (i.prodMap Function.injective_id)

lemma tag_app' (f : ι → κ) (l m : Row ι) : tag f (l ++ m) = tag f l ++ tag f m :=
  List.map_append

lemma Carries.value (F : Carries P P' f g h) (I : Row ι) (S : Multiset ι) :
    (tag f I).map (dye P'.move) ++ clones P'.copy (S.map f) P'.row =
      tag h (I.map (dye P.move) ++ clones P.copy S P.row) := by
  rw [tag_app',F.row,clones_carry F.copy]
  congr 1
  simp only [tag,List.map_map]
  exact List.map_congr_left fun x _ => dye_carry F.move x

/-- The relation of a literal phase does not depend on the names. -/
theorem Trail.carry [Fintype ι] [Nonempty ι] [Fintype ι'] (F : Carries P P' f g h)
    (i : Function.Injective f) (t : Trail P d I S T) :
    Trail P' d (tag f I) (S.map f) (T.map f) := by
  induction t with
  | done e k => subst e; exact .done rfl (by rw [F.value]; exact k.rename h)
  | @send A D Q p w α I S T a b c d e k x y z =>
    subst x y z
    refine .send (α:=relabel f α) (a.trans F.face.symm) (by rw [F.row,ctx_tag]; exact b)
      (c.trans F.code.symm) (by rw [relabel_stamp]; exact d) ?_ (k.carry F i)
      (relabel_kept f).symm (relabel_lots f).symm (relabel_lots f).symm
    rw [relabel_whole]
    exact e.carry i
  | @ex s w c α I S T a b _ j =>
    subst b
    exact .ex (α:=relabel f α) (by rw [relabel_stamp]; exact a)
      (by rw [← relabel_act,relabel_kept]) (by rw [relabel_kept]; exact j)
  | wk e _ j => subst e; exact .wk rfl j
  | par e _ j => subst e; exact .par (by rw [tag_cons,tag_par]; rfl) j
  | ctr e a _ j => subst e; exact .ctr rfl (tag_add f a) j
  | mix a b c d e u _ _ j k =>
    subst d e u
    refine .mix (a.trans (tag_len f _).symm) (b.trans (tag_len f _).symm)
      (by rw [F.width]; exact c) (tag_app' ..) (Multiset.map_add ..) (Multiset.map_add ..) j k
  | tensor a b c d e u _ _ j k =>
    subst d e u
    refine .tensor (a.trans (tag_len f _).symm) (b.trans (tag_len f _).symm)
      (by rw [F.width]; exact c) ?_ (Multiset.map_add ..) (Multiset.map_add ..) j k
    rw [tag_cons,tag_app']
    rfl

end

/-! ## The components of a box -/

section
variable {L L' R R' : Port} {N : NetAt L.ι} {M : NetAt R.ι}

/-- The same component with other vertices and other names. The sequent,
the address of the port and its literal are the same. -/
structure Renaming (L L' : Port) extends Rename L L' where
  seq : L.Γ = L'.Γ
  atom : L.a = L'.a

/-- Isomorphic drawings over the fixed sequent have such a renaming. -/
theorem Renaming.of_same (i : Atomic.Same L L') : Nonempty (Renaming L L') := by
  obtain ⟨l⟩ := i.rename
  obtain ⟨e,u,_⟩ := i
  refine ⟨⟨l,u,?_⟩⟩
  have a := L.lit
  have b := L'.lit
  rw [u,e] at a
  exact (Formula.lit.inj (Option.some.inj (a.symm.trans b))).1

/-- The renamed wires at each root. -/
def renet {ι κ : Type} (f : ι → κ) (N : NetAt ι) : NetAt κ := fun z => (N z).map (Val.rename f)

lemma terms_rename {ι κ : Type} (f : ι → κ) (o : Option (Val ι)) :
    terms (o.map (Val.rename f)) = (terms o).map f := by
  rcases o with _|⟨_|_|_,t⟩ <;> rfl

lemma linked_rename {ι κ : Type} {f : ι → κ} (i : Function.Injective f) (g : Graph ι)
    (u v : Token ι) : (g.rename f).Linked (Prod.map f id u) (Prod.map f id v) ↔
      g.Linked u v := by
  have j : Function.Injective (Prod.map f (id : Bool → Bool)) :=
    i.prodMap Function.injective_id
  have k (u v : Token ι) : (Prod.map f id u,Prod.map f id v) ∈ (g.rename f).edges ↔
      (u,v) ∈ g.edges :=
    Multiset.mem_map_of_injective (j.prodMap j) (a:=(u,v))
  exact or_congr (k u v) (k v u)

namespace Renaming
variable (l : Renaming L L') (r : Renaming R R')

lemma decodes (d : Decodes L.Γ L.g L.rows N) : Decodes L'.Γ L'.g L'.rows (renet l.e N) := by
  have inj := l.e.injective
  have j : Function.Injective (Prod.map l.e (id : Bool → Bool)) :=
    inj.prodMap Function.injective_id
  have back (u : L'.T) : u = Prod.map l.e id (l.e.symm u.1,u.2) :=
    Prod.ext (l.e.apply_symm_apply _).symm rfl
  refine ⟨fun z => ?_,fun z a m => ?_,fun z a m => ?_⟩
  · refine (not_congr Option.map_eq_none_iff).trans ((d.live z).trans ⟨?_,?_⟩)
    · rintro ⟨u,s,e⟩
      exact ⟨_,s,(l.rows z u s).mp e⟩
    · rintro ⟨u,s,e⟩
      rw [back u] at e
      exact ⟨(l.e.symm u.1,u.2),s,(l.rows z (l.e.symm u.1,u.2) s).mpr e⟩
  · obtain ⟨b,n,rfl⟩ := Option.map_eq_some_iff.mp m
    rw [← l.seq]
    exact d.type n
  · obtain ⟨b,n,rfl⟩ := Option.map_eq_some_iff.mp m
    have k := d.exactAt n
    have g : graph (b.rename l.e) = (graph b).rename l.e := (extract_rename l.e b.1 b.2).symm
    rw [g]
    refine ⟨?_,?_,?_⟩
    · funext u s
      rw [back u]
      generalize ((l.e.symm u.1,u.2) : L.T) = w
      have a : PWS.LKStar.Image.recs ((graph b).rename l.e) (Prod.map l.e id w) s ↔ PWS.LKStar.Image.recs (graph b) w s :=
        Multiset.mem_map_of_injective (j.prodMap Function.injective_id) (a:=(w,s))
      rw [k.eq] at a
      exact propext (a.trans (l.rows z w s))
    · rw [support_rename]
      exact k.piece.nd.map j
    · intro u v hu hv
      rw [support_rename] at hu hv
      obtain ⟨u',nu,rfl⟩ := Multiset.mem_map.mp hu
      obtain ⟨v',nv,rfl⟩ := Multiset.mem_map.mp hv
      exact (linked_rename inj _ u' v').trans ((k.piece.adj nu nv).trans (l.adj u' v'))

lemma flat {zs : List Addr} {k : Row L.ι} (h : Flat L.Γ (L.x::zs) N k) :
    Flat L'.Γ (L'.x::zs) (renet l.e N) (tag l.e k) := by
  rw [← l.seq,← l.addr]
  refine ⟨h.enum,by rw [ctx_tag]; exact h.types,?_⟩
  have t := congrArg (List.map (Option.map (Val.rename l.e))) h.slots
  rw [List.map_map,List.map_map] at t
  refine t.trans ?_
  rw [tag,List.map_map]
  exact List.map_congr_left fun x _ => by cases x <;> rfl

lemma hits (N : NetAt L.ι) : terms (renet l.e N L'.x) = (terms (N L.x)).map l.e := by
  rw [← l.addr]; exact terms_rename ..

lemma copy_eq (i : L.ι) (j : R.ι) :
    copy L' R' (l.e i) (r.e j) = l.toRename.wires r.toRename (copy L R i j) := by
  unfold copy
  by_cases k : L.used i
  · have k' := (l.used i).mp k
    simp only [k,k',dite_true]
    rfl
  · have k' := mt (l.used i).mpr k
    simp only [k,k',dite_false]
    rfl

lemma move_eq (ok : Allowed L R) (ok' : Allowed L' R') (d : Decodes L.Γ L.g L.rows N)
    (e : Decodes R.Γ R.g R.rows M) (i : L.ι) :
    (allocate ok' (l.decodes d) (r.decodes e)).replace (l.e i) =
      ((allocate ok d e).replace i).map (l.toRename.wires r.toRename) := by
  have q : l.e i ∈ terms (renet l.e N L'.x) ↔ i ∈ terms (N L.x) := by
    rw [l.hits]
    exact Multiset.mem_map_of_injective l.e.injective
  unfold Allocation.replace
  by_cases k : i ∈ terms (N L.x)
  · have k' := q.mpr k
    simp only [k,k',dite_true]
    refine exp_ext ?_
    change (terms (renet r.e M R'.x)).map _ = ((terms (M R.x)).map _).map _
    rw [r.hits,Multiset.map_map,Multiset.map_map]
    rfl
  · have k' := mt q.mp k
    simp only [k,k',dite_false]
    rfl

end Renaming

end

/-! ## The whole relation -/

variable {b b' : Batch} {xs ys : List Addr} {c : Ctl} {r : Finset b.L.Hit} {o : Bool} {Q : Code}

/-- The decoded components under the new names. -/
def Plan.carry (π : Plan b xs ys) (l : Renaming b.L b'.L) (k : Renaming b.R b'.R) :
    Plan b' xs ys where
  N := renet l.e π.N
  M := renet k.e π.M
  d := l.decodes π.d
  e := k.decodes π.e
  x := π.x.rename l.e
  l := tag l.e π.l
  y := π.y.rename k.e
  m := tag k.e π.m
  left := l.flat π.left
  right := k.flat π.right

variable (l : Renaming b.L b'.L) (k : Renaming b.R b'.R)

/-- The new names of the wires in the result. -/
def wire : Wires b.L b.R → Wires b'.L b'.R := l.toRename.wires k.toRename

lemma Plan.carries (π : Plan b xs ys) {v : Expansion b.R.ι}
    (h : Paint Q (hit ⟨lit b.L.a (!b.L.s),v⟩ :: π.m))
    (h' : Paint Q (hit ⟨lit b'.L.a (!b'.L.s),v.map k.e⟩ :: (π.carry l k).m)) :
    Carries (π.stock h) ((π.carry l k).stock h') l.e k.e (wire l k) where
  atom := l.atom.symm
  sign := l.pol.symm
  move := l.move_eq k b.allowed b'.allowed π.d π.e
  copy := l.copy_eq k
  head := rfl
  row := rfl
  code := rfl

lemma Plan.head (π : Plan b xs ys) {v : Expansion b.R.ι}
    (h : Paint Q (hit ⟨lit b.L.a (!b.L.s),v⟩ :: π.m)) :
    Paint Q (hit ⟨lit b'.L.a (!b'.L.s),v.map k.e⟩ :: (π.carry l k).m) := by
  rw [← l.atom,← l.pol]
  exact h.rename k.e

/-- The pending hits under their new names. -/
def rehit (r : Finset b.L.Hit) : Finset b'.L.Hit := r.map l.hitEquiv.toEmbedding

lemma rehit_pending : pendingOf (rehit l r) = (pendingOf r).map l.e := by
  simp only [pendingOf,rehit,Finset.map_val,Multiset.map_map]
  rfl

lemma Plan.finished (π : Plan b xs ys) :
    (π.carry l k).kept = tag (wire l k) π.kept ∧ (π.carry l k).bank = tag (wire l k) π.bank := by
  constructor
  · unfold Plan.kept
    simp only [Plan.carry,tag,List.map_map]
    exact List.map_congr_left fun x _ => dye_carry (l.move_eq k b.allowed b'.allowed π.d π.e) x
  · unfold Plan.bank Plan.hits
    rw [show terms ((π.carry l k).N b'.L.x) = (terms (π.N b.L.x)).map l.e from l.hits π.N]
    exact clones_carry (l.copy_eq k) _ _

/-- A state that is related to a box is related to the same box with
other names. The set of pending copies is the same up to the names. -/
theorem Cast.carry (l : Renaming b.L b'.L) (k : Renaming b.R b'.R) (h : Cast b o xs ys c r) :
    Cast b' o xs ys c (rehit l r) := by
  cases h with
  | straight π h t =>
    refine .straight (π.carry l k) (π.head l k h) ?_
    rw [rehit_pending]
    have u := t.carry (π.carries l k h (π.head l k h)) l.e.injective
    rwa [show (π.carry l k).hits = π.hits.map l.e from l.hits π.N]
  | done π e h =>
    subst e
    refine .done (π.carry l k) rfl ?_
    rw [(π.finished l k).1,(π.finished l k).2,← tag_app']
    exact h.rename _
  | turned π h n m t =>
    refine .turned (π.carry l k) (π.head l k h) (n.trans (tag_len _ _).symm)
      (m.trans (tag_len _ _).symm) ?_
    rw [rehit_pending]
    have u := t.carry (π.carries l k h (π.head l k h)) l.e.injective
    rwa [show (π.carry l k).hits = π.hits.map l.e from l.hits π.N]
  | shut π e h =>
    subst e
    refine .shut (π.carry l k) rfl ?_
    rw [(π.finished l k).1,(π.finished l k).2,← tag_app']
    exact h.rename _

end PWS.LKStar.Units.Structural.Stepwise
