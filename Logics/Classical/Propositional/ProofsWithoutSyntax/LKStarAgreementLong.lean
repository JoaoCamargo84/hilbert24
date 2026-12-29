import ProofsWithoutSyntax.LKStarAgreementCensus

/-!
# Results over two literals

If only one literal of each sign is left after a cut, a result is given by its number of links,
and with n links it needs n - 1 Mix rules. The last step of a run is then a matter of counting,
and tables with several hundred links need not be computed.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Graph (litLabel)
open Image (Annals)
open Perm (Addr ASeq PT)
open Atomic (StrongAt)

/-! ## Two literals -/

/-- The only roots of Ω are literals, and those of sign s lie at g s. -/
def TwoLits (Ω : ASeq) (g : Bool → Addr) : Prop :=
  ∀ z A, Ω z = some A → ∃ x s, A = lit x s ∧ z = g s

namespace TwoLits

variable {Ω : ASeq} {g : Bool → Addr} {X Y : Linking Ω}

lemma loc (h : TwoLits Ω g) (X : Linking Ω) (u : Token X.ι) : X.loc u = (g u.2,[]) := by
  obtain ⟨F,k,s⟩ := X.leaf u
  obtain ⟨x,b,rfl,e⟩ := h _ _ k
  have p : (X.loc u).2 = [] := by
    cases q : (X.loc u).2 with
    | nil => rfl
    | cons => rw [q] at s; exact s.elim
  have := Examples.spot_sign (i:=u.1) (b:=u.2) s
  exact Prod.ext (this ▸ e) p

lemma cross (h : TwoLits Ω g) {l m : Loc} : ¬ (raw Ω).Adj l m := by
  rintro ⟨_,A,k,c⟩
  obtain ⟨_,_,rfl,_⟩ := h _ _ k
  exact c.elim

lemma lifts (h : TwoLits Ω g) (X : Linking Ω) : X.Lifts Set.univ := fun _ _ _ a => (h.cross a).elim

/-- The number of links determines the proof. -/
lemma iso (h : TwoLits Ω g) (e : Fintype.card X.ι = Fintype.card Y.ι) : X.Iso Y :=
  ⟨Fintype.equivOfCardEq e,fun _ _ => iff_of_false (fun a => h.cross (X.hom a))
    fun a => h.cross (Y.hom a),fun u => (h.loc Y _).trans (h.loc X u).symm⟩

/-- A proof with n + 1 links needs exactly n Mix rules. -/
lemma strong (h : TwoLits Ω g) (inc : Perm.Incomp Ω) (Z : Annals Ω) (k : ℕ) :
    StrongAt Z k ↔ Fintype.card (ofAnnals Z).ι = 1 + k := by
  have none (z : Addr) (G : SimpleGraph Z.W) (P) :
      ((Ω z).map fun A => Image.localJoins G A P).getD 0 = 0 := by
    cases e : Ω z with
    | none => rfl
    | some F => obtain ⟨_,_,rfl,_⟩ := h z F e; rfl
  have j : Image.joins Z = 0 := finsum_eq_zero_of_forall_eq_zero fun z => none z _ _
  rw [Examples.strong_links inc,j]
  refine ⟨fun h => h.2.2,fun k => ⟨fun z e => ?_,fun z F e => ?_,k⟩⟩
  · obtain ⟨F,f⟩ := Option.ne_none_iff_exists'.mp e
    obtain ⟨_,s,rfl,rfl⟩ := h z F f
    obtain ⟨i⟩ := ofAnnals_live Z
    exact (ofAnnals_reaches Z _).mp ⟨(i,s),trivial,congrArg Prod.fst (h.loc _ (i,s))⟩
  · obtain ⟨_,_,rfl,_⟩ := h z F e; trivial

end TwoLits

namespace Eval

variable {F : ℕ → Formula} {K : List ℕ} {T R : Tab} {S : State} {c n : ℕ} {Ω : ASeq}
  {g : Bool → Addr}

/-! ## The numbers of links -/

/-- The number of links after a literal step. -/
def after (c : ℕ) (t : Bool) (T : Tab) : ℕ :=
  Nat.add (size (sift (fun r => cond (there c r t) false (cond (there c r !t) false true)) (rows T 0)))
    (Nat.mul (size (sift (fun r => cond (there c r t) (cond (there c r !t) false true) false)
      (rows T 0))) (size (sift (fun r => cond (there c r t) false true) (rows T 0))))

lemma size_app {α : Type} (l m : List α) : size (app l m) = size l + size m := by
  simp [size_eq]

lemma after_eq (c : ℕ) (t : Bool) (T : Tab) : size (literal c t T) = after c t T := by
  unfold literal after assemble
  rw [size_eq,each_eq,List.length_map,app_eq,List.length_append,each_eq,List.length_map,spread_eq,
    List.length_flatMap]
  simp only [each_eq,List.length_map,List.map_const',List.sum_replicate,smul_eq_mul,size_eq]
  rfl

/-- The tables at the end of all runs, before the last collection. -/
def raws (F : ℕ → Formula) (n : ℕ) : List ℕ → Tab → List Tab :=
  Nat.rec (fun _ _ => [[]]) (fun _ r K T => List.casesOn K [T] fun _ _ =>
    spread (next F K T) fun p => r p.1 p.2) n

lemma raws_complete {t : State} (r : Relation.ReflTransGen Reduce S t) (e : t.cuts = ∅)
    (h : On F K T S) (n : ℕ) : ∃ R ∈ raws F n K T, R = [] ∨ On F [] R t := by
  induction r using Relation.ReflTransGen.head_induction_on generalizing K T n with
  | refl =>
    cases n with
    | zero => exact ⟨[],List.mem_singleton_self _,.inl rfl⟩
    | succ n =>
      obtain rfl := h.nil e
      exact ⟨_,List.mem_singleton_self _,.inr h⟩
  | head st _ ih =>
    cases n with
    | zero => exact ⟨[],List.mem_singleton_self _,.inl rfl⟩
    | succ n =>
      obtain ⟨p,m,o⟩ := h.step st
      obtain ⟨R,k,q⟩ := ih o n
      refine ⟨R,?_,q⟩
      cases K with
      | nil => cases m
      | cons c K =>
        change R ∈ spread (next F (c :: K) T) fun p => raws F n p.1 p.2
        rw [spread_eq]
        exact List.mem_flatMap.mpr ⟨p,m,k⟩

lemma raws_sound (h : On F K T S) (m : R ∈ raws F n K T) :
    R = [] ∨ ∃ t, Relation.ReflTransGen Reduce S t ∧ On F [] R t := by
  induction n generalizing K T S with
  | zero => exact .inl (List.mem_singleton.mp m)
  | succ n ih =>
    cases K with
    | nil => obtain rfl := List.mem_singleton.mp m; exact .inr ⟨S,.refl,h⟩
    | cons c K =>
      change R ∈ spread (next F (c :: K) T) fun p => raws F n p.1 p.2 at m
      rw [spread_eq] at m
      obtain ⟨p,k,m⟩ := List.mem_flatMap.mp m
      obtain ⟨S',r,o⟩ := h.back k
      exact (ih o m).imp_right fun ⟨t,q,l⟩ => ⟨t,.head r q,l⟩

/-- A cut on a literal. -/
def isLit (A : Formula) : Bool :=
  Formula.casesOn A (fun _ _ => false) (fun B _ => Formula.casesOn B (fun _ _ => true)
    (fun _ _ => false) fun _ _ => false) fun _ _ => false

/-- The numbers of links at the end of all runs. The last step is only counted. -/
def ends (F : ℕ → Formula) (n : ℕ) : List ℕ → Tab → List ℕ :=
  Nat.rec (fun _ _ => [0]) (fun n r K T => List.casesOn K [size T] fun c K' =>
    cond (cond (isLit (F c)) (cond (Nat.beq n 0) false (Nat.beq (size K') 0)) false)
      [after c (Formula.casesOn (F c) (fun _ _ => false) (fun B _ => Formula.casesOn B
        (fun _ s => s) (fun _ _ => false) fun _ _ => false) fun _ _ => false) T,
       after c (Formula.casesOn (F c) (fun _ _ => false) (fun B _ => Formula.casesOn B
        (fun _ s => !s) (fun _ _ => false) fun _ _ => false) fun _ _ => false) T]
      (spread (next F (c :: K') T) fun p => r p.1 p.2)) n

lemma ends_eq (F : ℕ → Formula) (n : ℕ) (K : List ℕ) (T : Tab) :
    ends F n K T = (raws F n K T).map size := by
  induction n generalizing K T with
  | zero => rfl
  | succ n ih =>
    cases K with
    | nil => rfl
    | cons c K =>
      change cond _ _ (spread (next F (c :: K) T) fun p => ends F n p.1 p.2) =
        (spread (next F (c :: K) T) fun p => raws F n p.1 p.2).map size
      have usual : (spread (next F (c :: K) T) fun p => ends F n p.1 p.2) =
          (spread (next F (c :: K) T) fun p => raws F n p.1 p.2).map size := by
        rw [spread_eq,spread_eq,List.map_flatMap]
        exact congrArg (fun f => List.flatMap f _) (funext fun p => ih _ _)
      by_cases q : cond (isLit (F c)) (cond (Nat.beq n 0) false (Nat.beq (size K) 0)) false = true
      swap
      · rw [Bool.eq_false_iff.mpr q]; exact usual
      rw [q,Bool.cond_true]
      obtain ⟨a,b⟩ := cond_true_iff.mp q
      obtain ⟨b,d⟩ := cond_false_iff.mp b
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (beq_false.mp b)
      have d := beq_iff.mp d
      rw [size_eq] at d
      obtain rfl := List.length_eq_zero_iff.mp d
      match f : F c with
      | .lit .. | .disj .. | .conj (.conj ..) _ | .conj (.disj ..) _ => rw [f] at a; cases a
      | .conj (.lit x s) B =>
        have e : others c [c] = [] := by
          change cond (cond (Nat.beq c c) false true) [c] [] = _
          rw [beq_iff.mpr rfl]; rfl
        have w : next F [c] T = [([],literal c s T),([],literal c (!s) T)] := by
          change app (nextAt [c] T c (F c)) [] = _
          rw [f,app_eq,List.append_nil]
          change [(others c [c],_),(others c [c],_)] = _
          rw [e]
        rw [w]
        change [after c s T,after c (!s) T] = [size (literal c s T),size (literal c (!s) T)]
        rw [after_eq,after_eq]

/-- The late results have the computed numbers of links. -/
theorem late_ends (p : TwoLits Ω g) (h : On F K T S) (lax : S.X.Lax) (e : S.rest = Ω) (n : ℕ)
    (pos : ∀ m ∈ ends F n K T, m ≠ 0) (m : ℕ) :
    (∃ Z : Annals Ω, Late S Z ∧ Fintype.card (ofAnnals Z).ι = m) ↔ m ∈ ends F n K T := by
  rw [ends_eq] at pos ⊢
  have ne {R} (k : R ∈ raws F n K T) : R ≠ [] := by
    rintro rfl
    exact pos _ (List.mem_map_of_mem k) rfl
  have count {t R} (r : Relation.ReflTransGen Reduce S t) (o : On F [] R t) :
      Fintype.card t.X.core.ι = size R := by
    obtain ⟨_,rest,_⟩ := Run.sound
      (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r) h.ok lax
    obtain rfl : t.Γ = Ω := (State.rest_empty o.none).symm.trans (rest.trans e)
    rw [(Linking.core_self (p.lifts t.X)).card,o.table.card,Fintype.card_fin,size_eq]
  constructor
  · rintro ⟨Z,⟨t,r,c,i⟩,rfl⟩
    obtain ⟨R,k,o⟩ := raws_complete r c h n
    rw [← i.card,count r (o.resolve_left (ne k))]
    exact List.mem_map_of_mem k
  · intro k
    obtain ⟨R,k',rfl⟩ := List.mem_map.mp k
    obtain ⟨t,r,o⟩ := (raws_sound h k').resolve_left (ne k')
    obtain ⟨_,rest,l⟩ := Run.sound
      (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r) h.ok lax
    have c := count r o
    obtain rfl : t.Γ = Ω := (State.rest_empty o.none).symm.trans (rest.trans e)
    have j := (ofAnnals_result t.X l).symm
    exact ⟨t.X.result l,⟨t,r,o.none,j⟩,j.symm.card.trans c⟩

/-! ## A cut -/

/-- The context consists of a literal of each sign. -/
def twoLits (K : Ctx) : Bool :=
  match K with
  | [(_,.lit _ s),(_,.lit _ t)] => cond (alike s t) false true
  | _ => false

lemma twoLits_spec {K : Ctx} (h : twoLits K = true) : ∃ g, TwoLits (seqOf K) g := by
  unfold twoLits at h
  split at h
  · rename_i a x s b y t
    have n : s ≠ t := fun e => by rw [alike_iff.mpr e] at h; cases h
    refine ⟨fun r => if r = s then dec a else dec b,fun z A k => ?_⟩
    have := find_some (c:=code z) k
    rcases List.mem_cons.mp this with q|q
    · obtain ⟨q',rfl⟩ := Prod.mk.inj q
      exact ⟨x,s,rfl,(dec_code z).symm.trans ((congrArg dec q').trans (ite_eq_left rfl).symm)⟩
    · obtain ⟨q',rfl⟩ := Prod.mk.inj (List.mem_singleton.mp q)
      exact ⟨y,t,rfl,(dec_code z).symm.trans ((congrArg dec q').trans (ite_eq_right n.symm).symm)⟩
  · cases h

/-- l lists the numbers of links of all late results, if there are only two literals left. -/
def exactly (k : Trial) (l : List ℕ) : Bool :=
  Option.rec false (fun s => (fun K => cond (twoLits K)
    ((fun L => cond (every (fun n => someOf (Nat.beq n) l) L)
      (cond (every (fun n => someOf (Nat.beq n) L) l) (every (fun n => cond (Nat.beq n 0) false true) l)
        false) false) (ends (scheme k.A K) 8 [128] (join 128 1 2 (table k.x) (table k.y)))) false)
          (remain 1 2 s.1 s.2)) (setting k)

theorem Scene.late_counts {G H : Ctx} {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {x y : PT}
    {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ} (s : Scene G H f)
    (p : (ofAnnals P).Shows (table x).table) (q : (ofAnnals Q).Shows (table y).table)
    {g : Bool → Addr} (two : TwoLits Ω g)
    (pos : ∀ m ∈ ends (scheme A (remain 1 2 G H)) 8 [128] (join 128 1 2 (table x) (table y)), m ≠ 0)
    (m : ℕ) : (∃ Z, EliminateLate f P Q Z ∧ Fintype.card (ofAnnals Z).ι = m) ↔
      m ∈ ends (scheme A (remain 1 2 G H)) 8 [128] (join 128 1 2 (table x) (table y)) := by
  obtain ⟨_,_,a,b,_,c,d⟩ := s.parts
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,_⟩ := s
  have h := flat_clear (n:=7) a b
  have o := start_on f h p q (cuts_spec c) (forms_spec d)
  refine (exists_congr fun Z => and_congr_left fun _ => eliminateLate_iff h).trans ?_
  exact late_ends two o (start_lax h P Q) (start_rest h) 8 pos m

/-- The late results have exactly the numbers of links in l, each one class. -/
theorem exactly_spec {k : Trial} {l : List ℕ} (h : exactly k l = true) (nd : l.Nodup) :
    ∃ c : k.Cut, Lists (Trial.Late c) (l.map fun n => (n,n - 1)) := by
  unfold exactly at h
  cases i : setting k with
  | none => rw [i] at h; cases h
  | some s =>
    rw [i] at h
    obtain ⟨c,s,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) i
    refine ⟨c,?_⟩
    obtain ⟨two,h⟩ := cond_true_iff.mp h
    obtain ⟨sub,h⟩ := cond_true_iff.mp h
    obtain ⟨sup,pos⟩ := cond_true_iff.mp h
    obtain ⟨g,p⟩ := twoLits_spec two
    rw [← s.rest] at p
    have member {n : ℕ} {L : List ℕ} : someOf (Nat.beq n) L = true ↔ n ∈ L := by
      rw [someOf_eq]
      exact ⟨fun ⟨m,k,e⟩ => beq_iff.mp e ▸ k,fun k => ⟨n,k,beq_iff.mpr rfl⟩⟩
    have pos (n) (m : n ∈ l) : n ≠ 0 := by
      have := (every_eq _ _).mp pos n m
      rintro rfl
      cases this
    have all (n) := (every_eq _ _).mp sub n
    have back (n) := (every_eq _ _).mp sup n
    simp only [member] at all back
    have key (m : ℕ) : (∃ Z, Trial.Late c Z ∧ Fintype.card (ofAnnals Z).ι = m) ↔ m ∈ l :=
      (s.late_counts (strong_shows c.left bx) (strong_shows c.right by_) p
        (fun m k => pos m (all m k)) m).trans ⟨all m,back m⟩
    have ex (m : {m // m ∈ l}) := (key m.1).mpr m.2
    choose f hf hc using ex
    refine ⟨l.attach.map f,?_,fun Z => ⟨fun z => ?_,?_⟩,?_⟩
    · refine List.pairwise_map.mpr ((List.nodup_attach.mpr nd).imp fun {m n} ne e => ne ?_)
      exact Subtype.ext ((hc m).symm.trans ((ofAnnals_iso.mpr e).card.trans (hc n)))
    · have m := (key _).mp ⟨Z,z,rfl⟩
      exact ⟨f ⟨_,m⟩,List.mem_map_of_mem (List.mem_attach _ _),
        ofAnnals_iso.mp (p.iso (hc ⟨_,m⟩).symm)⟩
    · rintro ⟨W,m,e⟩
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
      exact (eliminateLate_congr (Image.iso_refl _) (Image.iso_refl _)
        (Image.iso_symm e)).mp (hf n)
    · rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      have : l = l.attach.map Subtype.val := List.attach_map_subtype_val l |>.symm
      suffices ∀ L : List {m // m ∈ l}, List.Forall₂ (fun a c => Fintype.card (ofAnnals (f a)).ι = c ∧
          ∀ k, StrongAt (f a) k ↔ k = c - 1) L (L.map Subtype.val) by
        have t := this l.attach
        rwa [List.attach_map_subtype_val] at t
      intro L
      induction L with
      | nil => exact .nil
      | cons m L ih =>
        refine .cons ⟨hc m,fun k => ?_⟩ ih
        have := pos m.1 m.2
        rw [p.strong s.incomp,hc m]
        omega

end Eval

namespace Sample

/-- The cuts that G8h could not finish. Every result is a bundle of parallel links. -/
def long : List Trial := listed.drop 150 ++ mirrored.drop 150

theorem long_late : ∀ k ∈ long, ∃ c : k.Cut, Lists (Trial.Late c) [(8,7),(12,11),(24,23),(36,35),
    (48,47),(84,83),(192,191),(240,239)] := by
  have h : Eval.every (fun k => Eval.exactly k [8,12,24,36,48,84,192,240]) long = true := by
    decide +kernel
  exact fun k m => Eval.exactly_spec ((Eval.every_eq _ _).mp h k m) (by decide)

end Sample

end PWS.LKStar.Hughes
