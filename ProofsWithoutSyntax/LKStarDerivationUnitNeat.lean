import ProofsWithoutSyntax.LKStarDerivationUnitWritten

/-! # LK*W derivations and the end of a phase

The parameter w is false in full LK and true in LK*W, as in G7e. The
derivations of LK*W contract literals and conjunctions only. Copying a
context can still put two truth axioms at the same leaf with the same
links. At the end of a phase LK*W merges them, and its result is again a
derivation of LK*W. Full LK keeps them.

One boundary is enough to see that a phase has ended. So this notion does
not depend on the addresses. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Nice)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood ofW)
open PWS.LKStar.Units.Structural.Weak (WPT)
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Collapse)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Gentzen
open Relation (ReflTransGen)

variable {A B : Formula} {L M N : Seq} {a b c d p q r : Code} {Γ : ASeq} {xs zs : List Addr}
  {w : Bool} {u : Prop} {C : Code → Code} {P Q : Paper Γ}

/-! ## LK*W with cuts -/

/-- A formula that LK*W may contract, which is a literal or a conjunction. -/
def Thick (A : Formula) : Prop := @Perm.contractible narrow A = true

/-- The derivations of LK*W with Mix and cuts. -/
inductive Slim (allow : Prop) : Code → Seq → Prop
  | one : Slim allow .one [top]
  | ax (a : ℕ) : Slim allow (.ax a) [lit a false,lit a true]
  | ex (s : Shuffle) {p : Code} {l : Seq} : Slim allow p l → Slim allow (.ex s p) (s.act l)
  | wk (A : Formula) {p : Code} {l : Seq} : Slim allow p l → Slim allow (.wk A p) (A::l)
  | par {p : Code} {l : Seq} {A B : Formula} :
      Slim allow p (A::B::l) → Slim allow (.par p) (disj A B::l)
  | ctr {p : Code} {l : Seq} {A : Formula} :
      Thick A → Slim allow p (A::A::l) → Slim allow (.ctr p) (A::l)
  | tensor {p q : Code} {l m : Seq} {A B : Formula} :
      Slim allow p (A::l) → Slim allow q (B::m) →
      Slim allow (.tensor l.length p q) (conj A B::(l ++ m))
  | mix {p q : Code} {l m : Seq} :
      Slim allow p l → Slim allow q m → Slim allow (.mix l.length p q) (l ++ m)
  | cut {p q : Code} {l m : Seq} (A : Formula) :
      allow → Slim allow p (A::l) → Slim allow q (A.dual::m) → Slim allow (.cut A p q) (l ++ m)

theorem Slim.judges (h : Slim u p L) : Judges u p L := by
  induction h with
  | one => exact .one
  | ax a => exact .ax a
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut A h _ _ i j => exact .cut A h i j

theorem Slim.admitCuts (h : Slim False p L) : Slim True p L := by
  induction h with
  | one => exact .one
  | ax a => exact .ax a
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr c _ i => exact .ctr c i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut _ h => cases h

theorem Slim.free (h : Slim True p L) (g : Free p L) : Slim False p L := by
  have z := g.zero
  clear g
  induction h with
  | one => exact .one
  | ax a => exact .ax a
  | ex s _ i => exact .ex s (i z)
  | wk A _ i => exact .wk A (i z)
  | par _ i => exact .par (i z)
  | ctr c _ i => exact .ctr c (i z)
  | tensor _ _ i j =>
    obtain ⟨x,y⟩ := Nat.add_eq_zero_iff.mp z
    exact .tensor (i x) (j y)
  | mix _ _ i j =>
    obtain ⟨x,y⟩ := Nat.add_eq_zero_iff.mp z
    exact .mix (i x) (j y)
  | cut => cases z

/-! ## The addressed proofs of LK*W -/

/-- The addressed tree of a cut-free derivation contracts no constant
exactly if the derivation is one of LK*W. -/
theorem sober_write (h : Free p L) (n : Nice zs) (e : zs.length = L.length) :
    Sober (p.write zs) ↔ Slim False p L := by
  constructor
  · intro s
    induction h generalizing zs with
    | one => exact .one
    | ax a => exact .ax a
    | ex t _ i => exact .ex t (i (t.rev.unice n) (by simpa using e) s)
    | wk A _ i =>
      obtain _ | ⟨x,zs⟩ := zs
      · simp at e
      exact .wk A (i (List.pairwise_cons.mp n).2 (by simpa using e) s)
    | par _ i =>
      obtain _ | ⟨x,zs⟩ := zs
      · simp at e
      exact .par (i (n.child2 (d:=0) (e:=1) (by decide)) (by simpa using e) s)
    | @ctr p l A h i =>
      obtain _ | ⟨x,zs⟩ := zs
      · simp at e
      have t := h.printed (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e)
      exact .ctr (s.2 A (by simp only [List.headD_cons,List.tail_cons]; rw [t.eq]; simp [table]))
        (i (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e) s.1)
    | @tensor p q l m A B h g i j =>
      obtain _ | ⟨x,zs⟩ := zs
      · simp at e
      obtain ⟨xs,ys,rfl,a,b⟩ := unpack (v:=l) (w:=m) (u:=zs) (by simpa using e)
      rw [Code.write_tensor a] at s
      exact .tensor (i (split_left n) (by simp [a]) s.1) (j (split_right n) (by simp [b]) s.2)
    | @mix p q l m h g i j =>
      obtain ⟨xs,ys,rfl,a,b⟩ := unpack e
      rw [Code.write_mix a] at s
      exact .mix (i (n.sublist (List.sublist_append_left ..)) a s.1)
        (j (n.sublist (List.sublist_append_right ..)) b s.2)
    | cut _ h => cases h
  · intro s
    clear h
    induction s generalizing zs with
    | one | ax => trivial
    | ex t _ i => exact i (t.rev.unice n) (by simpa using e)
    | wk A _ i =>
      obtain _ | ⟨x,zs⟩ := zs
      · simp at e
      exact i (List.pairwise_cons.mp n).2 (by simpa using e)
    | par _ i =>
      obtain _ | ⟨x,zs⟩ := zs
      · simp at e
      exact i (n.child2 (d:=0) (e:=1) (by decide)) (by simpa using e)
    | @ctr p l A c h i =>
      obtain _ | ⟨x,zs⟩ := zs
      · simp at e
      have t := h.judges.printed (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e)
      refine ⟨i (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e),fun B k => ?_⟩
      simp only [List.headD_cons,List.tail_cons] at k
      rw [t.eq] at k
      simp [table] at k
      exact k ▸ c
    | @tensor p q l m A B h g i j =>
      obtain _ | ⟨x,zs⟩ := zs
      · simp at e
      obtain ⟨xs,ys,rfl,a,b⟩ := unpack (v:=l) (w:=m) (u:=zs) (by simpa using e)
      rw [Code.write_tensor a]
      exact ⟨i (split_left n) (by simp [a]),j (split_right n) (by simp [b])⟩
    | @mix p q l m h g i j =>
      obtain ⟨xs,ys,rfl,a,b⟩ := unpack e
      rw [Code.write_mix a]
      exact ⟨i (n.sublist (List.sublist_append_left ..)) a,
        j (n.sublist (List.sublist_append_right ..)) b⟩
    | cut _ h => cases h

/-- The tree of a cut-free derivation uses rules of LK*W only. -/
lemma write_shape (h : Free p L) (zs : List Addr) : ∃ t : WPT, p.write zs = ofW t := by
  induction h generalizing zs with
  | one => exact ⟨.one _,rfl⟩
  | ax a => exact ⟨.ax _ _ a,rfl⟩
  | ex s _ i => exact i _
  | wk A _ i => obtain ⟨t,e⟩ := i zs.tail; exact ⟨.wk _ A t,congrArg _ e⟩
  | par _ i =>
    obtain ⟨t,e⟩ := i ((0::zs.headD [])::(1::zs.headD [])::zs.tail)
    exact ⟨.un .or₂ _ t,congrArg _ e⟩
  | ctr _ i =>
    obtain ⟨t,e⟩ := i ((2::zs.headD [])::(3::zs.headD [])::zs.tail)
    exact ⟨.un .ctr _ t,congrArg _ e⟩
  | tensor _ _ i j =>
    obtain ⟨t,e⟩ := i ((0::zs.headD [])::zs.tail.take _)
    obtain ⟨s,f⟩ := j ((1::zs.headD [])::zs.tail.drop _)
    exact ⟨.and _ t s,congrArg₂ _ e f⟩
  | mix _ _ i j =>
    obtain ⟨t,e⟩ := i (zs.take _)
    obtain ⟨s,f⟩ := j (zs.drop _)
    exact ⟨.mix t s,congrArg₂ _ e f⟩
  | cut _ h => cases h

theorem strict_iff (o : Boundary Γ zs L) (h : Free p L) :
    Strict (o.print h) ↔ Slim False p L := by
  constructor
  · rintro ⟨t,k,e⟩
    refine (sober_write h o.nice o.len).mp ?_
    have e : p.write zs = ofW t := e
    rw [e]
    exact sober_of k.1
  · intro s
    obtain ⟨t,e⟩ := write_shape h zs
    exact strict_of (p:=o.print h) (t:=t) e (e ▸ (sober_write h o.nice o.len).mpr s)

/-- An ordinary derivation whose tree contracts no constant is translated
into LK*W. The expansions of identities have no contraction. -/
lemma slim_code {p : Raw} (h : p.Free L) (n : Nice zs) (e : zs.length = L.length)
    (s : Sober (p.write zs)) : Slim False p.code L := by
  induction h generalizing zs with
  | one => exact .one
  | ax a => exact .ax a
  | ident A =>
    clear s
    have k : ∀ A : Formula, Slim False (Raw.expand A) [A,A.dual] := by
      intro A
      induction A with
      | top => exact .ex .swap (.wk bot .one)
      | bot => exact .wk bot .one
      | lit c b =>
        cases b with
        | false => exact .ax c
        | true => exact .ex .swap (.ax c)
      | conj A B i j =>
        have t := Slim.tensor (l:=[A.dual]) (m:=[B.dual]) i j
        exact .ex .swap (.par (.ex Raw.roll t))
      | disj A B i j =>
        have t := Slim.tensor (l:=[A]) (m:=[B]) (.ex .swap i) (.ex .swap j)
        exact .par (.ex Raw.roll t)
    exact k A
  | ex t _ i => exact .ex t (i (t.rev.unice n) (by simpa using e) s)
  | wk A _ i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    exact .wk A (i (List.pairwise_cons.mp n).2 (by simpa using e) s)
  | orL B _ i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    exact .par (.ex .swap (.wk B (i (n.child 0) (by simpa using e) s)))
  | orR A _ i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    exact .par (.wk A (i (n.child 1) (by simpa using e) s))
  | par _ i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    exact .par (i (n.child2 (d:=0) (e:=1) (by decide)) (by simpa using e) s)
  | @ctr p l A h i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    have t := h.printed (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e)
    exact .ctr (s.2 A (by simp only [List.headD_cons,List.tail_cons]; rw [t.eq]; simp [table]))
      (i (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e) s.1)
  | @tensor p q l m A B h g i j =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    obtain ⟨xs,ys,rfl,a,b⟩ := unpack (v:=l) (w:=m) (u:=zs) (by simpa using e)
    rw [Raw.write_tensor a] at s
    exact .tensor (i (split_left n) (by simp [a]) s.1) (j (split_right n) (by simp [b]) s.2)
  | @mix p q l m h g i j =>
    obtain ⟨xs,ys,rfl,a,b⟩ := unpack e
    rw [Raw.write_mix a] at s
    exact .mix (i (n.sublist (List.sublist_append_left ..)) a s.1)
      (j (n.sublist (List.sublist_append_right ..)) b s.2)
  | cut _ h => cases h

/-- **Every addressed LK*W proof has a list derivation in LK*W**, at every
enumeration of its target. -/
theorem slim_paper (s : Strict P) (o : Boundary Γ zs L) :
    ∃ (a : Code) (h : Slim False a L), Related P (o.print h.judges) := by
  obtain ⟨p,h,e⟩ := written_paper P o
  have k : Sober (p.write zs) := by
    obtain ⟨t,g,f⟩ := s
    have e : p.write zs = P.tree := e
    rw [e,f]
    exact sober_of g.1
  have c := slim_code h o.nice o.len k
  refine ⟨p.code,c,?_⟩
  have m : h.paper o = P := by
    obtain ⟨x,y,z⟩ := P
    cases e
    rfl
  exact m ▸ related_iff.mpr (h.agree o).1

/-! ## Settling a derivation -/

/-- An ordinary path or, in LK*W, one merge of two truth axioms in a
derivation without garbage. -/
def Tame (w : Bool) (L : Seq) (a b : Code) : Prop :=
  Convert L a b ∨ w = true ∧ Trim L a b ∧ Clean a L

/-- The end of a phase. In LK*W the result is a derivation of LK*W. -/
structure Neat (w : Bool) (L : Seq) (a b : Code) : Prop where
  path : ReflTransGen (Tame w L) a b
  slim : w = true → Slim False b L

lemma Tame.free (h : Tame w L a b) : Free b L := by
  rcases h with h|⟨_,t,c⟩
  · exact h.dst
  · exact (t.clean.mp c).free

lemma tame_free (h : ReflTransGen (Tame w L) a b) (g : Free a L) : Free b L := by
  induction h with
  | refl => exact g
  | tail _ t _ => exact t.free

lemma Neat.free (h : Neat w L a b) (g : Free a L) : Free b L := tame_free h.path g

lemma print_ex {o : Boundary Γ zs L} {s : Shuffle} {K : Seq} (v : Boundary Γ xs K)
    (h : Free a K) (g : Free (.ex s a) L) (e : s.act xs = zs) : o.print g = v.print h := by
  subst e
  simp only [Boundary.print,Code.write,Shuffle.rev_act]

/-- **The end of a phase can be seen at one boundary.** There it is the
notion of G7e for addressed proofs. -/
theorem neat_iff (o : Boundary Γ zs L) (h : Free a L) (g : Free b L) :
    Neat w L a b ↔ Settled w (o.print h) (o.print g) := by
  constructor
  · rintro ⟨p,s⟩
    refine ⟨?_,fun e => (strict_iff o g).mpr (s e)⟩
    clear s
    induction p with
    | refl => exact .refl
    | @tail c d p t i =>
      have f := tame_free p h
      refine (i f).tail ?_
      rcases t with t|⟨e,t,k⟩
      · exact .inl (t.path o)
      · exact .inr ⟨e,_,_,_,_,o,k,t.clean.mp k,.refl _,t,.refl _⟩
  · rintro ⟨p,s⟩
    refine ⟨?_,fun e => (strict_iff o g).mp (s e)⟩
    clear s
    suffices key : ∀ {U V : Paper Γ}, ReflTransGen (Tidy w) U V → U = o.print h →
        ∀ {b : Code} (g : Free b L), Related V (o.print g) → ReflTransGen (Tame w L) a b from
      key p rfl g (.refl _)
    intro U V p e
    induction p with
    | refl => exact fun g k => .single (.inl (convert_of o h g (e ▸ k)))
    | @tail V W _ t i =>
      intro b g k
      rcases t with t|⟨m,xs,K,c,d,v,hc,hd,x,t,y⟩
      · exact i g (t.trans k)
      obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm
        ((List.perm_ext_iff_of_nodup v.enum.1 o.enum.1).mpr
          fun z => (v.enum.2 z).trans (o.enum.2 z).symm)
      obtain rfl := (boundary_act v s).unique o
      have f : Clean (.ex s c) (s.act K) := ⟨_,hc.choose_spec.ex s⟩
      have q := i f.free (x.trans (by rw [print_ex v hc.free f.free rfl]; exact .refl _))
      refine (q.tail (.inr ⟨m,.under (.ex s) t,f⟩)).tail (.inl ?_)
      have f' : Free (.ex s d) (s.act K) := .ex s hd.free
      refine convert_of o f' g ?_
      rw [print_ex v hd.free f' rfl]
      exact y.trans k

/-- In full LK only the equations remain. -/
theorem neat_full (h : Free a L) : Neat false L a b ↔ Convert L a b := by
  constructor
  · intro k
    let o := boundary (Perm.nice_roots L.length) (Perm.roots_length L.length)
    exact convert_of o h (k.free h) (settled_full.mp ((neat_iff o h (k.free h)).mp k))
  · exact fun k => ⟨.single (.inl k),fun e => by cases e⟩

/-- In LK*W the result has the collapsed graph and is in LK*W. -/
theorem neat_weak (o : Boundary Γ zs L) (h : Free a L) (g : Free b L) :
    Neat true L a b ↔ Collapse (o.print h).cp (o.print g).cp ∧ Slim False b L :=
  (neat_iff o h g).trans (settled_weak.trans (and_congr_right fun _ => strict_iff o g))

/-- Every phase can be ended. -/
theorem neat_total (h : Free a L) : ∃ b, Neat w L a b := by
  cases w with
  | false => exact ⟨a,.refl,fun e => by cases e⟩
  | true =>
    let o := boundary (Perm.nice_roots L.length) (Perm.roots_length L.length)
    obtain ⟨Z,c⟩ := PWS.LKStar.Units.Image.collapse_exists (o.print h).cp
    have j : JoinOK Z := c.joinOK.mpr (o.print h).joins
    obtain ⟨q,s,i⟩ := strict_exists (o.print h).target j
      ((PWS.LKStar.Units.Image.unitOK_plain j).mpr c.2)
    obtain ⟨b,g,r⟩ := slim_paper s o
    refine ⟨b,(neat_weak o h g.judges).mpr ⟨?_,g⟩⟩
    exact c.map (iso_refl _) (iso_trans (iso_symm i) (related_iff.mp r))

/-- Ordinary paths before the end do not matter. The result can be
changed by an ordinary path, in LK*W between derivations of LK*W. -/
lemma Neat.change (h : Neat w L a b) (x : Convert L a c) (y : Convert L b d)
    (s : w = true → Slim False d L) : Neat w L c d :=
  ⟨(ReflTransGen.head (.inl x.symm) h.path).tail (.inl y),s⟩

/-! ## Paths of typed steps -/

/-- One typed step of the calculus w. Merging is a step of LK*W only, and
it is never marked as a cut step. -/
def Deed (w : Bool) (L : Seq) (a b : Code) : Prop :=
  (∃ k, Step k L a b) ∨ w = true ∧ Trim L a b

/-- A finite typed path. Every step can be below further rules. -/
abbrev Passage (w : Bool) (L : Seq) := ReflTransGen (Deed w L)

/-- A path with a directed cut reduction. -/
def Directed (w : Bool) (L : Seq) (a b : Code) : Prop :=
  ∃ c d, Passage w L a c ∧ Step true L c d ∧ Passage w L d b

lemma Deed.typed (h : Deed w L a b) : LK a L ∧ LK b L := by
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · exact h.typed
  · exact h.typed

theorem passage_typed (h : Passage w L a b) (t : LK a L) : LK b L := by
  induction h with
  | refl => exact t
  | tail _ e _ => exact e.typed.2

lemma passage_walk (h : Walk L a b) : Passage w L a b := by
  induction h with
  | refl => exact .refl
  | one e => exact .single (.inl ⟨_,e⟩)
  | trans _ _ i j => exact i.trans j

lemma tame_passage (h : ReflTransGen (Tame w L) a b) : Passage w L a b := by
  induction h with
  | refl => exact .refl
  | tail _ t i =>
    refine i.tail ?_
    rcases t with t|⟨e,t,_⟩
    · exact .inl ⟨_,.eqn t⟩
    · exact .inr ⟨e,t⟩

lemma Directed.passage (h : Directed w L a b) : Passage w L a b := by
  obtain ⟨_,_,x,y,z⟩ := h
  exact (x.tail (.inl ⟨_,y⟩)).trans z

lemma Nest.trim (c : Nest N L C) (h : Trim N a b) : Trim L (C a) (C b) := by
  induction c with
  | nil => exact h
  | snoc _ s i => exact .under s i

lemma Nest.passage (c : Nest N L C) (h : Passage w N a b) : Passage w L (C a) (C b) := by
  induction h with
  | refl => exact .refl
  | tail _ e i =>
    refine i.tail ?_
    rcases e with ⟨k,e⟩|⟨e,t⟩
    · exact .inl ⟨k,c.step e⟩
    · exact .inr ⟨e,c.trim t⟩

lemma Nest.directed (c : Nest N L C) (h : Directed w N a b) : Directed w L (C a) (C b) := by
  obtain ⟨_,_,x,y,z⟩ := h
  exact ⟨_,_,c.passage x,c.step y,c.passage z⟩

end PWS.LKStar.Units.Structural.Derivation
