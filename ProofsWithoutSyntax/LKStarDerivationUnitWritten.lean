import ProofsWithoutSyntax.LKStarDerivationUnitRaw
import ProofsWithoutSyntax.LKStarUnitDFExcEq

/-! # Ordinary proofs with units as list derivations

An ordinary cut-free derivation has its own addressed proof tree, with
identities on all formulas and default rules. Its Annals translation is
the one of the translated derivation. Conversely every ordinary proof of
an addressed target is the tree of a list derivation, at every
enumeration of the target. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Derivation

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Gentzen
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Nice URule axOp unOp andOp mixOp Disj)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood idt NWalk fMixes)

variable {A B : Formula} {L M : Seq} {p q r : Raw} {Γ : ASeq} {x y : Addr}
  {zs xs ys : List Addr}

namespace Raw

/-- The addressed proof tree of a cut-free ordinary derivation. It uses
the identity on A and the default rules as they are. -/
def write : Raw → List Addr → FPT
  | .one, zs => .one (zs.headD [])
  | .ax a, zs => .ax (zs.headD []) (zs.tail.headD []) a
  | .ident A, zs => idt (zs.headD []) (zs.tail.headD []) A
  | .ex s p, zs => p.write (s.rev.act zs)
  | .wk A p, zs => .wk (zs.headD []) A (p.write zs.tail)
  | .orL B p, zs => .un (.or₀ B) (zs.headD []) (p.write ((0::zs.headD [])::zs.tail))
  | .orR A p, zs => .un (.or₁ A) (zs.headD []) (p.write ((1::zs.headD [])::zs.tail))
  | .par p, zs =>
    .un .or₂ (zs.headD []) (p.write ((0::zs.headD [])::(1::zs.headD [])::zs.tail))
  | .ctr p, zs =>
    .un .ctr (zs.headD []) (p.write ((2::zs.headD [])::(3::zs.headD [])::zs.tail))
  | .tensor n p q, zs =>
    .and (zs.headD []) (p.write ((0::zs.headD [])::zs.tail.take n))
      (q.write ((1::zs.headD [])::zs.tail.drop n))
  | .mix n p q, zs => .mix (p.write (zs.take n)) (q.write (zs.drop n))
  | .cut .., _ => .star

/-- On the smaller syntax this is the translation used so far. -/
lemma write_raw (p : Code) (zs : List Addr) : (raw p).write zs = p.write zs := by
  induction p generalizing zs with
  | one | ax | cut => rfl
  | _ => simp only [raw,write,Code.write, *]

lemma write_tensor {l : Seq} (e : xs.length = l.length) (p q : Raw) (ys : List Addr) (x : Addr) :
    (tensor l.length p q).write (x::(xs ++ ys)) =
      .and x (p.write ((0::x)::xs)) (q.write ((1::x)::ys)) := by
  simp [write,← e]

lemma write_mix {l : Seq} (e : xs.length = l.length) (p q : Raw) (ys : List Addr) :
    (mix l.length p q).write (xs ++ ys) = .mix (p.write xs) (q.write ys) := by
  simp [write,← e]

lemma idt_good (n : Nice [x,y]) (A : Formula) : FGood (idt x y A) := by
  have d : x ≠ y := fun e => (List.nodup_cons.mp n.nodup).1 (by simp [e])
  have c : (idt x y A).concl = table [x,y] [A,A.dual] := by
    cases A with
    | lit a b =>
      cases b with
      | false => rfl
      | true =>
        funext z
        by_cases e : z = x
        · subst e; simp [idt,FPT.concl,axOp,table,d]
        by_cases f : z = y
        · subst f; simp [idt,FPT.concl,axOp,table,e]; rfl
        · simp [idt,FPT.concl,axOp,table,e,f]
    | top | bot | conj | disj => rfl
  refine ⟨?_,?_⟩
  · cases A with
    | lit a b =>
      cases b with
      | false => exact d
      | true => exact d.symm
    | top | bot | conj | disj => exact ⟨trivial,d⟩
  · rw [c]; exact table_inc n rfl

/-- A default rule on a list of addresses. -/
lemma default_good {t : FPT} {r : URule} {i : ℕ} {C D : Formula} {zs : List Addr} {l : Seq}
    (e : r.digits = [i]) (n : Nice (x::zs)) (h : Printed t (table ((i::x)::zs) (C::l)))
    (f : r.fseq x (table ((i::x)::zs) (C::l)) = some D) (k : zs.length = l.length) :
    FGood (.un r x t) := by
  have c : (FPT.un r x t).concl = table (x::zs) (D::l) := by
    rw [FPT.concl,h.eq,f]
    funext z
    by_cases a : z = x
    · simp [unOp,table,a]
    by_cases b : z = i::x
    · subst z
      simp [unOp,e,table,table_none l (n.not_mem i).2]
    simp [unOp,e,table,a,b]
  refine ⟨⟨h.wf,by rw [h.eq,f]; simp,?_⟩,by rw [c]; exact table_inc n (by simp [k])⟩
  rw [h.eq]
  simp [table,table_none l (List.nodup_cons.mp n.nodup).1]

/-- The expansion of an identity, one connective at a time. -/
lemma ident_walk (n : Nice [x,y]) (A : Formula) :
    NWalk (idt x y A) ((expand A).write [x,y]) := by
  induction A generalizing x y with
  | top => exact NWalk.plaw .eTop Weak.Full.plaw_eTop (idt_good n top) trivial trivial rfl
  | bot => exact NWalk.plaw .eBot Weak.Full.plaw_eBot (idt_good n bot) trivial trivial rfl
  | lit a b => cases b <;> exact .refl _
  | conj A B i j =>
    have h : ∀ d, Nice [d::x,d::y] := fun d => by
      have k := (n.child d)
      have t : Nice [y,d::x] := (List.Perm.swap ..).pairwise k (fun h => h.symm)
      exact (List.Perm.swap ..).pairwise (t.child d) (fun h => h.symm)
    have e : NWalk (.ident x y (conj A B))
        (.un .or₂ y (.and x (idt (0::x) (0::y) A) (idt (1::x) (1::y) B))) :=
      NWalk.plaw .eConj Weak.Full.plaw_eConj (idt_good n (conj A B)) trivial
        ⟨Weak.Full.idt_ordinary _ _ _,Weak.Full.idt_ordinary _ _ _⟩
        (by simp [fMixes,Weak.Full.idt_mixes])
    refine e.trans (NWalk.un ?_)
    have u := i (h 0)
    exact (u.andL (Weak.Full.idt_ordinary _ _ _)).trans
      ((j (h 1)).andR (u.inv.1.mp (Weak.Full.idt_ordinary _ _ _)))
  | disj A B i j =>
    have h : ∀ d, Nice [d::x,d::y] := fun d => by
      have k := (n.child d)
      have t : Nice [y,d::x] := (List.Perm.swap ..).pairwise k (fun h => h.symm)
      exact (List.Perm.swap ..).pairwise (t.child d) (fun h => h.symm)
    have e : NWalk (.ident x y (disj A B))
        (.un .or₂ x (.and y (idt (0::x) (0::y) A) (idt (1::x) (1::y) B))) :=
      NWalk.plaw .eDisj Weak.Full.plaw_eDisj (idt_good n (disj A B)) trivial
        ⟨Weak.Full.idt_ordinary _ _ _,Weak.Full.idt_ordinary _ _ _⟩
        (by simp [fMixes,Weak.Full.idt_mixes])
    refine e.trans (NWalk.un ?_)
    have u := i (h 0)
    exact (u.andL (Weak.Full.idt_ordinary _ _ _)).trans
      ((j (h 1)).andR (u.inv.1.mp (Weak.Full.idt_ordinary _ _ _)))

/-- **The two addressed trees are joined by local rules** that keep the
number of Mix inferences and the wires. -/
theorem Judges.walk (h : p.Free L) (n : Nice zs) (e : zs.length = L.length) :
    NWalk (p.write zs) (p.code.write zs) := by
  induction h generalizing zs with
  | one | ax => exact .refl _
  | ident A =>
    obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩ := zs <;> simp at e
    exact ident_walk n A
  | @ex s p l _ i =>
    exact i (s.rev.nice n) (by simpa using e)
  | @wk A p l _ i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    exact (i (List.pairwise_cons.mp n).2 (by simpa using e)).wk
  | @orL B p l A h i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    have u := i (n.child 0) (by simpa using e)
    have k := h.code.printed (n.child 0) (by simpa using e)
    exact u.un.trans (Weak.Full.fillR (default_good (D:=disj A B) rfl n k
      (by simp [URule.fseq,table]) (by simpa using e)) k.ord)
  | @orR A p l B h i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    have u := i (n.child 1) (by simpa using e)
    have k := h.code.printed (n.child 1) (by simpa using e)
    exact u.un.trans (Weak.Full.fillL (default_good (D:=disj A B) rfl n k
      (by simp [URule.fseq,table]) (by simpa using e)) k.ord)
  | @par p l A B _ i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    exact (i (n.child2 (d:=0) (e:=1) (by decide)) (by simpa using e)).un
  | @ctr p l A _ i =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    exact (i (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e)).un
  | @tensor p q l m A B h g i j =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    obtain ⟨xs,ys,rfl,a,b⟩ := unpack (v:=l) (w:=m) (u:=zs) (by simpa using e)
    have u := i (split_left n) (by simp [a])
    have v := j (split_right n) (by simp [b])
    have o := g.code.ordinary (split_right n) (by simp [b])
    have o' := h.code.ordinary (split_left n) (by simp [a])
    rw [write_tensor a]
    change NWalk _ ((Code.tensor l.length p.code q.code).write (x::(xs ++ ys)))
    rw [Code.write_tensor a]
    exact (u.andL (v.inv.1.mpr o)).trans (v.andR o')
  | @mix p q l m h g i j =>
    obtain ⟨xs,ys,rfl,a,b⟩ := unpack e
    have u := i (n.sublist (List.sublist_append_left ..)) a
    have v := j (n.sublist (List.sublist_append_right ..)) b
    have o := g.code.ordinary (n.sublist (List.sublist_append_right ..)) b
    have o' := h.code.ordinary (n.sublist (List.sublist_append_left ..)) a
    rw [write_mix a]
    change NWalk _ ((Code.mix l.length p.code q.code).write (xs ++ ys))
    rw [Code.write_mix a]
    exact (u.mixL (v.inv.1.mpr o)).trans (v.mixR o')
  | cut _ b => cases b

/-- The addressed tree is an ordinary proof of the same sequent. -/
theorem Judges.printed (h : p.Free L) (n : Nice zs) (e : zs.length = L.length) :
    Printed (p.write zs) (table zs L) := by
  have w := h.walk n e
  have c := h.code.printed n e
  exact ⟨w.sound.structural.1.mpr c.wf,w.concl.trans c.eq,w.inv.1.mpr c.ord⟩

/-- The ordinary proof over the addressed target. -/
def Judges.paper (h : p.Free L) (u : Boundary Γ zs L) : Paper Γ :=
  ⟨p.write zs,u.eq ▸ (h.printed u.nice u.len).proves (table_inc u.nice u.len),
    (h.printed u.nice u.len).ord⟩

/-- **The translation has the Annals translation of the given proof**, at
every boundary. The numbers of Mix inferences are also equal. -/
theorem Judges.agree (h : p.Free L) (u : Boundary Γ zs L) :
    (h.paper u).cp.toData.Iso (u.print h.code).cp.toData ∧
      fMixes (h.paper u).tree = fMixes (u.print h.code).tree := by
  have w := h.walk u.nice u.len
  exact ⟨(Weak.Full.annalsIso_iff_markedEq _ _ _ _).mpr w.sound,w.inv.2.1⟩

end Raw

variable {C : Formula} {K : Seq} {z : Addr} {ws : List Addr} {t s : FPT} {r : URule} {p : Raw}

lemma boundary_act (u : Boundary Γ zs L) (s : Shuffle) : Boundary Γ (s.act zs) (s.act L) :=
  ⟨s.unice u.nice,by rw [Shuffle.length,Shuffle.length,u.len],by
    rw [table_exchange s u.nice.nodup u.len,u.eq]⟩

/-! ## The sockets of the premises -/

lemma sockets_un (h : (FPT.un r x t).WF) (e : Enumerates (FPT.un r x t).concl (x::ys)) :
    Enumerates t.concl (r.digits.map (·::x) ++ ys) := by
  obtain ⟨_,f,n⟩ := h
  obtain ⟨d,m⟩ := e
  obtain ⟨nx,dy⟩ := List.nodup_cons.mp d
  have off : ∀ z ∈ ys, z ≠ x ∧ z ∉ r.digits.map (·::x) := by
    intro z hz
    refine ⟨fun e => nx (e ▸ hz),fun k => (m z).mp (List.mem_cons_of_mem _ hz) ?_⟩
    have a : z ≠ x := fun e => nx (e ▸ hz)
    simp only [FPT.concl,unOp,ite_eq_right a,ite_eq_left k]
  refine ⟨List.nodup_append.mpr ⟨?_,dy,fun a ha b hb e => (off b hb).2 (e ▸ ha)⟩,fun z => ?_⟩
  · refine List.Nodup.map (fun a b e => (List.cons.inj e).1) ?_
    cases r <;> simp [URule.digits]
  rw [List.mem_append]
  constructor
  · rintro (k|k)
    · exact URule.finput_ne_none f k
    · obtain ⟨a,b⟩ := off z k
      have c := (m z).mp (List.mem_cons_of_mem _ k)
      simpa only [FPT.concl,unOp,ite_eq_right a,ite_eq_right b] using c
  · intro k
    by_cases b : z ∈ r.digits.map (·::x)
    · exact .inl b
    have a : z ≠ x := fun e => k (e ▸ n)
    refine .inr ((List.mem_cons.mp ((m z).mpr ?_)).resolve_left a)
    simpa only [FPT.concl,unOp,ite_eq_right a,ite_eq_right b] using k

lemma sockets_mix (d : Disj t.concl s.concl) (e : Enumerates t.concl xs)
    (f : Enumerates s.concl ys) : Enumerates (FPT.mix t s).concl (xs ++ ys) := by
  refine ⟨List.nodup_append.mpr ⟨e.1,f.1,fun a ha b hb k => ?_⟩,fun z => ?_⟩
  · subst k
    exact (d a).elim ((e.2 a).mp ha) ((f.2 a).mp hb)
  · rw [List.mem_append,e.2,f.2]
    simp only [FPT.concl,mixOp,ne_eq,Option.or_eq_none_iff,not_and_or]

lemma sockets_and (h : (FPT.and x t s).WF) (e : Enumerates t.concl ((0::x)::xs))
    (f : Enumerates s.concl ((1::x)::ys)) :
    Enumerates (FPT.and x t s).concl (x::(xs ++ ys)) := by
  obtain ⟨_,_,h₀,h₁,hx,hx',d⟩ := h
  obtain ⟨n₀,e₁⟩ := List.nodup_cons.mp e.1
  obtain ⟨n₁,f₁⟩ := List.nodup_cons.mp f.1
  have el : ∀ z ∈ xs, t.concl z ≠ none := fun z m => (e.2 z).mp (List.mem_cons_of_mem _ m)
  have fl : ∀ z ∈ ys, s.concl z ≠ none := fun z m => (f.2 z).mp (List.mem_cons_of_mem _ m)
  refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨e₁,f₁,fun a ha b hb k => ?_⟩⟩,fun z => ?_⟩
  · rw [List.mem_append]
    rintro (m|m)
    · exact el x m hx
    · exact fl x m hx'
  · subst k
    exact (d a).elim (el a ha) (fl a hb)
  by_cases a : z = x
  · subst z
    have k := Weak.Full.andSeq_live h₀ h₁
    simpa [FPT.concl,andOp] using k
  by_cases b : z = 0::x
  · subst z
    have k : (0::x) ∉ ys := fun m => (d _).elim h₀ (fl _ m)
    simp [FPT.concl,andOp,a,n₀,k]
  by_cases c : z = 1::x
  · subst z
    have k : (1::x) ∉ xs := fun m => (d _).elim (el _ m) h₁
    simp [FPT.concl,andOp,a,n₁,k]
  have u := e.2 z
  have v := f.2 z
  simp only [List.mem_cons,b,c,false_or] at u v
  have k : (FPT.and x t s).concl z = (t.concl z).or (s.concl z) := by
    simp only [FPT.concl,andOp,ite_eq_right a,ite_eq_right b,ite_eq_right c]
  rw [k,List.mem_cons,List.mem_append,u,v]
  simp only [a,false_or,ne_eq,Option.or_eq_none_iff,not_and_or]

/-! ## The derivation -/

/-- It is enough to write the tree at one enumeration. The others only
need an exchange below. -/
lemma turned (h : p.Free K) (n : Nice ws) (e : ws.length = K.length) (c : p.write ws = t)
    (u : Boundary t.concl zs L) : ∃ q : Raw, q.Free L ∧ q.write zs = t := by
  have v : Boundary t.concl ws K := ⟨n,e,by rw [← c]; exact (h.printed n e).eq.symm⟩
  obtain ⟨s,rfl⟩ := Shuffle.exists_of_perm ((List.perm_ext_iff_of_nodup v.enum.1 u.enum.1).mpr
    fun z => (v.enum.2 z).trans (u.enum.2 z).symm)
  obtain rfl := (boundary_act v s).unique u
  exact ⟨.ex s p,.ex s h,by rw [Raw.write,Shuffle.rev_act]; exact c⟩

lemma target_of (g : FGood t) : Target t.concl := ⟨g.2,concl_finite t⟩

/-- A boundary of a good tree with one given socket at the front. -/
lemma front (g : FGood t) (h : t.concl x ≠ none) :
    ∃ ys A M, Boundary t.concl (x::ys) (A::M) := by
  obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨ys,e⟩ := enumerate_first (target_of g) a
  obtain ⟨_,u⟩ := boundary_of g.2 e
  obtain ⟨M,rfl⟩ := boundary_head u a
  exact ⟨ys,A,M,u⟩

lemma two_sockets (n : x ≠ y) (A B : Formula) : Enumerates (axOp x y A B) [x,y] := by
  refine ⟨by simpa using n,fun z => ?_⟩
  by_cases k : z = x
  · simp [axOp,k]
  by_cases m : z = y
  · subst m; simp [axOp,k]
  · simp [axOp,k,m]

/-- **Every ordinary proof of an addressed target is written by a cut-free
list derivation, at every enumeration.** The two trees are equal. -/
theorem written (g : FGood t) (o : t.Ordinary) (u : Boundary t.concl zs L) :
    ∃ p : Raw, p.Free L ∧ p.write zs = t := by
  induction t generalizing zs L with
  | one a =>
    have w : Boundary (FPT.one a).concl [a] [top] := by
      have e : table [a] [top] = (FPT.one a).concl := rfl
      refine ⟨List.pairwise_singleton _ _,rfl,e⟩
    exact turned (p:=.one) .one w.nice w.len rfl u
  | ax a b n =>
    have w : Boundary (FPT.ax a b n).concl [a,b] [lit n false,lit n true] := by
      have e : table [a,b] [lit n false,lit n true] = (FPT.ax a b n).concl := rfl
      exact ⟨enum_nice g.2 (two_sockets g.1 _ _),rfl,e⟩
    exact turned (p:=.ax n) (.ax n) w.nice w.len rfl u
  | ident a b A =>
    have w : Boundary (FPT.ident a b A).concl [a,b] [A,A.dual] := by
      have e : table [a,b] [A,A.dual] = (FPT.ident a b A).concl := rfl
      exact ⟨enum_nice g.2 (two_sockets g.1.2 _ _),rfl,e⟩
    refine turned (p:=.ident A) (.ident A) w.nice w.len ?_ u
    have c := g.1.1
    cases A with
    | lit => exact c.elim
    | top | bot | conj | disj => rfl
  | un r x t i =>
    have live : (FPT.un r x t).concl x ≠ none := by simpa [FPT.concl,unOp] using g.1.2.1
    obtain ⟨ys,C,M,w⟩ := front g live
    have e := sockets_un g.1 w.enum
    obtain ⟨K,v⟩ := boundary_of g.un.2 e
    obtain ⟨p,h,k⟩ := i g.un o v
    cases r with
    | or₀ B =>
      obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp ((e.2 (0::x)).mp (by simp [URule.digits]))
      obtain ⟨M',rfl⟩ := boundary_head v a
      exact turned (p:=.orL B p) (.orL B h) w.nice (by simpa [URule.digits] using v.len)
        (by rw [Raw.write]; exact congrArg _ k) u
    | or₁ A =>
      obtain ⟨B,a⟩ := Option.ne_none_iff_exists'.mp ((e.2 (1::x)).mp (by simp [URule.digits]))
      obtain ⟨M',rfl⟩ := boundary_head v a
      exact turned (p:=.orR A p) (.orR A h) w.nice (by simpa [URule.digits] using v.len)
        (by rw [Raw.write]; exact congrArg _ k) u
    | or₂ =>
      obtain ⟨A,a⟩ := Option.ne_none_iff_exists'.mp ((e.2 (0::x)).mp (by simp [URule.digits]))
      obtain ⟨M',rfl⟩ := boundary_head v a
      obtain _ | ⟨B,M'⟩ := M'
      · simpa [URule.digits] using v.len
      exact turned (p:=.par p) (.par h) w.nice (by simpa [URule.digits] using v.len)
        (by rw [Raw.write]; exact congrArg _ k) u
    | ctr =>
      obtain ⟨A,a,b⟩ := Weak.Full.fctr_seq_ne_none g.1.2.1
      obtain ⟨M',rfl⟩ := boundary_head v a
      obtain _ | ⟨B,M'⟩ := M'
      · simpa [URule.digits] using v.len
      have m := v.map
      simp only [URule.digits,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.cons.injEq] at m
      obtain rfl : A = B := by
        have c := m.2.1
        rw [b] at c
        exact Option.some.inj c
      exact turned (p:=.ctr p) (.ctr h) w.nice (by simpa [URule.digits] using v.len)
        (by rw [Raw.write]; exact congrArg _ k) u
  | and x t s i j =>
    obtain ⟨g₁,g₂⟩ := g.and
    obtain ⟨xs,A,M,v⟩ := front g₁ g.1.2.2.1
    obtain ⟨ys,B,N,w⟩ := front g₂ g.1.2.2.2.1
    obtain ⟨p,h,k⟩ := i g₁ o.1 v
    obtain ⟨q,f,m⟩ := j g₂ o.2 w
    have e := sockets_and g.1 v.enum w.enum
    have a : xs.length = M.length := by simpa using v.len
    have b : ys.length = N.length := by simpa using w.len
    exact turned (.tensor h f) (enum_nice g.2 e) (by simp [a,b])
      (by rw [Raw.write_tensor a,k,m]) u
  | mix t s i j =>
    obtain ⟨g₁,g₂⟩ := g.mix
    obtain ⟨xs,ex⟩ := enumerate (concl_finite t)
    obtain ⟨ys,ey⟩ := enumerate (concl_finite s)
    obtain ⟨M,v⟩ := boundary_of g₁.2 ex
    obtain ⟨N,w⟩ := boundary_of g₂.2 ey
    obtain ⟨p,h,k⟩ := i g₁ o.1 v
    obtain ⟨q,f,m⟩ := j g₂ o.2 w
    exact turned (.mix h f) (enum_nice g.2 (sockets_mix g.1.2.2 ex ey)) (by simp [v.len,w.len])
      (by rw [Raw.write_mix v.len,k,m]) u
  | wk x A t i =>
    obtain ⟨ys,e⟩ := enumerate (concl_finite t)
    obtain ⟨M,v⟩ := boundary_of g.wk.2 e
    obtain ⟨p,h,k⟩ := i g.wk o v
    have n : x ∉ ys := fun m => (e.2 x).mp m g.1.2
    have f : Enumerates (FPT.wk x A t).concl (x::ys) := by
      refine ⟨List.nodup_cons.mpr ⟨n,e.1⟩,fun z => ?_⟩
      by_cases a : z = x
      · simp [FPT.concl,Weak.addRoot,a]
      · rw [List.mem_cons,e.2]
        simp [FPT.concl,Weak.addRoot,a]
    exact turned (p:=.wk A p) (.wk A h) (enum_nice g.2 f) (by simp [v.len])
      (by rw [Raw.write]; exact congrArg _ k) u
  | star => exact o.elim
  | mark => exact o.elim

/-- The same for proofs of a named target. The addressed tree of the
derivation is the given proof itself. -/
theorem written_paper (P : Paper Γ) (u : Boundary Γ zs L) :
    ∃ (p : Raw) (h : p.Free L), (h.paper u).tree = P.tree := by
  obtain ⟨p,h,e⟩ := written P.proves.good P.ord (P.proves.2.1.symm ▸ u)
  exact ⟨p,h,e⟩

end PWS.LKStar.Units.Structural.Derivation
