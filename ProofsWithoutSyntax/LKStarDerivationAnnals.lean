import ProofsWithoutSyntax.LKStarDerivationRaw
import ProofsWithoutSyntax.LKStarDerivationFollow
import ProofsWithoutSyntax.LKStarFExcEq

/-! # Ordinary derivations and the Annals translation

An ordinary cut-free derivation has its own addressed proof tree, with
compound identities and default rules. Its Annals translation is the one
of the translated derivation. So the graph evaluation extends the Annals
translation of ordinary full LK to derivations with cuts. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Derivation

open PWS.LKStar.Formula
open Image hiding hit blanks ends
open Compound Cell
open Gentzen
open Perm (Addr ASeq Nice URule axOp unOp)
open Weak.Full (FPT FProves FGood idt NWalk fMixes)

variable {A B : Formula} {L M : Seq} {p q r : Raw} {Γ : ASeq} {x y : Addr}
  {zs xs ys : List Addr} {σ : List Place} {F : Figure ℕ}

namespace Raw

/-- The addressed proof tree of a cut-free ordinary derivation. It uses
the identity on A and the default rules as they are. -/
def write : Raw → List Addr → FPT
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
  | ax | cut => rfl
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
    | conj | disj => rfl
  refine ⟨?_,?_⟩
  · cases A with
    | lit a b =>
      cases b with
      | false => exact d
      | true => exact d.symm
    | conj | disj => exact ⟨trivial,d⟩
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
  | ax a => exact .refl _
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

/-- **On a cut-free ordinary derivation the graph evaluation is the
Annals translation.** -/
theorem value_annals (h : p.Free L) (u : Boundary Γ zs L) {Z : Annals Γ} :
    Value p.code L (.read zs Z) ↔ (h.paper u).cp.toData.Iso Z.toData :=
  (value_print u h.code).trans
    ⟨fun e => iso_trans (h.agree u).1 e,fun e => iso_trans (iso_symm (h.agree u).1) e⟩

/-! ## Every ordinary proof is listed -/

/-- A derivation can start from any ordinary addressed proofs. Each one
has a list form at every enumeration of its target, with the same Annals
translation. -/
theorem listed_paper (P : Paper Γ) (u : Boundary Γ zs L) :
    ∃ (p : Code) (h : Gentzen.Free p L), P.cp.toData.Iso (u.print h).cp.toData := by
  obtain ⟨a,c,r⟩ := Stepwise.display P u
  exact ⟨a,c.free,related_iff.mp r⟩

/-! ## Normalization of ordinary derivations -/

/-- **Normalization for ordinary full LK with cuts.** The path begins
with the given derivation. First the identities and the default rules
are expanded, where the cuts are. Then the cuts are removed in the order
of an arbitrary schedule. If there is a cut the second part has a
directed cut reduction, and otherwise it is empty. -/
theorem raw_normalization (h : p.LK L) (s : Legal (p.tags.map Prod.fst) σ) :
    Unfolds L p (raw p.code) ∧ ∃ q, Program p.code σ q ∧ Gentzen.Free q L ∧
      Walk L p.code q ∧ (p.cuts ≠ 0 → Progress L p.code q) ∧ (p.cuts = 0 → q = p.code) := by
  have t : places p.code = p.tags.map Prod.fst := by rw [← tags_places,tags_code]
  refine ⟨unfolds h,?_⟩
  obtain ⟨q,r,f⟩ := (schedules h.code).mpr (t ▸ s)
  have k : σ.length = p.cuts := by rw [← tags_length,s.all.length_eq,List.length_map]
  refine ⟨q,r,f,r.walk h.code,fun c => r.progress h.code fun e => c ?_,fun c => ?_⟩
  · rw [← k,e]; rfl
  · obtain rfl := List.length_eq_zero_iff.mp (k.trans c)
    cases r; rfl

/-- **Correspondence for ordinary full LK with cuts.** The graph results
are the translations of the cut-free derivations that the runs with a
given schedule reach. -/
theorem raw_correspondence (h : p.LK L) (s : Legal (p.tags.map Prod.fst) σ)
    (u : Boundary Γ zs L) {Z : Annals Γ} : Value p.code L (.read zs Z) ↔
      ∃ (q : Code) (f : Gentzen.Free q L),
        Program p.code σ q ∧ (u.print f).cp.toData.Iso Z.toData := by
  have t : places p.code = p.tags.map Prod.fst := by rw [← tags_places,tags_code]
  exact correspondence h.code (t ▸ s) u

end Raw

end PWS.LKStar.Derivation
