import ProofsWithoutSyntax.LKStarUnitEGentzenAddress

/-! The list notation internal to a Gentzen phase. A sequent lists
occurrences. The number on a binary inference is the size of the left
side context. Exchange is an actual word of adjacent transpositions. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula
open PWS.LKStar.Units.Structural.Perm
open PWS.LKStar.Units.Structural.Wide (Enumerates)
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)

inductive Code
  | one
  | ax (a : ℕ)
  | ex (s : Shuffle) (p : Code)
  | wk (A : Formula) (p : Code)
  | par (p : Code)
  | ctr (p : Code)
  | tensor (n : ℕ) (p q : Code)
  | mix (n : ℕ) (p q : Code)
  | cut (A : Formula) (p q : Code)

inductive Judges (allow : Prop) : Code → Seq → Prop
  | one : Judges allow .one [top]
  | ax (a : ℕ) : Judges allow (.ax a) [lit a false,lit a true]
  | ex (s : Shuffle) {p : Code} {l : Seq} :
      Judges allow p l → Judges allow (.ex s p) (s.act l)
  | wk (A : Formula) {p : Code} {l : Seq} :
      Judges allow p l → Judges allow (.wk A p) (A :: l)
  | par {p : Code} {l : Seq} {A B : Formula} :
      Judges allow p (A :: B :: l) → Judges allow (.par p) (disj A B :: l)
  | ctr {p : Code} {l : Seq} {A : Formula} :
      Judges allow p (A :: A :: l) → Judges allow (.ctr p) (A :: l)
  | tensor {p q : Code} {l m : Seq} {A B : Formula} :
      Judges allow p (A :: l) → Judges allow q (B :: m) →
      Judges allow (.tensor l.length p q) (conj A B :: (l ++ m))
  | mix {p q : Code} {l m : Seq} :
      Judges allow p l → Judges allow q m → Judges allow (.mix l.length p q) (l ++ m)
  | cut {p q : Code} {l m : Seq} (A : Formula) :
      allow → Judges allow p (A :: l) → Judges allow q (A.dual :: m) →
      Judges allow (.cut A p q) (l ++ m)

abbrev Free := Judges False
abbrev LK := Judges True

variable {p q : Code} {l m : Seq} {xs ys zs : List Addr} {x : Addr}

theorem Judges.admitCuts (h : Free p l) : LK p l := by
  induction h with
  | one => exact .one
  | ax a => exact .ax _
  | ex s _ i => exact .ex s i
  | wk A _ i => exact .wk A i
  | par _ i => exact .par i
  | ctr _ i => exact .ctr i
  | tensor _ _ i j => exact .tensor i j
  | mix _ _ i j => exact .mix i j
  | cut _ b => cases b

/-- Readdress a cut-free expression from its ordered boundary. Only used
on Free derivations. The impossible cut branch has no interpretation. -/
def Code.write : Code → List Addr → FPT
  | .one, zs => .one (zs.headD [])
  | .ax a, zs => .ax (zs.headD []) (zs.tail.headD []) a
  | .ex s p, zs => p.write (s.rev.act zs)
  | .wk A p, zs => .wk (zs.headD []) A (p.write zs.tail)
  | .par p, zs =>
    let x := zs.headD []
    .un .or₂ x (p.write ((0::x)::(1::x)::zs.tail))
  | .ctr p, zs =>
    let x := zs.headD []
    .un .ctr x (p.write ((2::x)::(3::x)::zs.tail))
  | .tensor n p q, zs =>
    let x := zs.headD []
    .and x (p.write ((0::x)::zs.tail.take n)) (q.write ((1::x)::zs.tail.drop n))
  | .mix n p q, zs => .mix (p.write (zs.take n)) (q.write (zs.drop n))
  | .cut .., _ => .star

lemma Code.write_tensor (e : xs.length = l.length) (p q : Code) (ys : List Addr) (x : Addr) :
    (Code.tensor l.length p q).write (x :: (xs ++ ys)) =
      .and x (p.write ((0::x)::xs)) (q.write ((1::x)::ys)) := by
  simp [write,← e]

lemma Code.write_mix (e : xs.length = l.length) (p q : Code) (ys : List Addr) :
    (Code.mix l.length p q).write (xs ++ ys) = .mix (p.write xs) (q.write ys) := by
  simp [write,← e]

structure Printed (p : FPT) (Γ : ASeq) : Prop where
  wf : p.WF
  eq : p.concl = Γ
  ord : p.Ordinary

lemma Printed.proves {t : FPT} {Γ : ASeq} (h : Printed t Γ) (i : Incomp Γ) :
    FProves t Γ := ⟨h.wf,h.eq,i⟩

lemma split_left (n : Nice (x :: (xs ++ ys))) : Nice ((0::x) :: xs) :=
  (n.child 0).sublist ((List.sublist_append_left ..).cons_cons _)

lemma split_right (n : Nice (x :: (xs ++ ys))) : Nice ((1::x) :: ys) :=
  (n.child 1).sublist ((List.sublist_append_right ..).cons_cons _)

theorem Judges.printed (h : Free p l) (n : Nice zs) (e : zs.length = l.length) :
    Printed (p.write zs) (table zs l) := by
  induction h generalizing zs with
  | one =>
    obtain _ | ⟨x,_ | ⟨y,zs⟩⟩ := zs <;> simp at e
    exact ⟨trivial,by funext u; simp [Code.write,FPT.concl,oneOp,table],trivial⟩
  | ax a =>
    obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩ := zs <;> simp at e
    exact ⟨fun c => (List.nodup_cons.mp n.nodup).1 (by simp [show x = y from c]),rfl,trivial⟩
  | @ex s p l _ ih =>
    rw [Shuffle.length] at e
    have u := ih (s.rev.unice n) (by simpa using e)
    rw [Code.write,← table_exchange s.rev n.nodup (by simpa using e),Shuffle.rev_act]
    exact u
  | @wk A p l _ ih =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    obtain ⟨w,a,o⟩ := ih (List.pairwise_cons.mp n).2 (by simpa using e)
    refine ⟨⟨w,?_⟩,?_,o⟩
    · change (p.write zs).concl x = none
      exact (congrFun a x).trans (table_none l (List.nodup_cons.mp n.nodup).1)
    · simp only [Code.write,FPT.concl,List.headD_cons,List.tail_cons,a,table_add]
  | @par p l A B _ ih =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    have t := n.child2 (d:=0) (e:=1) (by decide)
    obtain ⟨w,a,o⟩ := ih t (by simpa using e)
    simp only [Code.write,List.headD_cons,List.tail_cons]
    refine ⟨⟨w,?_,?_⟩,?_,o⟩
    · rw [a]; simp [URule.fseq,table]
    · rw [a]; simp [table,table_none l (n.not_mem 0).1]
    · rw [FPT.concl,a,show URule.or₂.fseq x (table ((0::x)::(1::x)::zs) (A::B::l)) = some (disj A B) from
        by simp [URule.fseq,table]]
      exact table_un rfl n _ _ _ _
  | @ctr p l A _ ih =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    have t := n.child2 (d:=2) (e:=3) (by decide)
    obtain ⟨w,a,o⟩ := ih t (by simpa using e)
    simp only [Code.write,List.headD_cons,List.tail_cons]
    refine ⟨⟨w,?_,?_⟩,?_,o⟩
    · rw [a]; simp [URule.fseq,table]
    · rw [a]; simp [table,table_none l (n.not_mem 2).1]
    · rw [FPT.concl,a,show URule.ctr.fseq x (table ((2::x)::(3::x)::zs) (A::A::l)) = some A from
        by simp [URule.fseq,table]]
      exact table_un rfl n _ _ _ _
  | @tensor p q l m A B _ _ ih jh =>
    obtain _ | ⟨x,zs⟩ := zs
    · simp at e
    obtain ⟨xs,ys,rfl,a,b⟩ := unpack (v:=l) (w:=m) (u:=zs) (by simpa using e)
    obtain ⟨w,f,o⟩ := ih (split_left n) (by simp [a])
    obtain ⟨u,g,r⟩ := jh (split_right n) (by simp [b])
    rw [Code.write_tensor a]
    refine ⟨⟨w,u,?_,?_,?_,?_,?_⟩,?_,o,r⟩
    · rw [f]; simp [table]
    · rw [g]; simp [table]
    · rw [f]; simp [table,table_none l (show x ∉ xs from fun h =>
        (n.not_mem 0).1 (List.mem_append_left ys h))]
    · rw [g]; simp [table,table_none m (show x ∉ ys from fun h =>
        (n.not_mem 1).1 (List.mem_append_right xs h))]
    · rw [f,g]; exact table_disj (nice_split n).nodup _ _
    · have c : andSeq x (table ((0::x)::xs) (A::l)) (table ((1::x)::ys) (B::m)) =
        some (conj A B) := by simp [andSeq,andV,table]
      rw [FPT.concl,f,g,c]
      exact table_and a n _ _ _ _
  | @mix p q l m _ _ ih jh =>
    obtain ⟨xs,ys,rfl,a,b⟩ := unpack e
    obtain ⟨w,f,o⟩ := ih (n.sublist (List.sublist_append_left ..)) a
    obtain ⟨u,g,r⟩ := jh (n.sublist (List.sublist_append_right ..)) b
    rw [Code.write_mix a]
    refine ⟨⟨w,u,?_⟩,?_,o,r⟩
    · rw [f,g]; exact table_disj n.nodup _ _
    · rw [FPT.concl,f,g]; exact table_mix a _ _
  | cut _ b => cases b

theorem Judges.proves (h : Free p l) (n : Nice zs) (e : zs.length = l.length) :
    FProves (p.write zs) (table zs l) := (h.printed n e).proves (table_inc n e)

theorem Judges.ordinary (h : Free p l) (n : Nice zs) (e : zs.length = l.length) :
    (p.write zs).Ordinary := (h.printed n e).ord

end PWS.LKStar.Units.Structural.Gentzen
