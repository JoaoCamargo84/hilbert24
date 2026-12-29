import ProofsWithoutSyntax.LKStarUnitEGentzenDecorate
import ProofsWithoutSyntax.LKStarUnitDFExcEq
import ProofsWithoutSyntax.LKStarUnitEAddress

/-! Actual full-LK wire functions realizing the annotated sequents. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)
open Elementary (Fresh)
open PWS.LKStar.Units.Structural.Perm (Nice)
open PWS.LKStar.Units.Structural.Weak.Full (lax end_exists)

variable {p q : Code} {l m : Rows} {xs ys zs : List Addr} {r s : FPT}
  {f : r.Wire → ℕ} {g : s.Wire → ℕ} {a b : Val ℕ}

lemma graph_truth (i : ℕ) : graph (truth i) = point i false := by
  simp only [graph,truth,extract,Expansion.one,collect_one]

def ink (zs : List Addr) (l : Rows) : Weak.Drawing ℕ := table zs (l.map Cell.draw)

def Draws (r : FPT) (zs : List Addr) (l : Rows) :=
  ∃ f : r.Wire → ℕ, Function.Injective f ∧ lax r f = ink zs l

lemma ink_ends (w : Token ℕ) (z : Addr) (h : w ∈ Weak.endsAt (ink zs l) z) :
    w ∈ ends l := by
  induction zs generalizing l with
  | nil => simp [Weak.endsAt,ink,table] at h
  | cons y zs i =>
    cases l with
    | nil => simp [Weak.endsAt,ink,table] at h
    | cons x l =>
      rw [ends_cons]
      by_cases e : z = y
      · exact Multiset.mem_add.mpr (.inl (by simpa [Weak.endsAt,ink,table,e] using h))
      · apply Multiset.mem_add.mpr
        right
        exact i (by simpa [Weak.endsAt,ink,table,e] using h)

lemma ink_range (h : r.WF) (d : lax r f = ink zs l) (u : r.Wire) :
    (f u,false) ∈ ends l := by
  obtain ⟨z,m⟩ := end_exists h f u
  rw [d] at m
  exact ink_ends _ _ m

lemma ink_disjoint (h : r.WF) (k : s.WF)
    (d : lax r f = ink xs l) (e : lax s g = ink ys m) (u : Fresh (l ++ m)) :
    Disjoint (Set.range f) (Set.range g) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,m⟩
  exact Multiset.disjoint_left.mp (FreshSplit u) (ink_range h d x)
    (m ▸ ink_range k e y)

lemma ink_mix (e : xs.length = l.length) (ys : List Addr) (m : Rows) :
    Perm.mixOp (ink xs l) (ink ys m) = ink (xs ++ ys) (l ++ m) := by
  unfold ink
  rw [List.map_append]
  exact table_mix (by simp [e]) _ _

lemma ink_tensor (e : xs.length = l.length) {x : Addr} (n : Nice (x :: (xs ++ ys)))
    (d : lax r f = ink ((0::x)::xs) (hit a::l)) (u : lax s g = ink ((1::x)::ys) (hit b::m)) :
    lax (.and x r s) (Sum.elim f g) =
      ink (x :: (xs ++ ys)) (hit (Perm.andVal a b) :: (l ++ m)) := by
  change Perm.andOp x (Perm.andV (fork true) x (lax r f) (lax s g)) (lax r f) (lax s g) = _
  rw [d,u]
  simp only [ink,List.map_cons,List.map_append,Cell.draw,graph_and]
  have c : Perm.andV (fork true) x
      (table ((0::x)::xs) (graph a :: l.map Cell.draw))
      (table ((1::x)::ys) (graph b :: m.map Cell.draw)) =
      some (fork true (graph a) (graph b)) := by simp [Perm.andV,table]
  rw [c]
  exact table_and (by simp [e]) n _ _ _ _

theorem Paint.draws (h : Paint p l) (u : Fresh l) (n : Nice zs) (e : zs.length = l.length) :
    Draws (p.write zs) zs l := by
  induction h generalizing zs with
  | one i =>
    obtain _ | ⟨x,_ | ⟨y,zs⟩⟩ := zs <;> simp at e
    refine ⟨fun _ => i,fun a b _ => @Subsingleton.elim Unit _ a b,?_⟩
    simp only [ink,List.map_cons,List.map_nil,Cell.draw,graph_truth]
    rfl
  | ax a i =>
    obtain _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩ := zs <;> simp at e
    refine ⟨fun _ => i,fun a b _ => @Subsingleton.elim Unit _ a b,?_⟩
    simp only [ink,List.map_cons,List.map_nil,Cell.draw,graph_atom]
    rfl
  | @ex s p l _ ih =>
    rw [Shuffle.length] at e
    obtain ⟨f,a,d⟩ := ih (u.perm (s.perm _).symm) (s.rev.unice n) (by simpa using e)
    rw [Code.write]
    refine ⟨f,a,?_⟩
    rw [d,ink,ink,Shuffle.map,← table_exchange s.rev n.nodup (by simpa using e),Shuffle.rev_act]
  | @wk A p l _ ih =>
    obtain _ | ⟨x,zs⟩ := zs
    · cases e
    obtain ⟨f,a,d⟩ := ih u (List.pairwise_cons.mp n).2 (Nat.succ.inj e)
    refine ⟨f,a,?_⟩
    exact congrArg (Weak.addRoot x Graph.empty) d
  | @par p a b l _ ih =>
    obtain _ | ⟨x,zs⟩ := zs
    · cases e
    rw [Fresh,par_ends] at u
    obtain ⟨f,a',d⟩ := ih u (n.child2 (d:=0) (e:=1) (by decide)) (by simpa using e)
    simp only [Code.write,List.headD_cons,List.tail_cons]
    refine ⟨f,a',?_⟩
    change Perm.unOp .or₂ x (Perm.URule.or₂.graph x (lax _ f)) (lax _ f) = _
    rw [d]
    simp only [ink,List.map_cons,par_draw]
    have c : Perm.URule.or₂.graph x (table ((0::x)::(1::x)::zs)
        (a.draw :: b.draw :: l.map Cell.draw)) = some (fork false a.draw b.draw) := by
      simp [Perm.URule.graph,table]
    rw [c]
    exact table_un rfl n _ _ _ _
  | @ctr p a b v l h _ ih =>
    obtain _ | ⟨x,zs⟩ := zs
    · cases e
    obtain ⟨f,a',d⟩ := ih ((Elementary.fresh_sum h).mp u)
      (n.child2 (d:=2) (e:=3) (by decide)) (by simpa using e)
    simp only [Code.write,List.headD_cons,List.tail_cons]
    refine ⟨f,a',?_⟩
    change Perm.unOp .ctr x (Perm.URule.ctr.graph x (lax _ f)) (lax _ f) = _
    rw [d]
    simp only [ink,List.map_cons,h.draw]
    have c : Perm.URule.ctr.graph x (table ((2::x)::(3::x)::zs)
        (a.draw :: b.draw :: l.map Cell.draw)) = some (a.draw.merge b.draw) := by
      simp [Perm.URule.graph,table]
    rw [c]
    exact table_un rfl n _ _ _ _
  | @tensor p q a b l m h k ih jh =>
    obtain _ | ⟨x,zs⟩ := zs
    · cases e
    obtain ⟨xs,ys,rfl,c,d⟩ := unpack (v:=l) (w:=m) (u:=zs) (Nat.succ.inj e)
    obtain ⟨f,i,t⟩ := ih u.openTensor.1 (split_left n) (by simp [c])
    obtain ⟨g,j,v⟩ := jh u.openTensor.2 (split_right n) (by simp [d])
    have hp := (h.free.printed (split_left n) (by simp [c])).wf
    have hq := (k.free.printed (split_right n) (by simp [d])).wf
    rw [show l.length = (ctx l).length from (ctx_len _).symm,Code.write_tensor (by simp [c])]
    exact ⟨Sum.elim f g,Weak.Full.sum_inj i j (ink_disjoint hp hq t v (tensor_fresh u)),
      ink_tensor c n t v⟩
  | @mix p q l m h k ih jh =>
    obtain ⟨xs,ys,rfl,c,d⟩ := unpack e
    have a := n.sublist (List.sublist_append_left ..)
    have b := n.sublist (List.sublist_append_right ..)
    obtain ⟨f,i,t⟩ := ih u.parts.1 a c
    obtain ⟨g,j,v⟩ := jh u.parts.2 b d
    have hp := (h.free.printed a (by simp [c])).wf
    have hq := (k.free.printed b (by simp [d])).wf
    rw [show l.length = (ctx l).length from (ctx_len _).symm,Code.write_mix (by simp [c])]
    refine ⟨Sum.elim f g,Weak.Full.sum_inj i j (ink_disjoint hp hq t v u),?_⟩
    change Perm.mixOp (lax _ f) (lax _ g) = _
    rw [t,v,ink_mix c]

end PWS.LKStar.Units.Structural.Gentzen
