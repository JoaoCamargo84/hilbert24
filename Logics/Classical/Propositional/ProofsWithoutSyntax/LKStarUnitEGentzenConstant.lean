import ProofsWithoutSyntax.LKStarUnitEGentzenSettle
import ProofsWithoutSyntax.LKStarUnitECompoundBlank

/-! Cuts on the constants. A falsehood is never drawn, so every cut on ⊤ and
⊥ is one weakening step. The identity on ⊤ is the truth axiom with ⊥
weakened, and cutting against it does not return a proof with a live ⊤. -/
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
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open Elementary (rule rule_iff)

variable {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {L M : Seq} {p q r : Code}
  {X X' : Annals Γ} {Y : Annals Δ} {Z Z' : Annals Ω} {R : Method} {w : Bool}
  {a a' : Paper Γ} {b : Paper Δ} {c : Paper Ω}

/-! ## The steps on codes -/

/-- No axiom draws a falsehood. -/
theorem falsehood_dark (h : LitHead p (bot :: M)) : False := by
  obtain ⟨w,h⟩ := h
  obtain ⟨l,_,c,b,_⟩ := h.decorate
  cases l with
  | nil => cases c
  | cons x l =>
    have e : x.ty = bot := (List.cons.inj c).1
    rw [bot_gap e] at b
    cases (List.cons.inj b).1

/-- The truth axiom against a weakening. The weakened proof remains. -/
theorem truth_step (h : Free q M) : Step true M (.cut top .one (.wk bot q)) q :=
  .dropR (L:=[]) (A:=top) .one h

/-- An arbitrary proof with any number of copies at ⊤ against a weakening.
Its context is restored by weakening. -/
theorem truth_erases (g : Free p (top :: L)) (h : Free q M) :
    Step true (L ++ M) (.cut top p (.wk bot q)) (q.pad L) := .dropR (A:=top) g h

/-- A weakened ⊤ admits the symmetric step for every proof of ⊥ and M. -/
theorem weakened_truth (g : Free p L) (h : Free q (bot :: M)) :
    Step true (L ++ M) (.cut top (.wk top p) q) (p.fill L.length M) := .dropL (A:=top) g h

/-- The strategy performs exactly these two steps, after equations. -/
theorem solve_truth : Solve top L M p q r ↔
    (∃ p' q', Convert (top :: L) p (.wk top p') ∧ Convert (bot :: M) q q' ∧
      Clean p' L ∧ r = p'.fill L.length M) ∨
    (∃ p' q', Convert (top :: L) p p' ∧ Convert (bot :: M) q (.wk bot q') ∧
      Clean q' M ∧ r = q'.pad L) := by
  constructor
  · rintro ⟨x,y,a,b,s⟩
    cases s with
    | dropL g h => exact .inl ⟨_,_,a,b,g,rfl⟩
    | dropR g h => exact .inr ⟨_,_,a,b,h,rfl⟩
    | left _ h => exact (falsehood_dark h).elim
    | right _ h => exact (falsehood_dark h).elim
  · rintro (⟨x,y,a,b,g,rfl⟩|⟨x,y,a,b,h,rfl⟩)
    · exact ⟨_,_,a,b,.dropL g b.dst⟩
    · exact ⟨_,_,a,b,.dropR a.dst h⟩

/-! ## The outcomes on proofs -/

/-- A phase at a constant erases a premise whose port is blank. -/
theorem constant_outcome (f : Frame Γ Δ Ω i j A) (h : A = top ∨ A = bot) :
    Elim f a b c ↔ Erases i a.cp c.cp ∨ Erases j b.cp c.cp := by
  rw [← outcome_full,outcome_iff]
  change Reduce f a.cp b.cp c.cp ∧ _ ↔ _
  rw [and_iff_left (fun h => by cases h)]
  rcases h with rfl|rfl <;> rfl

/-- A live ⊤ leaves one class. The other proof stays and the whole context of
the first becomes unhit. -/
theorem live_truth (f : Frame Γ Δ Ω i j top) (h : ¬ Blank a.cp i) :
    Elim f a b c ↔ Keeps b.cp c.cp := by
  rw [constant_outcome f (.inl rfl)]
  exact ⟨fun k => k.elim (fun k => (h k.1).elim) And.right,
    fun k => .inr ⟨falsehood_blank f.second _,k⟩⟩

/-- Two blank ports leave both premises. -/
theorem blank_truth (f : Frame Γ Δ Ω i j top) (h : Blank a.cp i) :
    Elim f a b c ↔ Keeps a.cp c.cp ∨ Keeps b.cp c.cp := by
  rw [constant_outcome f (.inl rfl)]
  exact or_congr (and_iff_right h) (and_iff_right (falsehood_blank f.second _))

/-- LK*W allows the same choice. A kept LK*W proof has no twins, so nothing
is merged afterwards. -/
theorem weak_constant (f : Frame Γ Δ Ω i j A) (h : A = top ∨ A = bot) (u : UnitOK a.cp)
    (v : UnitOK b.cp) : Outcome true f a b c ↔
      (Erases i a.cp c.cp ∨ Erases j b.cp c.cp) ∧ Strict c := by
  constructor
  · intro k
    obtain ⟨⟨x,e,l⟩,s⟩ := outcome_weak.mp k
    have g := (constant_outcome f h).mp e
    have plain : UnitOK x.cp := by
      rcases g with g|g
      · exact g.2.unitOK.mpr u
      · exact g.2.unitOK.mpr v
    have i := (PWS.LKStar.Units.Image.collapse_self (x.unit_plain.mp plain)).mp l
    exact ⟨g.imp (fun g => g.map (iso_refl _) i) (fun g => g.map (iso_refl _) i),s⟩
  · rintro ⟨g,s⟩
    exact outcome_weak.mpr ⟨⟨c,(constant_outcome f h).mpr g,
      (PWS.LKStar.Units.Image.collapse_self s.plain).mpr (iso_refl _)⟩,s⟩

/-! ## The identity on ⊤ -/

variable {x y : Addr} {xs ys : List Addr}

/-- Three list presentations of a cut give its frame. -/
lemma Boundary.frame (u : Boundary Γ (i :: xs) (A :: L)) (v : Boundary Δ (j :: ys) (A.dual :: M))
    (o : Boundary Ω (xs ++ ys) (L ++ M)) : Frame Γ Δ Ω i j A := by
  have c : Γ i = some A ∧ xs.map Γ = L.map some := by simpa using u.map
  have d : Δ j = some A.dual ∧ ys.map Δ = M.map some := by simpa using v.map
  have g := o.map
  rw [List.map_append,List.map_append,← c.2,← d.2] at g
  have h := List.append_inj g (by simp)
  have n := (List.nodup_append.mp o.enum.1).2.2
  refine ⟨c.1,d.1,fun f k => List.map_inj_left.mp h.1 _ ((tail_enum u.enum _).mpr ⟨f,k⟩),
    fun f k => List.map_inj_left.mp h.2 _ ((tail_enum v.enum _).mpr ⟨f,k⟩),?_,?_⟩
  · intro z r t w k
    exact n z ((tail_enum u.enum _).mpr ⟨r,t⟩) z ((tail_enum v.enum _).mpr ⟨w,k⟩) rfl
  · intro z m
    exact (List.mem_append.mp ((o.enum.2 _).mpr m)).imp (tail_enum u.enum _).mp
      (tail_enum v.enum _).mp

/-- The compound identity at ⊤ is the truth axiom with ⊥ weakened. -/
theorem identity_truth (h : FProves (.ident x y top) Γ) :
    ∃ k : FProves (.wk y bot (.one x)) Γ,
      Related (⟨_,h,trivial⟩ : Paper Γ) ⟨_,k,trivial⟩ := by
  have e : Weak.Full.ExcEqF (.ident x y top) (.wk y bot (.one x)) := .root (.eTop h.good)
  have s := e.structural
  exact ⟨⟨s.1.mp h.1,s.2.symm.trans h.2.1,h.2.2⟩,related_equations.mpr e⟩

lemma paper_size {l : Rows} (o : Boundary Γ xs L) (h : Free p L) (e : ctx l = L)
    (k : Paint p l) (s : Sound l) : Nat.card (o.print h).cp.W = (ends l).card :=
  (paint_view o h e k s).card o.enum.1 s

lemma iso_size (h : X.toData.Iso X'.toData) : Nat.card X.W = Nat.card X'.W :=
  Nat.card_congr h.choose

/-- The identity on ⊤ draws one vertex. Its ⊥ port is empty. -/
theorem identity_size (e : a.tree = .ident x y top) : Nat.card a.cp.W = 1 := by
  obtain ⟨t,h,o⟩ := a
  cases e
  obtain ⟨k,r⟩ := identity_truth h
  have g : Free (.wk bot .one) [bot,top] := .wk bot .one
  have n : Perm.Nice [y,x] := by
    have m : x ≠ y := h.1.2
    have px : (FPT.ident x y top).concl x ≠ none := by simp [FPT.concl,Perm.axOp]
    have py : (FPT.ident x y top).concl y ≠ none := by
      simp only [FPT.concl,Perm.axOp]; split <;> simp
    refine List.pairwise_pair.mpr ⟨fun s => m ?_,fun s => m ?_⟩
    · exact (h.good.2 _ _ py px s).symm
    · exact h.good.2 _ _ px py s
  have u : Boundary Γ [y,x] [bot,top] := by
    refine ⟨n,rfl,?_⟩
    rw [← k.2.1]
    funext z
    simp only [table,FPT.concl,Weak.addRoot,Perm.oneOp]
  have c : (u.print g).cp.toData.Iso (⟨_,h,o⟩ : Paper Γ).cp.toData := by
    refine related_iff.mp (Related.trans ?_ r.symm)
    exact .refl _
  rw [← iso_size c,paper_size u g rfl (.wk bot (.one 0)) ((Sound.one 0).gap _)]
  rfl

/-- The identity law fails at ⊤ in both calculi. The first proof is the Mix
of a truth axiom at the cut and a literal axiom beside it. Its cut against
the identity loses the literal axiom. -/
theorem identity_fails : ∃ (Γ Δ Ω : ASeq) (i j x : Addr) (f : Frame Γ Δ Ω i j top)
    (a : Paper Γ) (b : Paper Δ), Strict a ∧ b.tree = .ident x j top ∧
      Nat.card a.cp.W = 3 ∧ ∀ (w : Bool) (c : Paper Ω), Outcome w f a b c → Nat.card c.cp.W ≤ 1 := by
  let L : Seq := [lit 0 false,lit 0 true]
  have nice {zs : List Addr} (h : zs.Pairwise (fun a b => ¬ a <:+ b ∧ ¬ b <:+ a)) :
      Perm.Nice zs := h
  have u := boundary (zs:=[[0],[1],[2]]) (l:=top :: L) (nice (by decide)) rfl
  have v := boundary (zs:=[[4],[3]]) (l:=[bot,top]) (nice (by decide)) rfl
  have o := boundary (zs:=[[1],[2],[3]]) (l:=L ++ [top]) (nice (by decide)) rfl
  have f := Boundary.frame (i:=[0]) (j:=[4]) (xs:=[[1],[2]]) (ys:=[[3]]) (A:=top) u v o
  have g : Free (.mix 1 .one (.ax 0)) (top :: L) := .mix (l:=[top]) .one (.ax 0)
  let a := u.print g
  have k : FProves (.ident [3] [4] top) (table [[4],[3]] [bot,top]) := by
    refine ⟨⟨trivial,by simp⟩,?_,v.inc⟩
    funext z
    simp only [table,FPT.concl,Perm.axOp]
    by_cases h : z = [4]
    · subst z; rfl
    · simp [h]
  have s : Strict a := strict_of (t:=.mix (.one [0]) (.ax [1] [2] 0)) rfl ⟨trivial,trivial⟩
  have paint : Paint (.mix 1 .one (.ax 0))
      [hit (truth 0),hit (atom 0 false 1),hit (atom 0 true 1)] :=
    .mix (l:=[hit (truth 0)]) (.one 0) (.ax 0 1)
  have sound : Sound [hit (truth 0),hit (atom 0 false 1),hit (atom 0 true 1)] :=
    paint.sound (by
      change (ends _).Nodup
      decide)
  have size : Nat.card a.cp.W = 3 := (paper_size u g rfl paint sound).trans (by decide)
  have live : ¬ Blank a.cp [0] := by
    have t := paint_view u g rfl paint sound
    intro b
    have := (View.blank t).mpr b
    cases this
  refine ⟨_,_,_,[0],[4],[3],f,a,⟨_,k,trivial⟩,s,rfl,size,fun w c h => ?_⟩
  obtain ⟨r,m,n⟩ := h
  have one : Nat.card r.cp.W = 1 := by
    obtain ⟨e,_⟩ := (live_truth f live).mp m
    rw [← Nat.card_congr e]
    exact identity_size rfl
  cases w
  · rw [← iso_size (related_iff.mp (settled_full.mp n)),one]
  · obtain ⟨⟨e,t⟩,_⟩ := (settled_weak.mp n).1
    exact (Nat.card_le_card_of_injective e t.inj).trans one.le

end PWS.LKStar.Units.Structural.Gentzen
