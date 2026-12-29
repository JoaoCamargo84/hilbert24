import ProofsWithoutSyntax.LKStarG11CutLoop
import ProofsWithoutSyntax.LKStarHughesFew

/-!
# Loops at the ports of the two inputs

For single copies the result of G8b is again Mix-free. So a common result of Hughes's
procedure and G8b excludes loops at both ports, whenever garbage is collected.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image hiding hit blanks
open Perm (Addr ASeq Val)
open Atomic (StrongAt)
open Compound.Cell

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A B : Formula} {l m p q : Rows} {x y : Slot}

/-! ## The number of Mix rules depends on the shape -/

/-- The number of conjunctions. -/
def ands : Formula → ℕ
  | .lit _ _ => 0
  | .conj A B => ands A + ands B + 1
  | .disj A B => ands A + ands B

lemma ands_dual (A : Formula) : ands A + ands A.dual + 1 = leaves A := by
  induction A with
  | lit => rfl
  | conj A B i j => simp only [ands,Formula.dual,leaves]; omega
  | disj A B i j => simp only [ands,Formula.dual,leaves]; omega

lemma tensors_bare {ι : Type} (A : Formula) (t : Tree ι A) :
    tensorCount A (Tree.rename (fun _ => ()) A t) = tensorCount A t := by
  induction A with
  | lit => rfl
  | conj A B i j =>
    change ((Multiset.map _ t.terms).map _).sum = _
    rw [Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun w _ => ?_)
    exact congrArg (1 + ·) (congrArg₂ (· + ·) (i w.1) (j w.2))
  | disj A B i j =>
    cases t with
    | left s => exact i s
    | right s => exact j s
    | both s u => exact congrArg₂ (· + ·) (i s) (j u)

lemma tensors_whole (A : Formula) : tensorCount A (whole A) = ands A := by
  induction A with
  | lit => rfl
  | conj A B i j =>
    change (Multiset.map _ {(whole A,whole B)}).sum = _
    rw [Multiset.map_singleton,Multiset.sum_singleton,i,j]
    simp only [ands]; omega
  | disj A B i j => exact congrArg₂ (· + ·) i j

lemma mass_bare (x : Slot) : mass (bare x).val = mass x.val := by
  cases x with
  | gap A => rfl
  | hit v => exact tensors_bare v.1 v.2

lemma worth_shape (h : bare x = bare y) : worth x = worth y := by
  have a : x.draw.support.card = y.draw.support.card := by
    have := shape_card (l:=[x]) (m:=[y]) (congrArg (· :: []) h)
    simpa [Compound.ends_cons] using this
  have b : mass x.val = mass y.val := by rw [← mass_bare x,h,mass_bare]
  unfold worth
  rw [a,b]

lemma gain_shape (h : shape l = shape m) : gain l = gain m := by
  induction l generalizing m with
  | nil => rw [List.map_eq_nil_iff.mp h.symm]
  | cons x l ih =>
    cases m with
    | nil => cases h
    | cons y m =>
      obtain ⟨a,b⟩ := List.cons.inj h
      rw [gain_cons,gain_cons,ih b,worth_shape a]

lemma worth_whole (h : Whole x) : worth x = leaves x.ty - 2 * ands x.ty := by
  have b : mass x.val = ands x.ty := by
    rw [← mass_bare x,h]; exact tensors_whole _
  unfold worth
  rw [h.card,b]

variable {P : Annals Γ} {Q : Annals Δ} {Z : Annals Ω}

/-- For single copies the result of G8b between Mix-free proofs is Mix-free. -/
theorem large_free (f : Compound.Frame Γ Δ Ω i j A) (a : Compound.Target Γ)
    (b : Compound.Target Δ) (o : Perm.Incomp Ω) (hP : StrongAt P 0) (hQ : StrongAt Q 0)
    (one : Single P i) (two : Single Q j) (h : Large graphs i j P Q Z) (ok : JoinOK Z) :
    StrongAt Z 0 := by
  have cover : Covers Z := by
    obtain ⟨c,k⟩ := exists_clear (f.finite a b)
    obtain ⟨ν,g,J⟩ := large_joined f k one two h
    intro z n
    refine (ofAnnals_reaches Z z).mp ?_
    rcases f.cover n with ⟨m,e⟩|⟨m,e⟩
    · have e : Γ z ≠ none := e
      obtain ⟨u,_,r⟩ := (ofAnnals_reaches P z).mpr (strongAt_meets hP e)
      have r' : ((ofAnnals P).encode (ofAnnals Q) f k).loc (.inl u.1,u.2) = (ofAnnals P).loc u :=
        plant_off (by rw [r]; exact m)
      refine ⟨g (.inl u.1,u.2),trivial,?_⟩
      rw [J.loc _ (by rw [r',r]; exact k.ne n),r',r]
    · obtain ⟨u,_,r⟩ := (ofAnnals_reaches Q z).mpr (strongAt_meets hQ e)
      have r' : ((ofAnnals P).encode (ofAnnals Q) f k).loc (.inr u.1,u.2) = (ofAnnals Q).loc u :=
        plant_off (by rw [r]; exact m)
      refine ⟨g (.inr u.1,u.2),trivial,?_⟩
      rw [J.loc _ (by rw [r',r]; exact k.ne n),r',r]
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := h
  have tx := (f.tail e u.1).1
  have ty := (f.swap.tail d v.1).1
  have so := (graph_safe k (by rw [tx,ty]) s t).2.2
  rw [graph_forest] at k
  have hx := one u e.1 s
  have hy := two v d.1 t
  obtain ⟨sp,sq⟩ := linear_shapes k (by rw [tx,ty]) hx hy
  have gx := view_gain u a.inc e s hP
  have gy := view_gain v b.inc d t hQ
  rw [gain_cons,worth_whole hx,tx] at gx
  rw [gain_cons,worth_whole hy,ty,leaves_dual] at gy
  have en := f.enumerates e d
  have card := w.card en.1 so
  have joins := w.joins o en so
  have total : gain (p ++ q) = 2 := by
    rw [gain_app,gain_shape sp,gain_shape sq]
    have := ands_dual A
    omega
  rw [Examples.links_half] at card
  refine (Examples.strong_links o Z 0).mpr ⟨cover,ok,?_⟩
  unfold gain at total
  omega

/-! ## Loops at a port -/

/-- Two adjacent ends at the root i whose links hang together outside i. -/
def Linking.Returns (X : Linking Γ) (i : Addr) : Prop := ∃ u v, (X.loc u).1 = i ∧
  (X.loc v).1 = i ∧ X.C.Adj u v ∧ Relation.ReflTransGen (Hangs X i) u.1 v.1

lemma Linking.Returns.iso {X : Linking Γ} {Y : Linking Δ} (h : X.Returns i) (k : X.Iso Y) :
    Y.Returns i := by
  obtain ⟨e,a,l⟩ := k
  obtain ⟨u,v,hu,hv,r,p⟩ := h
  refine ⟨(e u.1,u.2),(e v.1,v.2),by rwa [l],by rwa [l],(a u v).mp r,?_⟩
  refine p.lift (fun k => e k) ?_
  rintro k m ⟨x,y,n,r⟩
  exact ⟨x,y,by rw [l (k,x)]; exact n,(a (k,x) (m,y)).mp r⟩

lemma loop_left {X : Linking Γ} {Y : Linking Δ} (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c)
    (r : X.Returns i) : Loop (X.encode Y f h) c := by
  obtain ⟨u,v,hu,hv,a,p⟩ := r
  have at_ (w : Token X.ι) (e : (X.loc w).1 = i) :
      (X.encode Y f h).loc (.inl w.1,w.2) = (c,false :: (X.loc w).2) := by
    change plant i c false (X.loc w) = _
    simp [plant,e]
  refine ⟨(.inl u.1,u.2),(.inl v.1,v.2),false,_,_,at_ u hu,at_ v hv,a,?_⟩
  refine p.lift Sum.inl ?_
  rintro k m ⟨x,y,n,r⟩
  refine ⟨x,y,?_,r⟩
  change (plant i c false (X.loc (k,x))).1 ≠ c
  rw [plant_off n]
  have := (X.leaf (k,x)).live
  exact h.ne (by rwa [f.left n this])

lemma loop_right {X : Linking Γ} {Y : Linking Δ} (f : Compound.Frame Γ Δ Ω i j A)
    (h : Clear Ω c) (r : Y.Returns j) : Loop (X.encode Y f h) c := by
  obtain ⟨u,v,hu,hv,a,p⟩ := r
  have at_ (w : Token Y.ι) (e : (Y.loc w).1 = j) :
      (X.encode Y f h).loc (.inr w.1,w.2) = (c,true :: (Y.loc w).2) := by
    change plant j c true (Y.loc w) = _
    simp [plant,e]
  refine ⟨(.inr u.1,u.2),(.inr v.1,v.2),true,_,_,at_ u hu,at_ v hv,a,?_⟩
  refine p.lift Sum.inr ?_
  rintro k m ⟨x,y,n,r⟩
  refine ⟨x,y,?_,r⟩
  change (plant j c true (Y.loc (k,x))).1 ≠ c
  rw [plant_off n]
  have := (Y.leaf (k,x)).live
  exact h.ne (by rwa [f.right n this])

lemma literal_returns {n : ℕ} {s : Bool} (X : Linking Γ) (h : Γ i = some (lit n s)) :
    ¬ X.Returns i := by
  rintro ⟨u,v,hu,-,a,-⟩
  have := (raw_at (by rw [hu]; exact h)).mp (X.hom a)
  have := this.2
  revert this
  cases (X.loc u).2 <;> cases (X.loc v).2 <;> exact fun h => h.elim

/-- **A condition that every common result needs.** If two Mix-free proofs use the cut
formula as a single copy and some result of Hughes's procedure, with garbage collected at any
time, is a result of G8b, then neither port has a loop. -/
theorem contact_no_loop (f : Compound.Frame Γ Δ Ω i j A) (a : Compound.Target Γ)
    (b : Compound.Target Δ) (o : Perm.Incomp Ω) (hP : StrongAt P 0) (hQ : StrongAt Q 0)
    (one : Single P i) (two : Single Q j) (h : Eliminate f P Q Z)
    (r : Compound.Reduce f P Q Z) :
    ¬ (ofAnnals P).Returns i ∧ ¬ (ofAnnals Q).Returns j := by
  have large (n : ∀ x s, A ≠ lit x s) : Large graphs i j P Q Z := by
    cases A with
    | lit x s => exact (n x s rfl).elim
    | disj => exact r
    | conj => exact r
  by_cases n : ∀ x s, A ≠ lit x s
  · obtain ⟨c,k⟩ := exists_clear (f.finite a b)
    have large := large n
    obtain ⟨ν,g,J⟩ := large_joined f k one two large
    have free := large_free f a b o hP hQ one two large
      (r.sound o hP.data.2.1 hQ.data.2.1)
    have := outcome_no_loop (S:=start f k (ofAnnals P) (ofAnnals Q)) (start_ok k) rfl
      cut_at J free ((eliminate_iff k).mp h)
    exact ⟨fun m => this (loop_left f k m),fun m => this (loop_right f k m)⟩
  · push Not at n
    obtain ⟨x,s,rfl⟩ := n
    exact ⟨literal_returns _ f.first,literal_returns _ f.second⟩

end PWS.LKStar.Hughes
