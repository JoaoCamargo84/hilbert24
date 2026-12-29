import ProofsWithoutSyntax.LKStarAgreementTints

/-!
# All Mix-free proofs with at most three links

`drafts F n` lists the tables of all Mix-free proofs with n links over the roots F that use every
leaf, for n up to three. Every such proof has one of them, after a renaming of the roots. The
contexts F come from `packs`, which has every multiset of formulas once.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Graph (litLabel)
open Image (Annals)
open Perm (Addr ASeq)
open Atomic (StrongAt)

/-- A Mix-free LK* proof over one atom that uses every leaf. Its formulas have at most two nested
connectives, and it has at most three links. -/
structure Modest {Γ : ASeq} (X : Annals Γ) : Prop where
  target : Compound.Target Γ
  free : StrongAt X 0
  hit : AllHit X
  low : ∀ z B, Γ z = some B → Low 2 B
  links : Fintype.card (ofAnnals X).ι ≤ 3

namespace Eval

/-! ## Multisets -/

section Packs

variable {α : Type} {w : α → ℕ} {a : α} {rest : ℕ → List (List α)}

lemma packs_sub {L : List α} {m : ℕ} {l : List α} (h : l ∈ packs w L m) : ∀ x ∈ l, x ∈ L := by
  induction L generalizing l m with
  | nil => rw [List.mem_singleton.mp h]; simp
  | cons a L ih =>
    suffices ∀ n m l, l ∈ packsFrom w a (packs w L) n m → ∀ x ∈ l, x ∈ a :: L from this m m l h
    intro n
    induction n with
    | zero => exact fun m l h x k => List.mem_cons_of_mem _ (ih h x k)
    | succ n ihn =>
      intro m l h
      rw [packsFrom_succ] at h
      split_ifs at h
      · rcases List.mem_append.mp h with h|h
        · obtain ⟨r,k,rfl⟩ := List.mem_map.mp h
          exact List.forall_mem_cons.mpr ⟨List.mem_cons_self ..,ihn _ r k⟩
        · exact fun x k => List.mem_cons_of_mem _ (ih h x k)
      · exact fun x k => List.mem_cons_of_mem _ (ih h x k)

/-- No multiset occurs twice. -/
theorem packs_apart {L : List α} (nd : L.Nodup) (m : ℕ) :
    (packs w L m).Pairwise fun l r => ¬ l.Perm r := by
  induction L generalizing m with
  | nil => exact List.pairwise_singleton _ _
  | cons a L ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    change (packsFrom w a (packs w L) m m).Pairwise _
    suffices ∀ n m, (packsFrom w a (packs w L) n m).Pairwise fun l r => ¬ l.Perm r from this m m
    intro n
    induction n with
    | zero => exact ih nd
    | succ n ihn =>
      intro m
      rw [packsFrom_succ]
      split_ifs
      · refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ((ihn _).imp fun h k =>
          h k.cons_inv),ih nd m,fun l h r k p => ?_⟩
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
        exact out (packs_sub k a (p.subset (List.mem_cons_self ..)))
      · exact ih nd m

end Packs

variable {Γ : ASeq} {G : Ctx} {T : Tab} {n : ℕ}

/-! ## Tables with two colours -/

def bendAt (G : Ctx) (a : Place) : Option Bool := Option.rec none (fun A => bend A a.2) (find a.1 G)

/-- The colours of a leaf. -/
def hues (G : Ctx) (a : Place) : List Bool :=
  Option.rec [false] (fun _ => [false,true]) (bendAt G a)

/-- All ways to colour the ends of the links. -/
def tints (G : Ctx) (L : List (Dot × Dot)) : List (List (Dot × Dot)) :=
  List.rec [[]] (fun r _ k => spread (hues G r.1.1) fun s => spread (hues G r.2.1) fun t =>
    each (((r.1.1,s),(r.2.1,t)) :: ·) k) L

/-- The dot a lies on the side s and has the colour b. -/
def lies (G : Ctx) (s b : Bool) (a : Dot) : Bool :=
  Option.rec false (fun t => cond (alike t s) (alike a.2 b) false) (bendAt G a.1)

/-- Both colours occur on both sides. -/
def balanced (G : Ctx) (L : List (Dot × Dot)) : Bool :=
  every (fun q : Bool × Bool => someOf (fun r => cond (lies G q.1 q.2 r.1) true (lies G q.1 q.2 r.2)) L)
    [(false,false),(false,true),(true,false),(true,true)]

/-- The tables of G with n links and two components at the conjunction. -/
def paints (G : Ctx) (n : ℕ) : List Tab :=
  spread (fills (dots G 0 false) n) fun L =>
    sift (fun T => cond (clash T) false true) (each (draft G) (sift (balanced G) (tints G L)))

lemma mem_tints {κ : Type} {f : Token κ → Place} {c : Token κ → Bool}
    (h : ∀ u, c u ∈ hues G (f u)) (l : List κ) :
    (l.map fun k => (((f (k,false),c (k,false)),(f (k,true),c (k,true))) : Dot × Dot)) ∈
      tints G (l.map fun k => ((f (k,false),false),(f (k,true),false))) := by
  induction l with
  | nil => exact List.mem_singleton_self _
  | cons k l ih =>
    change _ ∈ spread _ _
    rw [spread_eq]
    refine List.mem_flatMap.mpr ⟨_,h (k,false),?_⟩
    rw [spread_eq]
    refine List.mem_flatMap.mpr ⟨_,h (k,true),?_⟩
    rw [each_eq]
    exact List.mem_map.mpr ⟨_,ih,rfl⟩

variable {X : Annals Γ} {σ : Equiv.Perm Addr}

theorem paints_spec (g : Distinct G) (e : ∀ z, seqOf G (σ z) = Γ z) (hit : AllHit X)
    {col : Token (ofAnnals X).ι → Bool}
    (adj : ∀ u v, (ofAnnals X).C.Adj u v ↔
      (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v) ∧ col u = col v)
    (away : ∀ u A, Γ ((ofAnnals X).loc u).1 = some A → bend A ((ofAnnals X).loc u).2 = none →
      col u = false)
    (all : ∀ s b, ∃ u A, Γ ((ofAnnals X).loc u).1 = some A ∧
      bend A ((ofAnnals X).loc u).2 = some s ∧ col u = b) :
    ∃ T ∈ paints G (Fintype.card (ofAnnals X).ι), Fits σ (ofAnnals X) T.table := by
  have pr := distinct_proper g
  let p (u : Token (ofAnnals X).ι) : Place :=
    (code (σ ((ofAnnals X).loc u).1),((ofAnnals X).loc u).2)
  have at_ (u) : (p u).loc = ren σ ((ofAnnals X).loc u) := Prod.ext (dec_code _) rfl
  have lf (u) : Leaf (seqOf G) (p u).loc (litLabel (ofAnnals X).name u) := by
    rw [at_]; exact (leaf_ren e).mpr ((ofAnnals X).leaf u)
  have root (u) {A} (h : Γ ((ofAnnals X).loc u).1 = some A) :
      bendAt G (p u) = bend A ((ofAnnals X).loc u).2 := by
    have : find (code (σ ((ofAnnals X).loc u).1)) G = some A := (e _).trans h
    unfold bendAt
    rw [show find (p u).1 G = some A from this]
  have hue (u) : col u ∈ hues G (p u) := by
    obtain ⟨A,h,_⟩ := (ofAnnals X).leaf u
    unfold hues
    rw [root u h]
    cases b : bend A ((ofAnnals X).loc u).2 with
    | none => rw [away u A h b]; exact List.mem_singleton_self _
    | some => cases col u <;> simp
  obtain ⟨l,n,m,h⟩ := fills_spec (D:=dots G 0 false) (f:=fun u => (p u,false)) (dots_nodup g)
    (fun u => mem_dots.mpr ⟨(mem_places pr).mpr ⟨_,lf u⟩,fun h => by cases h⟩) (by
      rintro ⟨⟨a,t⟩,s⟩ i
      obtain ⟨i₁,k⟩ := mem_dots.mp i
      have ht : t = false := by
        cases t with
        | false => rfl
        | true => cases (k rfl).1
      subst ht
      obtain ⟨x,i₂⟩ := (mem_places pr).mp i₁
      have r : ren σ (σ.symm (dec a.1),a.2) = a.loc := Prod.ext (σ.apply_symm_apply _) rfl
      have r' : code (σ (σ.symm (dec a.1))) = a.1 := by rw [σ.apply_symm_apply,code_dec]
      have i₃ := (leaf_ren e).mp (r ▸ i₂)
      obtain ⟨u,h⟩ := hit _ _ i₃
      have w := (ofAnnals X).leaf u
      rw [h] at w
      have y : u.2 = s := tint_inj (leaf_unique w i₃)
      refine ⟨u.1,?_⟩
      change (p (u.1,s),false) = (a,false)
      rw [← y]
      change ((code (σ ((ofAnnals X).loc u).1),((ofAnnals X).loc u).2),false) = (a,false)
      rw [h]
      exact Prod.ext (Prod.ext r' rfl) rfl)
  let f (u : Token (ofAnnals X).ι) : Dot := (p u,col u)
  have d := draft_fits (σ:=σ) (G:=G) (X:=ofAnnals X) (f:=f) n m (fun u => (at_ u).symm)
    fun u v => by
      have k := crossing_iff (lf u) (lf v)
      rw [at_,at_,raw_ren e] at k
      exact (adj u v).trans ((and_congr_left' k).trans (nigh_iff (a:=f u) (b:=f v)).symm)
  refine ⟨_,?_,d⟩
  unfold paints
  rw [spread_eq]
  refine List.mem_flatMap.mpr ⟨_,h,?_⟩
  rw [sift_eq,each_eq,sift_eq]
  refine List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_tints hue l,?_⟩),?_⟩
  · refine (every_eq _ _).mpr fun q _ => (someOf_eq _ _).mpr ?_
    obtain ⟨u,A,h,b,c⟩ := all q.1 q.2
    refine ⟨_,List.mem_map_of_mem (m u.1),?_⟩
    have key : lies G q.1 q.2 (f u) = true := by
      unfold lies
      rw [show (f u).1 = p u from rfl,root u h,b]
      exact cond_true_iff.mpr ⟨alike_self _,alike_iff.mpr c⟩
    obtain ⟨u,s⟩ := u
    cases s
    · change cond (lies G q.1 q.2 (f (u,false))) true _ = true
      rw [key]; rfl
    · change cond (lies G q.1 q.2 (f (u,false))) true (lies G q.1 q.2 (f (u,true))) = true
      rw [key]
      cases lies G q.1 q.2 (f (u,false)) <;> rfl
  · rw [clash_spec d]; rfl

/-! ## All proofs over a context -/

/-- The tables over the roots F with n links. -/
def drafts (F : List Formula) (n : ℕ) : List Tab :=
  (fun G k => cond (Nat.beq (Nat.succ k) n) (each Prod.snd (tabs G 0 n false))
    (cond (cond (Nat.beq n 3) (Nat.beq k 1) false) (paints G n) [])) (number F 0) (knots (number F 0))

/-- The contexts of the proofs with n links. -/
def pools (n : ℕ) : List (List Formula) := packs span (shallow 2) (Nat.mul 2 n)

/-- After a renaming of the roots, X is a proof of F with the table T. -/
def Placed (X : Linking Γ) (F : List Formula) (T : Tab) : Prop :=
  ∃ σ : Equiv.Perm Addr, (∀ z, seqOf (number F 0) (σ z) = Γ z) ∧ Fits σ X T.table

lemma arranged (t : Modest X) : ∃ (zs : List Addr) (F : Addr → Formula) (L : List Formula)
    (σ : Equiv.Perm Addr), Image.Enumerates Γ zs ∧ (∀ z ∈ zs, Γ z = some (F z)) ∧
      L ∈ pools (Fintype.card (ofAnnals X).ι) ∧ (∀ z, seqOf (number L 0) (σ z) = Γ z) ∧
        knots (number L 0) = (zs.map fun z => conjs (F z)).sum := by
  obtain ⟨zs,e⟩ := Image.enumerate t.target.fin
  let F (z : Addr) : Formula := (Γ z).getD (lit 0 true)
  have f (z) (m : z ∈ zs) : Γ z = some (F z) := by
    obtain ⟨B,h⟩ := Option.ne_none_iff_exists'.mp ((e.2 z).mp m)
    change Γ z = some ((Γ z).getD _)
    rw [h]; rfl
  obtain ⟨l',p,q⟩ := packs_spec (w:=span) (f:=F) (l:=zs) (m:=2 * Fintype.card (ofAnnals X).ι)
    (L:=shallow 2) (fun B _ => span_pos B) (fun z m => mem_shallow.mpr (t.low z _ (f z m)))
      (total_leaves t.hit e f)
  let G : Ctx := number (l'.map F) 0
  have g : Distinct G := number_distinct
  have nd : l'.Nodup := p.nodup_iff.mpr e.1
  have firsts : (G.map fun r => dec r.1) = (G.map Prod.fst).map dec := by rw [List.map_map]; rfl
  obtain ⟨σ,s⟩ := exists_perm (l:=l') (l':=G.map fun r => dec r.1) nd
    (by rw [firsts]; exact g.map fun _ _ h => dec_inj.mp h) (by simp [G,number_length])
  have hG : G = l'.map fun z => (code (σ z),F z) := by
    refine pairs_ext ?_ number_snd
    have := congrArg (List.map code) s
    rw [List.map_map,List.map_map] at this
    refine (Eq.symm (this.trans (List.map_congr_left fun r _ => ?_)))
    exact code_dec r.1
  refine ⟨zs,F,l'.map F,σ,e,f,q,fun z => ?_,?_⟩
  · change seqOf G (σ z) = Γ z
    by_cases m : z ∈ l'
    · rw [f z (p.mem_iff.mp m)]
      exact find_of_mem g (hG ▸ List.mem_map_of_mem (f:=fun z => (code (σ z),F z)) m)
    · rw [not_ne_iff.mp (mt (e.2 z).mpr (mt p.mem_iff.mpr m))]
      by_contra k
      obtain ⟨r,k,q⟩ := find_mem k
      rw [hG] at k
      obtain ⟨w,h,rfl⟩ := List.mem_map.mp k
      exact m (σ.injective (code_iff.mp q) ▸ h)
  · change knots G = _
    rw [knots_eq,hG,List.map_map]
    exact (p.map fun z => conjs (F z)).sum_eq

/-- Every modest proof has one of the tables. -/
theorem drafts_spec (t : Modest X) : ∃ F ∈ pools (Fintype.card (ofAnnals X).ι),
    ∃ T ∈ drafts F (Fintype.card (ofAnnals X).ι), Placed (ofAnnals X) F T := by
  obtain ⟨zs,F,L,σ,e,f,m,sz,k⟩ := arranged t
  have more := links_more t.target.inc t.free t.hit e f
  have g : Distinct (number L 0) := number_distinct
  by_cases one : Fintype.card (ofAnnals X).ι = 1 + (zs.map fun z => conjs (F z)).sum
  · obtain ⟨T,h,b⟩ := tabs_spec (K:=false) (c:=0) (X:=X) (σ:=σ) g sz (col:=fun _ => false)
      (fun u v => (edges_all t.target.inc t.free t.hit e f one u v).trans (by simp))
      (fun _ h => by cases h) (fun l a s h q => by
        cases s with
        | true => cases (q rfl).1
        | false =>
          obtain ⟨u,r⟩ := t.hit l a h
          exact ⟨u,r,rfl⟩)
    refine ⟨L,m,T,?_,σ,sz,b⟩
    change T ∈ cond (Nat.beq (Nat.succ (knots (number L 0))) _) _ _
    rw [k,beq_iff.mpr (show Nat.succ _ = _ by rw [one,Nat.add_comm]),Bool.cond_true,each_eq]
    exact List.mem_map_of_mem h
  · have none_ : (zs.map fun z => conjs (F z)).sum ≠ 0 := fun h =>
      one (by rw [links_one t.target.inc t.free e f h,h])
    have := t.links
    have three : Fintype.card (ofAnnals X).ι = 3 := by omega
    have single : (zs.map fun z => conjs (F z)).sum = 1 := by omega
    obtain ⟨col,adj,away,all⟩ := edges_tint t.target.inc t.free e f three single
    have form (u) : Γ ((ofAnnals X).loc u).1 = some (F ((ofAnnals X).loc u).1) :=
      f _ ((e.2 _).mpr ((ofAnnals X).leaf u).live)
    obtain ⟨T,h,b⟩ := paints_spec g sz t.hit adj (fun u A h n => away u (by
      rwa [Option.some.inj ((form u).symm.trans h)])) fun s b => by
        obtain ⟨u,h,c⟩ := all s b
        exact ⟨u,_,form u,h,c⟩
    refine ⟨L,m,T,?_,σ,sz,b⟩
    change T ∈ cond (Nat.beq (Nat.succ (knots (number L 0))) _) _ _
    rw [k,single,three]
    rw [three] at h
    exact h

end Eval

end PWS.LKStar.Hughes
