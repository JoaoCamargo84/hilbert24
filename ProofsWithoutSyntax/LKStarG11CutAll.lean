import ProofsWithoutSyntax.LKStarG11CutColour
import ProofsWithoutSyntax.LKStarG11CutDefault

/-!
# Tables of all small Mix-free proofs

`filled` lists the tables of all Mix-free proofs over a context with at most three links that
use every leaf. No root is distinguished. The kernel compares these tables with a list of
derivations, up to the names of the roots.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Image (Annals Enumerates strongProof)
open Perm (Addr ASeq PT)
open Atomic (StrongAt)
open Graph (litLabel)

/-- A Mix-free LK* proof over the atom 0 that uses every leaf, with at most two nested
connectives in every root. -/
structure Little {Γ : ASeq} (X : Annals Γ) : Prop where
  target : Compound.Target Γ
  free : StrongAt X 0
  hit : AllHit X
  low : ∀ z B, Γ z = some B → Low 2 B

/-- X and Y agree up to isomorphism and a renaming of the roots. -/
def Akin {Γ Δ : ASeq} (X : Annals Γ) (Y : Annals Δ) : Prop :=
  ∃ ρ : Equiv.Perm Addr, (∀ z, Δ (ρ z) = Γ z) ∧ (ofAnnals X).Renames ρ (ofAnnals Y)

namespace Eval

variable {Γ Δ : ASeq} {G H : Ctx} {T U : Tab} {A : Formula} {c d n : ℕ}

/-! ## Leaves with colours -/

/-- The leaf crosses another one. -/
def deep (G : Ctx) (a : Place) : Bool := someOf (fun q => crossing G a q.1) (places G)

/-- All ways to give every leaf in a list one or both colours. Leaves that cross no other leaf
have the colour false. -/
def coats (G : Ctx) (L : List (Place × Bool)) : List (List (Dot × Bool)) :=
  List.rec [[]] (fun q _ r => cond (deep G q.1)
    (app (each (fun D => ((q.1,false),q.2) :: D) r) (app (each (fun D => ((q.1,true),q.2) :: D) r)
      (each (fun D => ((q.1,false),q.2) :: ((q.1,true),q.2) :: D) r)))
    (each (fun D => ((q.1,false),q.2) :: D) r)) L

/-- Every leaf that crosses another one has a neighbour of its colour, and both colours occur. -/
def dense (G : Ctx) (D : List (Dot × Bool)) : Bool :=
  cond (every (fun d => cond (deep G d.1.1) (someOf (fun e => nigh G d.1 e.1) D) true) D)
    (every (fun b => someOf (fun d => cond (alike d.1.2 b) (deep G d.1.1) false) D) [false,true]) false

/-- The tables of a context with one conjunction, two components and n links. -/
def pairs (G : Ctx) (n : ℕ) : List (Ctx × Tab) :=
  each (Prod.mk G) (sift (fun T => cond (clash T) false true)
    (spread (sift (dense G) (coats G (places G))) fun D => each (draft G) (fills D n)))

/-- All tables of small proofs over G with n links. -/
def filled (n : ℕ) (G : Ctx) : List (Ctx × Tab) :=
  cond (Nat.beq (Nat.succ (knots G)) n) (tabs G 0 n false)
    (cond (cond (Nat.beq n 3) (Nat.beq (knots G) 1) false) (pairs G n) [])

/-- The dots in use. -/
def worn (U : Dot → Prop) (L : List (Place × Bool)) : List (Dot × Bool) :=
  L.flatMap fun q => [((q.1,false),q.2),((q.1,true),q.2)].filter fun d => U d.1

lemma worn_mem {U : Dot → Prop} {L : List (Place × Bool)} {a : Place} {t s : Bool} :
    ((a,t),s) ∈ worn U L ↔ (a,s) ∈ L ∧ U (a,t) := by
  unfold worn
  simp only [List.mem_flatMap,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,
    decide_eq_true_eq]
  constructor
  · rintro ⟨q,m,h|h,u⟩ <;> cases h <;> exact ⟨m,u⟩
  · rintro ⟨m,u⟩
    exact ⟨_,m,by cases t <;> simp,u⟩

lemma worn_coats {U : Dot → Prop} {L : List (Place × Bool)} (h : ∀ q ∈ L, U (q.1,false) ∨ U (q.1,true))
    (k : ∀ a, U (a,true) → deep G a = true) : worn U L ∈ coats G L := by
  induction L with
  | nil => exact List.mem_singleton_self _
  | cons q L ih =>
    have ih := ih fun q m => h q (List.mem_cons_of_mem _ m)
    have hq := h q (List.mem_cons_self ..)
    change _ ∈ cond (deep G q.1) (app (each _ (coats G L)) (app (each _ (coats G L)) (each _ (coats G L))))
      (each _ (coats G L))
    have e : worn U (q :: L) = ([((q.1,false),q.2),((q.1,true),q.2)].filter fun d => U d.1) ++ worn U L := rfl
    rw [e]
    simp only [app_eq,each_eq]
    by_cases a : U (q.1,false) <;> by_cases b : U (q.1,true)
    · rw [k _ b]
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,?_⟩))
      simp [a,b]
    · have : ([((q.1,false),q.2),((q.1,true),q.2)].filter fun d : Dot × Bool => U d.1) = [((q.1,false),q.2)] := by
        simp [a,b]
      rw [this]
      cases deep G q.1
      · exact List.mem_map.mpr ⟨_,ih,rfl⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · rw [k _ b]
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,?_⟩))
      simp [a,b]
    · exact (hq.elim a b).elim

lemma worn_nodup {U : Dot → Prop} (h : Distinct G) : (worn U (places G)).Nodup := by
  unfold worn
  refine List.nodup_flatMap.mpr ⟨fun q _ => List.Nodup.filter _ (by simp),
    (places_nodup h).imp fun {q q'} n r a b => n ?_⟩
  have key {q : Place × Bool} (h : r ∈ ([((q.1,false),q.2),((q.1,true),q.2)].filter
      fun d : Dot × Bool => U d.1)) : q = (r.1.1,r.2) := by
    have h := (List.mem_filter.mp h).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl
  rw [key a,key b]

lemma deep_iff (g : Distinct G) {a : Place} {x : Atom ℕ} (ha : Leaf (seqOf G) a.loc x) :
    deep G a = true ↔ ∃ l y, Leaf (seqOf G) l y ∧ (raw (seqOf G)).Adj a.loc l := by
  unfold deep
  rw [someOf_eq]
  constructor
  · rintro ⟨q,m,h⟩
    obtain ⟨n,k⟩ := (mem_places (distinct_proper g)).mp (show (q.1,q.2) ∈ _ from m)
    exact ⟨_,_,k,(crossing_iff ha k).mpr h⟩
  · rintro ⟨l,y,k,h⟩
    obtain ⟨c,b,rfl,m⟩ := leaf_place (distinct_proper g) k
    exact ⟨_,m,(crossing_iff ha k).mp h⟩

section Drawings

variable {X : Annals Γ} {σ : Equiv.Perm Addr}

/-- The table of a proof whose edges are given by two colours is found. -/
theorem pairs_spec (g : Distinct G) (e : ∀ z, seqOf G (σ z) = Γ z) (hit : AllHit X)
    {col : Token (ofAnnals X).ι → Bool}
    (adj : ∀ u v, (ofAnnals X).C.Adj u v ↔
      (raw Γ).Adj ((ofAnnals X).loc u) ((ofAnnals X).loc v) ∧ col u = col v)
    (near : ∀ u l, (raw Γ).Adj ((ofAnnals X).loc u) l → ∃ v, (ofAnnals X).C.Adj u v)
    (live : ∀ u, col u = true → ∃ v, (ofAnnals X).C.Adj u v)
    (both : ∀ b, ∃ u v, (ofAnnals X).C.Adj u v ∧ col u = b) :
    ∃ T, (G,T) ∈ pairs G (Fintype.card (ofAnnals X).ι) ∧ Fits σ (ofAnnals X) T.table := by
  have pr := distinct_proper g
  let f (u : Token (ofAnnals X).ι) : Dot :=
    ((code (σ ((ofAnnals X).loc u).1),((ofAnnals X).loc u).2),col u)
  let U (d : Dot) : Prop := ∃ u, f u = d
  have at_ (u) : (f u).1.loc = ren σ ((ofAnnals X).loc u) := Prod.ext (dec_code _) rfl
  have lf (u) : Leaf (seqOf G) (f u).1.loc (litLabel (ofAnnals X).name u) := by
    rw [at_]; exact (leaf_ren e).mpr ((ofAnnals X).leaf u)
  have cr (u v) : nigh G (f u) (f v) = true ↔ (ofAnnals X).C.Adj u v := by
    have k := crossing_iff (lf u) (lf v)
    rw [at_,at_,raw_ren e] at k
    exact nigh_iff.trans ((and_congr_left' k.symm).trans (adj u v).symm)
  have down (u) (h : ∃ v, (ofAnnals X).C.Adj u v) : deep G (f u).1 = true := by
    obtain ⟨v,h⟩ := h
    refine (deep_iff g (lf u)).mpr ⟨_,_,lf v,?_⟩
    rw [at_,at_,raw_ren e]
    exact ((adj u v).mp h).1
  have up (u) (h : deep G (f u).1 = true) : ∃ v, (ofAnnals X).C.Adj u v := by
    obtain ⟨l,y,_,k⟩ := (deep_iff g (lf u)).mp h
    refine near u (ren σ.symm l) ((raw_ren e).mp ?_)
    rw [← at_,show ren σ (ren σ.symm l) = l from Prod.ext (σ.apply_symm_apply _) rfl]
    exact k
  have mem {d : Dot × Bool} (m : d ∈ worn U (places G)) : ∃ k, f (k,d.2) = d.1 := by
    obtain ⟨⟨a,t⟩,s⟩ := d
    obtain ⟨m,u,h⟩ := worn_mem.mp m
    obtain ⟨x,i⟩ := (mem_places pr).mp m
    have w := lf u
    rw [h] at w
    have y : u.2 = s := tint_inj (leaf_unique w i)
    exact ⟨u.1,by rw [← y]; exact h⟩
  have inD (u) : (f u,u.2) ∈ worn U (places G) :=
    worn_mem.mpr ⟨(mem_places pr).mpr ⟨_,lf u⟩,u,rfl⟩
  have coat : worn U (places G) ∈ coats G (places G) := by
    refine worn_coats (fun q m => ?_) fun a ⟨u,h⟩ => ?_
    · obtain ⟨⟨c,p⟩,s⟩ := q
      obtain ⟨x,i⟩ := (mem_places pr).mp m
      have r : ren σ (σ.symm (dec c),p) = Place.loc (c,p) := Prod.ext (σ.apply_symm_apply _) rfl
      obtain ⟨u,h⟩ := hit _ _ ((leaf_ren e).mp (r ▸ i))
      have : (f u).1 = (c,p) := by
        change (code (σ ((ofAnnals X).loc u).1),((ofAnnals X).loc u).2) = _
        rw [h]
        exact Prod.ext (by change code (σ (σ.symm (dec c))) = c; rw [σ.apply_symm_apply,code_dec]) rfl
      cases hc : col u
      · exact .inl ⟨u,Prod.ext this hc⟩
      · exact .inr ⟨u,Prod.ext this hc⟩
    · have := down u (live u (congrArg Prod.snd h))
      rwa [h] at this
  have good : dense G (worn U (places G)) = true := by
    refine cond_true_iff.mpr ⟨(every_eq _ _).mpr fun d m => ?_,(every_eq _ _).mpr fun b _ => ?_⟩
    · obtain ⟨k,h⟩ := mem m
      cases q : deep G d.1.1 with
      | false => rfl
      | true =>
        rw [← h] at q
        obtain ⟨v,a⟩ := up _ q
        refine (someOf_eq _ _).mpr ⟨_,inD v,?_⟩
        rw [← h]
        exact (cr _ _).mpr a
    · obtain ⟨u,v,a,k⟩ := both b
      exact (someOf_eq _ _).mpr ⟨_,inD u,cond_true_iff.mpr ⟨alike_iff.mpr k,down u ⟨v,a⟩⟩⟩
  obtain ⟨l,n,m,h⟩ := fills_spec (f:=f) (worn_nodup (U:=U) g) inD fun d m => mem m
  have d := draft_fits (σ:=σ) (G:=G) (X:=ofAnnals X) (f:=f) n m (fun u => (at_ u).symm)
    fun u v => (cr u v).symm
  refine ⟨_,?_,d⟩
  unfold pairs
  rw [each_eq,sift_eq (p:=fun T => cond (clash T) false true),spread_eq]
  refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨worn U (places G),?_,?_⟩,?_⟩)
  · rw [sift_eq]; exact List.mem_filter.mpr ⟨coat,good⟩
  · rw [each_eq]; exact List.mem_map_of_mem h
  · rw [clash_spec d]; rfl

/-! ## Contexts without a chosen root -/

/-- The contexts of small proofs with n links. -/
def boards (n : ℕ) : List (List Formula) :=
  packs span (sift (fun B => Nat.ble (span B) (Nat.mul 2 n)) (shallow 2)) (Nat.mul 2 n)

/-- X has this context and this table after a renaming of the roots. -/
def Plot (X : Linking Γ) (s : Ctx × Tab) : Prop :=
  ∃ σ : Equiv.Perm Addr, (∀ z, seqOf s.1 (σ z) = Γ z) ∧ Fits σ X s.2.table

/-- Every small proof is listed. -/
theorem filled_spec (t : Little X) (hn : Fintype.card (ofAnnals X).ι = n) (l : n ≤ 3) :
    ∃ F ∈ boards n, ∃ T, (number F 0,T) ∈ filled n (number F 0) ∧ Plot (ofAnnals X) (number F 0,T) := by
  obtain ⟨zs,e⟩ := Image.enumerate t.target.fin
  let F (z : Addr) : Formula := (Γ z).getD (lit 0 true)
  have f (z) (m : z ∈ zs) : Γ z = some (F z) := by
    obtain ⟨B,h⟩ := Option.ne_none_iff_exists'.mp ((e.2 z).mp m)
    change Γ z = some ((Γ z).getD _)
    rw [h]; rfl
  have total := total_leaves t.hit e f
  rw [hn] at total
  obtain ⟨l',p,q⟩ := packs_spec (w:=span) (f:=F) (l:=zs) (m:=2 * n)
    (L:=sift (fun B => Nat.ble (span B) (2 * n)) (shallow 2))
    (fun B _ => span_pos B) (fun z m => by
      rw [sift_eq]
      refine List.mem_filter.mpr ⟨mem_shallow.mpr (t.low z _ (f z m)),?_⟩
      exact Nat.ble_eq_true_of_le ((List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f:=fun z => span (F z)) m)).trans total)) total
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
  have sz (z) : seqOf G (σ z) = Γ z := by
    by_cases m : z ∈ l'
    · rw [f z (p.mem_iff.mp m)]
      exact find_of_mem g (hG ▸ List.mem_map_of_mem (f:=fun z => (code (σ z),F z)) m)
    · rw [not_ne_iff.mp (mt (e.2 z).mpr (mt p.mem_iff.mpr m))]
      by_contra k
      obtain ⟨r,k,q⟩ := find_mem k
      rw [hG] at k
      obtain ⟨w,h,rfl⟩ := List.mem_map.mp k
      exact m (σ.injective (code_iff.mp q) ▸ h)
  have k : knots G = (zs.map fun z => conjs (F z)).sum := by
    rw [knots_eq,hG,List.map_map]
    exact (p.map fun z => conjs (F z)).sum_eq
  refine ⟨l'.map F,q,?_⟩
  change ∃ T, (G,T) ∈ filled n G ∧ Plot (ofAnnals X) (G,T)
  have more := links_more t.target.inc t.free t.hit e f
  unfold filled
  by_cases one : Fintype.card (ofAnnals X).ι = 1 + (zs.map fun z => conjs (F z)).sum
  · obtain ⟨T,h,b⟩ := tabs_spec (K:=false) (c:=0) (X:=X) (σ:=σ) g sz (col:=fun _ => false)
      (fun u v => (edges_all t.target.inc t.free t.hit e f one u v).trans (by simp))
      (fun _ h => by cases h) (fun l a s h q => by
        cases s with
        | true => cases (q rfl).1
        | false =>
          obtain ⟨u,r⟩ := t.hit l a h
          exact ⟨u,r,rfl⟩)
    rw [hn] at h
    refine ⟨T,?_,σ,sz,b⟩
    rw [beq_iff.mpr (show Nat.succ (knots G) = n by omega)]
    exact h
  · have none_ : (zs.map fun z => conjs (F z)).sum ≠ 0 := fun h =>
      one (by rw [links_one t.target.inc t.free e f h,h])
    have three : Fintype.card (ofAnnals X).ι = 3 := by omega
    have single : (zs.map fun z => conjs (F z)).sum = 1 := by omega
    obtain ⟨col,adj,near,live,both⟩ := edges_colour t.target.inc t.free e f three single
    obtain ⟨T,h,b⟩ := pairs_spec g sz t.hit adj near live both
    rw [hn] at h
    refine ⟨T,?_,σ,sz,b⟩
    rw [beq_false.mpr (show Nat.succ (knots G) ≠ n by omega),beq_iff.mpr (show n = 3 by omega),
      beq_iff.mpr (show knots G = 1 by omega)]
    exact h

end Drawings

/-! ## Tables up to the names of all roots -/

/-- T over G and U over H are the same after a renaming of the roots. -/
def suits (G : Ctx) (T : Tab) (H : Ctx) (U : Tab) : Bool :=
  someOf (fun q => twin (move q T) U) (assign G H)

def Shifts (G : Ctx) (T : Tab) (H : Ctx) (U : Tab) : Prop :=
  ∃ τ : Equiv.Perm Addr, (∀ z, seqOf H (τ z) = seqOf G z) ∧
    Same ⟨fun u => ren τ (T.table.loc u),T.table.adj⟩ U.table

/-- A renaming of the roots matches the two contexts. -/
lemma shift_perm (g : Distinct G) (h : Distinct H) {τ : Equiv.Perm Addr}
    (e : ∀ z, seqOf H (τ z) = seqOf G z) :
    (G.map fun r => (code (τ (dec r.1)),r.2)).Perm H := by
  let t (n : ℕ) : ℕ := code (τ (dec n))
  have ti : Function.Injective t := fun x y h => dec_inj.mp (τ.injective (code_iff.mp h))
  have get (n : ℕ) : find (t n) H = find n G := by
    rw [← seqOf_dec,← seqOf_dec]
    change seqOf H (dec (code _)) = _
    rw [dec_code,e]
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun ⟨x,B⟩ => ?_
  · refine (List.Nodup.of_map _ g).map fun r s h => ?_
    obtain ⟨u,v⟩ := Prod.mk.inj h
    exact Prod.ext (ti u) v
  · exact List.Nodup.of_map _ h
  · rw [List.mem_map,mem_ctx h]
    constructor
    · rintro ⟨⟨y,B'⟩,m,k⟩
      cases k
      exact (get y).trans ((mem_ctx g).mp m)
    · intro m
      have back : t (code (τ.symm (dec x))) = x := by
        change code (τ (dec (code _))) = x
        rw [dec_code,τ.apply_symm_apply,code_dec]
      refine ⟨(code (τ.symm (dec x)),B),(mem_ctx g).mpr ?_,Prod.ext back rfl⟩
      rw [← get,back]; exact m

/-- The test is exact. -/
theorem suits_iff (g : Distinct G) (h : Distinct H) (live : ∀ u, seqOf G (T.table.loc u).1 ≠ none) :
    suits G T H U = true ↔ Shifts G T H U := by
  unfold suits
  rw [someOf_eq]
  constructor
  · rintro ⟨q,m,k⟩
    obtain ⟨f,s,p⟩ := assign_sound m
    have nf : (q.map Prod.fst).Nodup := f ▸ g
    have ns : (q.map Prod.snd).Nodup := s.nodup_iff.mpr h
    obtain ⟨τ,t⟩ := exists_perm (l:=(q.map Prod.fst).map dec) (l':=(q.map Prod.snd).map dec)
      (nf.map fun _ _ e => dec_inj.mp e) (ns.map fun _ _ e => dec_inj.mp e) (by simp)
    simp only [List.map_map] at t
    have t (r) (m : r ∈ q) : τ (dec r.1) = dec r.2 := List.map_inj_left.mp t r m
    have both (r) (m : r ∈ q) : ∃ B, find r.1 G = some B ∧ find r.2 H = some B := by
      obtain ⟨B,u,v⟩ := p r m
      exact ⟨B,find_of_mem g u,find_of_mem h v⟩
    have from_ {z} (n : seqOf G z ≠ none) : ∃ r ∈ q, r.1 = code z := by
      obtain ⟨r,m,e⟩ := find_mem n
      have := List.mem_map_of_mem (f:=Prod.fst) m
      rw [← f] at this
      obtain ⟨s,m,l⟩ := List.mem_map.mp this
      exact ⟨s,m,l.trans e⟩
    have onto {z} (n : seqOf H z ≠ none) : ∃ r ∈ q, r.2 = code z := by
      obtain ⟨r,m,e⟩ := find_mem n
      have := s.symm.subset (List.mem_map_of_mem (f:=Prod.fst) m)
      obtain ⟨s,m,l⟩ := List.mem_map.mp this
      exact ⟨s,m,l.trans e⟩
    refine ⟨τ,fun z => ?_,(move_same fun u => ?_).trans (twin_iff.mp k)⟩
    · by_cases n : seqOf G z = none
      · rw [n]
        by_contra n'
        obtain ⟨r,m,e⟩ := onto n'
        have : τ (dec r.1) = τ z := (t r m).trans (by rw [e,dec_code])
        obtain ⟨B,u,_⟩ := both r m
        rw [← τ.injective this,seqOf_dec,u] at n
        cases n
      · obtain ⟨r,m,e⟩ := from_ n
        obtain ⟨B,u,v⟩ := both r m
        have ez : z = dec r.1 := by rw [e,dec_code]
        rw [ez,t r m,seqOf_dec,seqOf_dec,u,v]
    · obtain ⟨r,m,e⟩ := from_ (live u)
      rw [← e,send_of_mem nf m,← t r m,e,dec_code]
  · rintro ⟨τ,e,k⟩
    refine ⟨_,assign_complete (τ:=fun n => code (τ (dec n))) (shift_perm g h e),
      twin_iff.mpr (Same.trans (Same.symm (move_same (τ:=τ) fun u => ?_)) k)⟩
    have nf : ((G.map fun r => (r.1,code (τ (dec r.1)))).map Prod.fst).Nodup := by
      rw [List.map_map]; exact g
    obtain ⟨r,m,e⟩ := find_mem (live u)
    have key : send (G.map fun r => (r.1,code (τ (dec r.1)))) (code (T.table.loc u).1) =
        code (τ (dec (code (T.table.loc u).1))) := by
      rw [← e]
      exact send_of_mem nf (List.mem_map_of_mem (f:=fun r => (r.1,code (τ (dec r.1)))) m)
    rw [key,dec_code,dec_code]

section Pairs

variable {X : Annals Γ} {Y : Annals Δ}

lemma Plot.live (h : Plot (ofAnnals X) (G,T)) (u : Token (Fin T.length)) :
    seqOf G (T.table.loc u).1 ≠ none := by
  obtain ⟨σ,e,f,_,b⟩ := h
  rw [← b u]
  change seqOf G (σ _) ≠ none
  rw [e]
  exact ((ofAnnals X).leaf _).live

lemma Plot.shifts (h : Plot (ofAnnals X) (G,T)) (m : Shifts G T H U) : Plot (ofAnnals X) (H,U) := by
  obtain ⟨σ,e,f,p,q⟩ := h
  obtain ⟨τ,d,s⟩ := m
  refine ⟨σ.trans τ,fun z => (d (σ z)).trans (e z),
    Fits.like (U:=⟨fun u => ren τ (T.table.loc u),T.table.adj⟩) ?_ s⟩
  exact ⟨f,p,fun u => congrArg (ren τ) (q u)⟩

lemma Plot.alike (h : Plot (ofAnnals X) (G,T)) (k : Plot (ofAnnals Y) (G,T)) : Akin X Y := by
  obtain ⟨σ,e,f,p,q⟩ := h
  obtain ⟨τ,d,g,r,s⟩ := k
  refine ⟨σ.trans τ.symm,fun z => ?_,⟨f.symm.trans g,fun u v => ?_⟩,fun u => ?_⟩
  · change Δ (τ.symm (σ z)) = Γ z
    rw [← d,τ.apply_symm_apply,e]
  · have := (p (f.symm u.1,u.2) (f.symm v.1,v.2)).trans (r _ _).symm
    simpa using this
  · have := (s (f.symm u.1,u.2)).trans (q _).symm
    rw [show ((f (f.symm u.1),u.2) : Token _) = u from Prod.ext (f.apply_symm_apply _) rfl] at this
    refine ren_inj (σ:=τ) (this.trans (Prod.ext ?_ rfl))
    exact (τ.apply_symm_apply _).symm

end Pairs

lemma Akin.shifts {X : Annals Γ} {Y : Annals Δ} (s : Akin X Y) (h : Plot (ofAnnals X) (G,T))
    (k : Plot (ofAnnals Y) (H,U)) : Shifts G T H U := by
  obtain ⟨ρ,e,m,b⟩ := s
  obtain ⟨σ,e',f,p,q⟩ := h
  obtain ⟨τ,e'',t⟩ := k
  let π : Equiv.Perm Addr := (σ.symm.trans ρ).trans τ
  have πσ (z) : π (σ z) = τ (ρ z) := by
    change τ (ρ (σ.symm (σ z))) = _
    rw [σ.symm_apply_apply]
  refine ⟨π,fun z => ?_,?_⟩
  · change seqOf H (τ (ρ (σ.symm z))) = _
    rw [e'',e,← e',σ.apply_symm_apply]
  · refine Fits.same (X:=ofAnnals Y) (σ:=τ) ?_ t
    refine ⟨f.trans m.e,fun u v => ?_,fun u => ?_⟩
    · exact (m.adj _ _).symm.trans (p u v)
    · refine (congrArg (ren τ) (b (f u.1,u.2))).trans ?_
      change ren τ (ren ρ _) = ren π (T.table.loc u)
      rw [← q u]
      exact Prod.ext (πσ _).symm rfl

/-! ## Lists of derivations -/

section Lists

variable {F : List Formula} {x y : PT} {xs : List PT} {gs : List (List Formula × List PT)}
  {k : ℕ}

lemma sheet_plot (p : Perm.Proves x Δ) (h : checks x = some G) :
    Plot (ofAnnals (strongProof p)) (G,tableau x) := by
  obtain ⟨_,b,e⟩ := checks_spec h
  obtain ⟨f,u,v⟩ := strong_tableau p b
  exact ⟨.refl _,fun z => congrFun (e.symm.trans p.2.1) z,f,u,v⟩

/-- The place of a formula in the list of formulas with at most n nested connectives. -/
def rank : ℕ → Formula → ℕ := Nat.rec (fun A => Formula.rec (fun _ s => cond s 0 1) (fun _ _ _ _ => 0)
    (fun _ _ _ _ => 0) A)
  fun n r A => (fun s => Formula.casesOn A
    (fun _ b => Nat.add (Nat.mul 2 (Nat.mul s s)) (cond b 0 1))
    (fun B C => Nat.add (Nat.mul (r B) s) (r C))
    (fun B C => Nat.add (Nat.mul s s) (Nat.add (Nat.mul (r B) s) (r C))))
      (Nat.rec 2 (fun _ s => Nat.add (Nat.mul 2 (Nat.mul s s)) 2) n)

/-- At most n nested connectives over the atom 0. -/
def shy : ℕ → Formula → Bool := Nat.rec
  (fun A => Formula.casesOn A (fun x _ => Nat.beq x 0) (fun _ _ => false) fun _ _ => false)
  fun _ r A => Formula.casesOn A (fun x _ => Nat.beq x 0) (fun B C => cond (r B) (r C) false)
    fun B C => cond (r B) (r C) false

lemma shy_low (h : shy n A = true) : Low n A := by
  induction n generalizing A with
  | zero =>
    cases A with
    | lit x s => obtain rfl := beq_iff.mp h; exact .lit s
    | conj | disj => cases h
  | succ n ih =>
    cases A with
    | lit x s => obtain rfl := beq_iff.mp h; exact .lit s
    | conj B C => obtain ⟨a,b⟩ := cond_true_iff.mp h; exact .conj (ih a) (ih b)
    | disj B C => obtain ⟨a,b⟩ := cond_true_iff.mp h; exact .disj (ih a) (ih b)

/-- A number that determines a context whose roots occur at most six times. -/
def value (F : List Formula) : ℕ :=
  List.rec 0 (fun A _ r => Nat.add (Nat.pow 7 (Nat.sub 202 (rank 2 A))) r) F

lemma value_perm {F F' : List Formula} (h : F.Perm F') : value F = value F' := by
  have (F : List Formula) : value F = (F.map fun A => 7 ^ (202 - rank 2 A)).sum := by
    induction F with
    | nil => rfl
    | cons A F ih => exact congrArg (7 ^ (202 - rank 2 A) + ·) ih
  rw [this,this]
  exact (h.map _).sum_eq

/-- A correct derivation with n links of a context with value v, in which every leaf is used. -/
def goodAll (n v : ℕ) (x : PT) : Bool :=
  Option.rec false (fun G => cond (cond (single G) (Nat.beq (value (each Prod.snd G)) v) false)
    (cond (cond (flat G) (Nat.beq (size (tableau x)) n) false)
      (cond (used G (tableau x)) (every (fun r => shy 2 r.2) G) false) false) false) (checks x)

lemma goodAll_spec {v : ℕ} (h : goodAll n v x = true) : ∃ G, checks x = some G ∧ Distinct G ∧
    value (G.map Prod.snd) = v ∧ Perm.Proves x x.concl ∧
      ∀ p : Perm.Proves x x.concl, Little (strongProof p) ∧ Fintype.card (ofAnnals (strongProof p)).ι = n := by
  unfold goodAll at h
  cases k : checks x with
  | none => rw [k] at h; cases h
  | some G =>
    rw [k] at h
    obtain ⟨a,b⟩ := cond_true_iff.mp h
    obtain ⟨g,a⟩ := cond_true_iff.mp a
    obtain ⟨f,b⟩ := cond_true_iff.mp b
    obtain ⟨f,s⟩ := cond_true_iff.mp f
    obtain ⟨u,l⟩ := cond_true_iff.mp b
    have g := single_iff.mp g
    obtain ⟨w,b,e⟩ := checks_spec k
    rw [each_eq] at a
    refine ⟨G,rfl,g,beq_iff.mp a,⟨w,rfl,by rw [e]; exact flat_incomp f⟩,fun p => ⟨?_,?_⟩⟩
    · have shows_ := strong_tableau p b
      have free : StrongAt (strongProof p) 0 := ⟨x,p,b,Image.iso_refl _⟩
      generalize strongProof p = X at shows_ free
      clear p
      revert X
      rw [e]
      intro X shows_ free
      exact ⟨⟨flat_incomp f,seqOf_finite G⟩,free,used_spec (distinct_proper g) u shows_,
        fun z B k => shy_low ((every_eq _ _).mp l (code z,B) (find_some k))⟩
    · obtain ⟨e,_⟩ := strong_tableau p b
      rw [← Fintype.card_congr e,Fintype.card_fin,← size_eq]
      exact beq_iff.mp s

/-- Every table of the context is the table of one of the derivations. -/
def coversAll (n : ℕ) (F : List Formula) (xs : List PT) : Bool :=
  every (fun s => someOf (fun x => Option.rec false (fun H => suits s.1 s.2 H (tableau x))
    (checks x)) xs) (filled n (number F 0))

def eqForms : List Formula → List Formula → Bool :=
  List.rec (fun F => List.casesOn F true fun _ _ => false)
    fun A _ r F => List.casesOn F false fun B F => cond (eqv A B) (r F) false

lemma eqvs_eq {F F' : List Formula} (h : eqForms F F' = true) : F = F' := by
  induction F generalizing F' with
  | nil => cases F' with
    | nil => rfl
    | cons => cases h
  | cons A F ih => cases F' with
    | nil => cases h
    | cons B F' =>
      obtain ⟨a,b⟩ := cond_true_iff.mp h
      exact congrArg₂ _ (eqv_iff.mp a) (ih b)

/-- The rows of the list are the contexts that have a table, in the same order. -/
def stroll (n : ℕ) : List (List Formula) → List (List Formula × List PT) → Bool :=
  List.rec (fun _ => true) fun F _ r gs => cond (List.casesOn (filled n (number F 0)) true fun _ _ => false)
    (r gs) (List.casesOn gs false fun g gs => cond (eqForms g.1 F) (r gs) false)

/-- Every context with a table has a row. -/
def Rowed (n : ℕ) (Fs : List (List Formula)) (gs : List (List Formula × List PT)) : Prop :=
  ∀ F ∈ Fs, ∀ s ∈ filled n (number F 0), ∃ g ∈ gs, g.1 = F

lemma stroll_spec {Fs : List (List Formula)} (h : stroll n Fs gs = true) : Rowed n Fs gs := by
  intro F m s k
  induction Fs generalizing gs with
  | nil => cases m
  | cons F' Fs ih =>
    change cond _ (stroll n Fs gs) _ = true at h
    rcases List.mem_cons.mp m with rfl|m
    · cases e : filled n (number F 0) with
      | nil => rw [e] at k; cases k
      | cons a l =>
        rw [e] at h
        cases gs with
        | nil => cases h
        | cons g gs => exact ⟨g,List.mem_cons_self ..,eqvs_eq (cond_true_iff.mp h).1⟩
    · cases e : filled n (number F' 0) with
      | nil => rw [e] at h; exact ih h m
      | cons a l =>
        rw [e] at h
        cases gs with
        | nil => cases h
        | cons g gs =>
          obtain ⟨g',m',c⟩ := ih (cond_true_iff.mp h).2 m
          exact ⟨g',List.mem_cons_of_mem _ m',c⟩

/-- The contexts can be read in parts. -/
lemma Rowed.part {Fs : List (List Formula)} {i j k : ℕ} (h : stroll n ((Fs.drop i).take j) (gs.drop k) = true)
    (t : Rowed n (Fs.drop (i + j)) gs) : Rowed n (Fs.drop i) gs := by
  intro F m s l
  rw [← List.take_append_drop j (Fs.drop i),List.drop_drop] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨g,m,e⟩ := stroll_spec h F m s l
    exact ⟨g,List.mem_of_mem_drop m,e⟩
  · exact t F m s l

/-- No two of the derivations agree. -/
def differAll (xs : List PT) : Bool :=
  List.rec true (fun x l r => cond (someOf (fun y => Option.rec true (fun G => Option.rec true
    (fun H => suits G (tableau x) H (tableau y)) (checks y)) (checks x)) l) false r) xs

/-- The numbers decrease. -/
def falling : List ℕ → Bool :=
  List.rec true fun m l r => cond (every (fun n => Nat.blt n m) l) r false

/-- All tests of a row of the list. -/
def tidyAll (n : ℕ) (g : List Formula × List PT) : Bool :=
  cond (every (goodAll n (value g.1)) g.2) (differAll g.2) false

lemma differ_all {v : ℕ} (h : differAll xs = true) (g : ∀ x ∈ xs, goodAll n v x = true) :
    xs.Pairwise fun x y => ∀ (p : Perm.Proves x x.concl) (q : Perm.Proves y y.concl),
      ¬ Akin (strongProof p) (strongProof q) := by
  induction xs with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨a,b⟩ := cond_false_iff.mp h
    refine .cons (fun y m p q s => ?_) (ih b fun y m => g y (List.mem_cons_of_mem _ m))
    refine Bool.false_ne_true (a.symm.trans ((someOf_eq _ _).mpr ⟨y,m,?_⟩))
    obtain ⟨G,e,dg,_⟩ := goodAll_spec (g x (List.mem_cons_self ..))
    obtain ⟨H,e',dh,_⟩ := goodAll_spec (g y (List.mem_cons_of_mem _ m))
    have dx := sheet_plot p e
    rw [e,e']
    exact (suits_iff dg dh dx.live).mpr (Akin.shifts s dx (sheet_plot q e'))

/-- Proofs over contexts with different values do not agree. -/
lemma akin_value {v w : ℕ} (hx : goodAll n v x = true) (hy : goodAll k w y = true)
    {p : Perm.Proves x x.concl} {q : Perm.Proves y y.concl}
    (s : Akin (strongProof p) (strongProof q)) : n = k ∧ v = w := by
  obtain ⟨G,e,dg,a,_,cx⟩ := goodAll_spec hx
  obtain ⟨H,e',dh,b,_,cy⟩ := goodAll_spec hy
  refine ⟨?_,?_⟩
  · obtain ⟨_,_,m,_⟩ := id s
    rw [← (cx p).2,← (cy q).2]
    exact Fintype.card_congr m.e
  · obtain ⟨τ,d,_⟩ := Akin.shifts s (sheet_plot p e) (sheet_plot q e')
    have := value_perm ((shift_perm dg dh d).map Prod.snd)
    rw [List.map_map] at this
    exact a.symm.trans (this.trans b)

/-- What the tests of a list say. -/
theorem list_spec (w : Rowed n (boards n) gs)
    (all : every (fun g => coversAll n g.1 g.2) gs = true) (t : every (tidyAll n) gs = true)
    (f : falling (gs.map fun g => value g.1) = true) (small : n ≤ 3) :
    (∀ x ∈ gs.flatMap Prod.snd, Perm.Proves x x.concl ∧ ∀ p : Perm.Proves x x.concl,
      Little (strongProof p) ∧ Fintype.card (ofAnnals (strongProof p)).ι = n) ∧
    (gs.flatMap Prod.snd).Pairwise (fun x y => ∀ (p : Perm.Proves x x.concl)
      (q : Perm.Proves y y.concl), ¬ Akin (strongProof p) (strongProof q)) ∧
    ∀ {Γ : ASeq} (X : Annals Γ), Little X → Fintype.card (ofAnnals X).ι = n →
      ∃ x ∈ gs.flatMap Prod.snd, ∀ p : Perm.Proves x x.concl, Akin X (strongProof p) := by
  have good {g} (m : g ∈ gs) : (∀ x ∈ g.2, goodAll n (value g.1) x = true) ∧ differAll g.2 = true := by
    obtain ⟨a,b⟩ := cond_true_iff.mp ((every_eq _ _).mp t g m)
    exact ⟨(every_eq _ _).mp a,b⟩
  refine ⟨fun x m => ?_,?_,fun X l c => ?_⟩
  · obtain ⟨g,m,i⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,_,_,p,c⟩ := goodAll_spec ((good m).1 x i)
    exact ⟨p,c⟩
  · have fall : gs.Pairwise fun g h => value h.1 < value g.1 := by
      clear w all t good
      induction gs with
      | nil => exact .nil
      | cons g gs ih =>
        obtain ⟨a,b⟩ := cond_true_iff.mp f
        refine .cons (fun h m => ?_) (ih b)
        have := (every_eq _ _).mp a _ (List.mem_map_of_mem (f:=fun g => value g.1) m)
        exact Nat.blt_eq.mp this
    refine List.pairwise_flatMap.mpr ⟨fun g m => differ_all (good m).2 (good m).1,?_⟩
    refine List.Pairwise.imp_of_mem (fun {g h} mg mh lt x hx y hy p q s => ?_) fall
    exact lt.ne' (akin_value ((good mg).1 x hx) ((good mh).1 y hy) s).2
  · obtain ⟨F,m,T,k,d⟩ := filled_spec l c small
    obtain ⟨g,mg,rfl⟩ := w F m _ k
    have cv := (every_eq _ _).mp all g mg
    obtain ⟨x,mx,h⟩ := (someOf_eq _ _).mp ((every_eq _ _).mp cv _ k)
    obtain ⟨H,e,dh,_⟩ := goodAll_spec ((good mg).1 x mx)
    rw [e] at h
    have h := (suits_iff number_distinct dh d.live).mp h
    exact ⟨x,List.mem_flatMap.mpr ⟨g,mg,mx⟩,fun p => (d.shifts h).alike (sheet_plot p e)⟩

end Lists

end Eval

end PWS.LKStar.Hughes
