import ProofsWithoutSyntax.LKStarHughesPacks
import ProofsWithoutSyntax.LKStarHughesEdges

/-!
# Tables from leaves

A leaf with a colour is a dot. A list of pairs of dots gives a table, where two ends are
adjacent if their leaves cross and their colours are equal. `fills` lists all ways to use
every dot of a context with a given number of links, and `clash` finds a set of links that
violates the condition on matchings.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Linking

variable {α κ μ : Type} {Γ Δ : ASeq} {X : Linking Γ} {Y : Linking Δ} {σ τ : Addr → Addr}
  {G : Ctx} {R T : Tab} {D : List ((Place × Bool) × Bool)} {A : Formula} {a : Place} {n c : ℕ}
  {s t K : Bool}

/-! ## Renamed tables -/

/-- After a renaming of the roots by σ, T is the table of X. -/
def Fits (σ : Addr → Addr) (X : Linking Γ) (T : Table κ) : Prop :=
  ∃ e : κ ≃ X.ι, (∀ u v, X.C.Adj (e u.1,u.2) (e v.1,v.2) ↔ T.adj u v = true) ∧
    ∀ u, ren σ (X.loc (e u.1,u.2)) = T.loc u

section Renamed

variable {U : Table κ} {V : Table μ}

lemma Fits.like (h : Fits σ X U) (k : Same U V) : Fits σ X V := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,p,q⟩ := k.symm
  exact ⟨f.trans e,fun u v => (a (f u.1,u.2) (f v.1,v.2)).trans (by rw [p]),
    fun u => (b (f u.1,u.2)).trans (q u).symm⟩

lemma Fits.same (h : Fits σ X U) (k : Fits σ X V) : Same U V := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,p,q⟩ := k
  have back (u : Token κ) : ((f (f.symm (e u.1)),u.2) : Token X.ι) = (e u.1,u.2) := by
    rw [f.apply_symm_apply]
  refine ⟨e.trans f.symm,fun u v => ?_,fun u => ?_⟩
  · refine Bool.eq_iff_iff.mpr ((a u v).symm.trans ?_)
    rw [← back u,← back v]
    exact p (f.symm (e u.1),u.2) (f.symm (e v.1),v.2)
  · refine (b u).symm.trans ?_
    rw [← back u]
    exact q (f.symm (e u.1),u.2)

lemma Fits.renames (h : Fits σ X U) (k : Y.Shows U) : X.Renames σ Y := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,p,q⟩ := k
  have back (u : Token X.ι) : ((e (e.symm u.1),u.2) : Token X.ι) = u := by
    rw [e.apply_symm_apply]
  refine ⟨⟨e.symm.trans f,fun u v => ?_⟩,fun u => ?_⟩
  · have := (a (e.symm u.1,u.2) (e.symm v.1,v.2)).trans (p _ _).symm
    rwa [back,back] at this
  · have := (b (e.symm u.1,u.2)).trans (q _).symm
    rw [back] at this
    exact this.symm

lemma fits_of_renames (h : X.Renames σ Y) (k : Y.Shows U) : Fits σ X U := by
  obtain ⟨m,b⟩ := h
  obtain ⟨f,p,q⟩ := k
  have back (u : Token κ) : m.tok (m.e.symm (f u.1),u.2) = (f u.1,u.2) :=
    Prod.ext (m.e.apply_symm_apply _) rfl
  refine ⟨f.trans m.e.symm,fun u v => ?_,fun u => ?_⟩
  · refine (m.adj _ _).trans ?_
    change Y.C.Adj (m.tok (m.e.symm (f u.1),u.2)) (m.tok (m.e.symm (f v.1),v.2)) ↔ _
    rw [back,back]
    exact p u v
  · refine (b _).symm.trans ?_
    change Y.loc (m.tok (m.e.symm (f u.1),u.2)) = _
    rw [back]
    exact q u

/-- The new root in a matching. -/
def send (q : List (ℕ × ℕ)) (c : ℕ) : ℕ :=
  List.rec c (fun r _ k => cond (Nat.beq r.1 c) r.2 k) q

def move (q : List (ℕ × ℕ)) (T : Tab) : Tab :=
  each (fun r => (⟨send q r.1.root,r.1.path,r.1.near⟩,⟨send q r.2.root,r.2.path,r.2.near⟩)) T

lemma move_same {q : List (ℕ × ℕ)} (h : ∀ u, (dec (send q (code (T.table.loc u).1))) =
    τ (T.table.loc u).1) : Same ⟨fun u => ren τ (T.table.loc u),T.table.adj⟩ (move q T).table := by
  have len : (move q T).length = T.length := by simp [move]
  have row (k : Fin (move q T).length) (b : Bool) : pick (move q T)[k] b =
      ⟨send q (pick (T[k.val]'(len ▸ k.isLt)) b).root,(pick (T[k.val]'(len ▸ k.isLt)) b).path,
        (pick (T[k.val]'(len ▸ k.isLt)) b).near⟩ := by
    change pick ((each _ T)[k.val]'k.isLt) b = _
    simp only [each_eq,List.getElem_map]
    cases b <;> rfl
  refine Same.symm ⟨finCongr len,fun u v => ?_,fun u => ?_⟩
  · change bit (pick (move q T)[u.1] u.2).near _ = _
    rw [row]; rfl
  · change (pick (move q T)[u.1] u.2).loc = _
    rw [row]
    have := h (finCongr len u.1,u.2)
    refine Prod.ext (Eq.trans ?_ this) rfl
    change dec _ = dec (send q (code (dec _)))
    rw [code_dec]; rfl

lemma Fits.move {q : List (ℕ × ℕ)} (h : Fits σ X T.table)
    (k : ∀ u, dec (send q (code (T.table.loc u).1)) = τ (T.table.loc u).1) :
    Fits (τ ∘ σ) X (move q T).table := by
  refine Fits.like (U:=⟨fun u => ren τ (T.table.loc u),T.table.adj⟩) ?_ (move_same k)
  obtain ⟨e,a,b⟩ := h
  exact ⟨e,a,fun u => congrArg (ren τ) (b u)⟩

end Renamed

/-! ## Dots -/

/-- A leaf and a colour. -/
abbrev Dot := Place × Bool

/-- The dots of a context with their signs. The leaves of the root c have both colours if K
is true. All other leaves have the colour false. -/
def dots (G : Ctx) (c : ℕ) (K : Bool) : List (Dot × Bool) :=
  spread (places G) fun q => cond (cond K (Nat.beq q.1.1 c) false)
    [((q.1,false),q.2),((q.1,true),q.2)] [((q.1,false),q.2)]

lemma mem_dots : ((a,t),s) ∈ dots G c K ↔ (a,s) ∈ places G ∧ (t = true → K = true ∧ a.1 = c) := by
  unfold dots
  rw [spread_eq,List.mem_flatMap]
  constructor
  · rintro ⟨⟨b,r⟩,m,h⟩
    cases K with
    | false =>
      cases List.mem_singleton.mp h
      exact ⟨m,fun h => by cases h⟩
    | true =>
      change _ ∈ cond (Nat.beq b.1 c) _ _ at h
      cases e : Nat.beq b.1 c with
      | false =>
        rw [e] at h
        cases List.mem_singleton.mp h
        exact ⟨m,fun h => by cases h⟩
      | true =>
        rw [e] at h
        rcases List.mem_cons.mp h with h|h
        · cases h; exact ⟨m,fun h => by cases h⟩
        · cases List.mem_singleton.mp h
          exact ⟨m,fun _ => ⟨rfl,beq_iff.mp e⟩⟩
  · rintro ⟨m,h⟩
    refine ⟨_,m,?_⟩
    cases t with
    | false =>
      cases K with
      | false => exact List.mem_singleton_self _
      | true =>
        change _ ∈ cond (Nat.beq a.1 c) _ _
        cases Nat.beq a.1 c
        · exact List.mem_singleton_self _
        · exact List.mem_cons_self ..
    | true =>
      obtain ⟨rfl,e⟩ := h rfl
      change _ ∈ cond (Nat.beq a.1 c) _ _
      rw [beq_iff.mpr e]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- Two dots are adjacent. -/
def nigh (G : Ctx) (a b : Dot) : Bool := cond (alike a.2 b.2) (crossing G a.1 b.1) false

lemma nigh_iff {a b : Dot} : nigh G a b = true ↔ crossing G a.1 b.1 = true ∧ a.2 = b.2 := by
  unfold nigh
  rw [cond_true_iff,alike_iff]
  exact and_comm

/-- The table with these pairs of dots as links. -/
def draft (G : Ctx) (L : List (Dot × Dot)) : Tab :=
  each (fun d => (⟨d.1.1.1,d.1.1.2,mask (nigh G d.1) L⟩,⟨d.2.1.1,d.2.1.2,mask (nigh G d.2) L⟩)) L

theorem draft_fits {l : List X.ι} (n : l.Nodup) (all : ∀ k, k ∈ l) {f : Token X.ι → Dot}
    (loc : ∀ u, ren σ (X.loc u) = (f u).1.loc)
    (adj : ∀ u v, X.C.Adj u v ↔ nigh G (f u) (f v) = true) :
    Fits σ X (draft G (l.map fun k => (f (k,false),f (k,true)))).table := by
  generalize hL : (l.map fun k => (f (k,false),f (k,true))) = L
  have len : (draft G L).length = l.length := by simp [draft,← hL]
  have at_ (k : Fin l.length) (b : Bool) (h : k.val < L.length) :
      pick (L[k.val]'h) b = f (l[k],b) := by
    subst hL
    simp only [List.getElem_map]
    cases b <;> rfl
  have row (k : Fin (draft G L).length) (b : Bool) : pick (draft G L)[k] b =
      ⟨(f (l[k.cast len],b)).1.1,(f (l[k.cast len],b)).1.2,mask (nigh G (f (l[k.cast len],b))) L⟩ := by
    rw [← at_ (k.cast len) b (show k.val < L.length by simpa [draft] using k.isLt)]
    change pick ((each _ L)[k.val]'k.isLt) b = _
    simp only [each_eq,List.getElem_map]
    cases b <;> rfl
  let e : Fin l.length ≃ X.ι :=
    Equiv.ofBijective _ ⟨select_injective n,fun q => List.mem_iff_get.mp (all q)⟩
  refine ⟨(finCongr len).trans e,fun u v => ?_,fun u => ?_⟩
  · refine (adj (l[u.1.cast len],u.2) (l[v.1.cast len],v.2)).trans
      (iff_of_eq (congrArg (· = true) ?_))
    change _ = bit (pick (draft G L)[u.1] u.2).near (pos v.1.val v.2)
    have h : v.1.val < L.length := by simpa [draft] using v.1.isLt
    rw [row]
    refine Eq.symm ((bit_mask (nigh G (f (l[u.1.cast len],u.2))) L ⟨v.1.val,h⟩ v.2).trans ?_)
    exact congrArg (nigh G _) (at_ (v.1.cast len) v.2 h)
  · refine (loc (l[u.1.cast len],u.2)).trans ?_
    change _ = (pick (draft G L)[u.1] u.2).loc
    rw [row]; rfl

/-! ## All ways to use the dots -/

def dot (a b : Dot) : Bool := cond (alike a.2 b.2) (equal a.1 b.1) false

lemma dot_self (a : Dot) : dot a a = true :=
  cond_true_iff.mpr ⟨alike_self _,equal_iff.mpr rfl⟩

/-- Every dot is used. -/
def full (D : List (Dot × Bool)) (L : List (Dot × Dot)) : Bool :=
  every (fun d => someOf (fun r => dot (pick r d.2) d.1) L) D

def fillsOf (D : List (Dot × Bool)) (n : ℕ) (P N : List (Dot × Bool)) : List (List (Dot × Dot)) :=
  cond (cond (Nat.ble (size P) n) (Nat.ble (size N) n) false)
    (sift (fun L => cond (Nat.beq (size L) n) (full D L) false)
      (packs (fun _ => 1) (spread P fun a => each (fun b => (a.1,b.1)) N) n)) []

/-- All ways to use every dot with n links, up to the order of the links. -/
def fills (D : List (Dot × Bool)) (n : ℕ) : List (List (Dot × Dot)) :=
  fillsOf D n (sift (fun d => alike d.2 false) D) (sift (fun d => alike d.2 true) D)

/-- There are at most as many dots of one sign as links. -/
lemma few_dots [Fintype κ] {f : Token κ → Dot} (nd : D.Nodup)
    (all : ∀ d ∈ D, ∃ k, f (k,d.2) = d.1) (s : Bool) :
    (D.filter fun d => alike d.2 s).length ≤ Fintype.card κ := by
  have pickk : ∀ d ∈ D.filter fun d => alike d.2 s, ∃ k, (f (k,s),s) = d := by
    intro d m
    obtain ⟨m,e⟩ := List.mem_filter.mp m
    obtain ⟨k,h⟩ := all d m
    have e : d.2 = s := alike_iff.mp e
    exact ⟨k,Prod.ext (e ▸ h) e.symm⟩
  calc (D.filter fun d => alike d.2 s).length
      = (D.filter fun d => alike d.2 s).toFinset.card :=
        (List.toFinset_card_of_nodup (nd.filter _)).symm
    _ ≤ (Finset.univ.image fun k => (f (k,s),s)).card := Finset.card_le_card fun d m => by
        obtain ⟨k,h⟩ := pickk d (List.mem_toFinset.mp m)
        exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,h⟩
    _ ≤ Fintype.card κ := Finset.card_image_le

theorem fills_spec [Fintype κ] {f : Token κ → Dot} (nd : D.Nodup) (mem : ∀ u, (f u,u.2) ∈ D)
    (all : ∀ d ∈ D, ∃ k, f (k,d.2) = d.1) : ∃ l : List κ, l.Nodup ∧ (∀ k, k ∈ l) ∧
      (l.map fun k => (f (k,false),f (k,true))) ∈ fills D (Fintype.card κ) := by
  let P := D.filter fun d => alike d.2 false
  let N := D.filter fun d => alike d.2 true
  have hp : (sift (fun d => alike d.2 false) D) = P := sift_eq _ _
  have hn : (sift (fun d => alike d.2 true) D) = N := sift_eq _ _
  obtain ⟨l,p,m⟩ := packs_spec (w:=fun _ : Dot × Dot => 1) (m:=Fintype.card κ)
    (L:=spread P fun a => each (fun b => (a.1,b.1)) N) (f:=fun k => (f (k,false),f (k,true)))
    (l:=Finset.univ.toList) (fun _ _ => one_pos) (fun k _ => by
      rw [spread_eq]
      refine List.mem_flatMap.mpr ⟨(f (k,false),false),
        List.mem_filter.mpr ⟨mem (k,false),rfl⟩,?_⟩
      rw [each_eq]
      exact List.mem_map.mpr ⟨(f (k,true),true),List.mem_filter.mpr ⟨mem (k,true),rfl⟩,rfl⟩)
    (by simp)
  have nd' : l.Nodup := p.nodup_iff.mpr (Finset.nodup_toList _)
  have mem' (k : κ) : k ∈ l := p.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ k))
  refine ⟨l,nd',mem',?_⟩
  unfold fills fillsOf
  have b₁ : Nat.ble (size P) (Fintype.card κ) = true := by
    rw [size_eq]; exact Nat.ble_eq_true_of_le (few_dots nd all false)
  have b₂ : Nat.ble (size N) (Fintype.card κ) = true := by
    rw [size_eq]; exact Nat.ble_eq_true_of_le (few_dots nd all true)
  rw [hp,hn,b₁,b₂]
  change _ ∈ sift _ _
  rw [sift_eq]
  refine List.mem_filter.mpr ⟨m,cond_true_iff.mpr ⟨?_,?_⟩⟩
  · rw [beq_iff,size_eq,List.length_map,p.length_eq,Finset.length_toList]; rfl
  · refine (every_eq _ _).mpr fun d i => (someOf_eq _ _).mpr ?_
    obtain ⟨k,h⟩ := all d i
    refine ⟨_,List.mem_map_of_mem (mem' k),?_⟩
    obtain ⟨d,b⟩ := d
    rw [← show f (k,b) = d from h]
    cases b <;> exact dot_self _

/-! ## Matchings -/

def subs (l : List α) : List (List α) := List.rec [[]] (fun a _ r => app (each (a :: ·) r) r) l

lemma subs_sub {l m : List α} (h : m ∈ subs l) : m.Sublist l := by
  induction l generalizing m with
  | nil => rw [List.mem_singleton.mp h]
  | cons a l ih =>
    change m ∈ app (each (a :: ·) (subs l)) (subs l) at h
    rw [app_eq,each_eq] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨n,k,rfl⟩ := List.mem_map.mp h
      exact (ih k).cons_cons a
    · exact (ih h).cons a

/-- The ends of some links. -/
def tips (S : List Row) : List (ℕ × End) :=
  spread S fun r => [(pos r.1 false,r.2.1),(pos r.1 true,r.2.2)]

/-- Every end is adjacent to exactly one of the others. -/
def matched (S : List (ℕ × End)) : Bool :=
  every (fun x => Nat.beq (size (sift (fun y => bit x.2.near y.1) S)) 1) S

/-- Some links induce a matching. -/
def clash (T : Tab) : Bool :=
  someOf (fun S => cond (Nat.beq (size S) 0) false (matched (tips S))) (subs (rows T 0))

lemma mem_tips {S : List (Fin T.length)} {x : ℕ × End} :
    x ∈ tips (S.map (row T)) ↔ ∃ u : Token (Fin T.length), u.1 ∈ S ∧ x = seat T u := by
  unfold tips
  rw [spread_eq,List.mem_flatMap]
  constructor
  · rintro ⟨r,m,h⟩
    obtain ⟨k,i,rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨(k,false),i,rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨(k,true),i,rfl⟩
  · rintro ⟨⟨k,b⟩,m,rfl⟩
    refine ⟨_,List.mem_map_of_mem m,?_⟩
    cases b
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

lemma seat_inj {u v : Token (Fin T.length)} (h : seat T u = seat T v) : u = v := by
  obtain ⟨a,b⟩ := pos_inj (congrArg Prod.fst h)
  exact Prod.ext (Fin.ext a) b

lemma cond_false_iff {a b : Bool} : cond a false b = true ↔ a = false ∧ b = true := by
  cases a <;> simp

/-- The table of a coupling has no matching. -/
theorem clash_spec (h : Fits σ X T.table) : clash T = false := by
  refine Bool.eq_false_iff.mpr fun c => ?_
  obtain ⟨S,m,k⟩ := (someOf_eq _ _).mp c
  have sub := subs_sub m
  rw [rows_eq] at sub
  obtain ⟨S,_,rfl⟩ := List.sublist_map_iff.mp sub
  obtain ⟨e,k⟩ := cond_false_iff.mp k
  have k := (every_eq _ _).mp k
  have ne : S ≠ [] := by
    rintro rfl
    exact beq_false.mp e rfl
  obtain ⟨f,adj,_⟩ := h
  have back (u : Token X.ι) : ((f (f.symm u.1),u.2) : Token X.ι) = u := by
    rw [f.apply_symm_apply]
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil S ne
  refine no_matching X.nice (U:={u | f.symm u.1 ∈ S}) ⟨(f q,false),?_⟩ (fun u m => m) ?_
  · change f.symm (f q) ∈ S
    rwa [f.symm_apply_apply]
  · intro u hu
    have one := k _ (mem_tips.mpr ⟨(f.symm u.1,u.2),hu,rfl⟩)
    rw [beq_iff,sift_eq,size_eq] at one
    obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp one
    obtain ⟨my,by_⟩ := List.mem_filter.mp (hy ▸ List.mem_singleton_self y :
      y ∈ List.filter _ (tips (S.map (row T))))
    obtain ⟨w,hw,rfl⟩ := mem_tips.mp my
    refine ⟨(f w.1,w.2),⟨?_,?_⟩,fun v ⟨hv,av⟩ => ?_⟩
    · change f.symm (f w.1) ∈ S
      rwa [f.symm_apply_apply]
    · have := (adj (f.symm u.1,u.2) w).mpr by_
      rwa [back] at this
    · have t : seat T (f.symm v.1,v.2) ∈ [seat T w] := by
        rw [← hy]
        refine List.mem_filter.mpr ⟨mem_tips.mpr ⟨_,hv,rfl⟩,?_⟩
        refine (adj (f.symm u.1,u.2) (f.symm v.1,v.2)).mp ?_
        rwa [back,back]
      have := seat_inj (List.mem_singleton.mp t)
      rw [← this]; exact (back v).symm

end PWS.LKStar.Hughes.Eval
