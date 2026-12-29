import ProofsWithoutSyntax.LKStarHughesNames
import ProofsWithoutSyntax.LKStarHughesInherit
import ProofsWithoutSyntax.LKStarHughesRounds

/-!
# The result of G8b for single copies

If both ports are single copies of the cut formula, G8b has exactly one result, and it can
be read off the coupling with the cut: keep all ends outside the cut with their edges, and
follow every link through the cut, leaf by leaf, to its other end.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image (Annals)
open Perm (Addr ASeq NetAt)
open Compound.Cell

variable {Γ Δ Ω Θ : ASeq} {i j c z : Addr} {A : Formula} {κ : Type}

/-! ## Tokens and rows -/

/-- The tokens of a coupling as the ends of a list of slots at the roots zs. -/
structure Reads (X : Linking Γ) (zs : List Addr) (l : Rows) (h : Token X.ι → Token ℕ) :
    Prop where
  inj : Function.Injective h
  link : ∀ u v, (h u).1 = (h v).1 ↔ u.1 = v.1
  loc : ∀ u z p, X.loc u = (z,p) ↔ ∃ x, (z,x) ∈ zs.zip l ∧ (h u,p) ∈ x.draw.vertices
  adj : ∀ u v, X.C.Adj u v ↔ ∃ x ∈ l, x.draw.Linked (h u) (h v)
  all : ∀ w ∈ Compound.ends l, ∃ u, h u = w

lemma zip_mem_right {α β : Type} {l : List α} {m : List β} (e : l.length = m.length) {b : β}
    (h : b ∈ m) : ∃ a, (a,b) ∈ l.zip m := by
  induction l generalizing m with
  | nil => cases m <;> [cases h; cases e]
  | cons a l ih =>
    cases m with
    | nil => cases h
    | cons b' m =>
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨a,List.mem_cons_self ..⟩
      · obtain ⟨a',k⟩ := ih (Nat.succ.inj e) h
        exact ⟨a',List.mem_cons_of_mem _ k⟩

theorem view_reads {X : Annals Γ} {zs : List Addr} {l : Rows} (w : View X zs l) :
    ∃ h, Reads (ofAnnals X) zs l h := by
  obtain ⟨f,N,d,k⟩ := w
  obtain ⟨e,k⟩ := picture_drawn k
  have len := FitsAt.length f
  have at_ {z x} (m : (z,x) ∈ zs.zip l) : N z = x.val := zip_map d.slots m
  have reach {z g} (m : Perm.E N z = some g) : ∃ x, (z,x) ∈ zs.zip l ∧ x.draw = g := by
    have n : z ∈ zs := by
      by_contra n
      unfold Perm.E at m
      rw [d.off z n] at m; cases m
    obtain ⟨x,h⟩ := zip_mem len n
    refine ⟨x,h,?_⟩
    unfold Perm.E at m
    rw [at_ h] at m
    cases x with
    | gap A => cases m
    | hit v => exact Option.some.inj m
  refine ⟨fun u => (e.symm u).val,fun u v h => e.symm.injective (Subtype.ext h),
    fun u v => ?_,fun u z p => ?_,fun u v => ?_,fun w m => ?_⟩
  · have := k.link (e.symm u) (e.symm v)
    rwa [e.apply_symm_apply,e.apply_symm_apply] at this
  · have := k.loc (e.symm u) z p
    rw [e.apply_symm_apply] at this
    rw [← this]
    constructor
    · rintro ⟨g,m,n⟩
      obtain ⟨x,h,rfl⟩ := reach m
      exact ⟨x,h,n⟩
    · rintro ⟨x,h,n⟩
      exact (record_at (at_ h)).mpr n
  · have := k.adj (e.symm u) (e.symm v)
    rw [e.apply_symm_apply,e.apply_symm_apply] at this
    rw [← this]
    constructor
    · rintro ⟨z,g,m,n⟩
      obtain ⟨x,h,rfl⟩ := reach m
      exact ⟨x,(List.of_mem_zip h).2,n⟩
    · rintro ⟨x,h,n⟩
      obtain ⟨z,h⟩ := zip_mem_right len h
      cases x with
      | gap A => exact (n.elim (Multiset.notMem_zero _) (Multiset.notMem_zero _)).elim
      | hit v =>
        refine ⟨z,_,?_,n⟩
        unfold Perm.E
        rw [at_ h]; rfl
  · obtain ⟨x,h,n⟩ := mem_ends.mp m
    obtain ⟨p,n⟩ := mem_support.mp n
    obtain ⟨z,h⟩ := zip_mem_right len h
    exact ⟨e ⟨w,used_of (at_ h) n⟩,by rw [e.symm_apply_apply]⟩

namespace Reads

variable {X : Linking Γ} {zs : List Addr} {x : Slot} {l : Rows} {h : Token X.ι → Token ℕ}

lemma port (r : Reads X (i :: zs) (x :: l) h) (n : (i :: zs).Nodup) {u : Token X.ι} {p : Path}
    (e : X.loc u = (i,p)) : (h u,p) ∈ x.draw.vertices := by
  obtain ⟨x',m,k⟩ := (r.loc u i p).mp e
  rcases List.mem_cons.mp m with m|m
  · cases m; exact k
  · exact ((List.nodup_cons.mp n).1 (List.of_mem_zip m).1).elim

lemma rest (r : Reads X (i :: zs) (x :: l) h) {u : Token X.ι} (e : (X.loc u).1 ≠ i) :
    ∃ x', ((X.loc u).1,x') ∈ zs.zip l ∧ (h u,(X.loc u).2) ∈ x'.draw.vertices := by
  obtain ⟨x',m,k⟩ := (r.loc u _ _).mp rfl
  rcases List.mem_cons.mp m with m|m
  · exact (e (congrArg Prod.fst m)).elim
  · exact ⟨x',m,k⟩

lemma mem (r : Reads X (i :: zs) (x :: l) h) {u : Token X.ι} (e : (X.loc u).1 ≠ i) :
    h u ∈ Compound.ends l := by
  obtain ⟨x',m,k⟩ := r.rest e
  exact mem_ends.mpr ⟨x',(List.of_mem_zip m).2,support_of k⟩

lemma apart (nd : (Compound.ends (x :: l)).Nodup) {w : Token ℕ} (a : w ∈ x.draw.support)
    (b : w ∈ Compound.ends l) : False := by
  rw [ends_cons] at nd
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2 a b

lemma off (r : Reads X (i :: zs) (x :: l) h) (n : (i :: zs).Nodup)
    (nd : (Compound.ends (x :: l)).Nodup) {u : Token X.ι} (m : h u ∈ Compound.ends l) :
    (X.loc u).1 ≠ i :=
  fun e => apart nd (support_of (r.port n (Prod.ext e rfl))) m

lemma edge (r : Reads X (i :: zs) (x :: l) h) (nd : (Compound.ends (x :: l)).Nodup)
    {u v : Token X.ι} (e : (X.loc u).1 ≠ i) :
    X.C.Adj u v ↔ ∃ x' ∈ l, x'.draw.Linked (h u) (h v) := by
  rw [r.adj]
  constructor
  · rintro ⟨x',m,k⟩
    rcases List.mem_cons.mp m with rfl|m
    · refine (apart nd (linked_ends ?_ k).1 (r.mem e)).elim
      cases x' with
      | gap A => exact fun {_ _} e => (Multiset.notMem_zero _ e).elim
      | hit v => exact extract_closed _ _
    · exact ⟨x',m,k⟩
  · rintro ⟨x',m,k⟩
    exact ⟨x',List.mem_cons_of_mem _ m,k⟩

end Reads

/-! ## The coupling without the cut -/

/-- Z has the ends of E outside the cut c with their edges. Links that meet at a leaf of
the cut have the same name ν, and the ends with the same name make a link of Z. -/
structure Joined (E : Linking Θ) (c : Addr) (Z : Linking Ω) (ν : E.ι → ℕ)
    (g : Token E.ι → Token Z.ι) : Prop where
  meet : ∀ {u v b p}, E.loc u = (c,b :: p) → E.loc v = (c,(!b) :: p) → ν u.1 = ν v.1
  loc : ∀ u, (E.loc u).1 ≠ c → Z.loc (g u) = E.loc u
  link : ∀ u v, (E.loc u).1 ≠ c → (E.loc v).1 ≠ c → ((g u).1 = (g v).1 ↔ ν u.1 = ν v.1)
  adj : ∀ u v, (E.loc u).1 ≠ c → (E.loc v).1 ≠ c → (Z.C.Adj (g u) (g v) ↔ E.C.Adj u v)
  inj : ∀ u v, (E.loc u).1 ≠ c → (E.loc v).1 ≠ c → g u = g v → u = v
  all : ∀ w, ∃ u, (E.loc u).1 ≠ c ∧ g u = w

lemma zip_tag {zs : List Addr} {l : Rows} {x : Slot} {α : ℕ → ℕ} (h : (z,x) ∈ zs.zip l) :
    (z,x.rename α) ∈ zs.zip (tag α l) := by
  unfold tag
  rw [List.zip_map_right]
  exact List.mem_map.mpr ⟨_,h,rfl⟩

lemma tag_ends {l : Rows} {α : ℕ → ℕ} {w : Token ℕ} :
    w ∈ Compound.ends (tag α l) ↔ ∃ u ∈ Compound.ends l, Prod.map α id u = w := by
  rw [ends_tag,Multiset.mem_map]

/-- Edges of a renamed list, if the new names are different on its ends. -/
lemma tag_linked {l : Rows} {α : ℕ → ℕ} (nd : (Compound.ends (tag α l)).Nodup) {u v : Token ℕ}
    (hu : u ∈ Compound.ends l) (hv : v ∈ Compound.ends l) :
    (∃ x ∈ tag α l, x.draw.Linked (Prod.map α id u) (Prod.map α id v)) ↔
      ∃ x ∈ l, x.draw.Linked u v := by
  have inj {a b} (ha : a ∈ Compound.ends l) (hb : b ∈ Compound.ends l)
      (e : Prod.map α id a = Prod.map α id b) : a = b := by
    rw [ends_tag] at nd
    exact Multiset.inj_on_of_nodup_map nd _ ha _ hb e
  have closed (x : Slot) : x.draw.Closed := by
    cases x with
    | gap A => exact fun {_ _} e => (Multiset.notMem_zero _ e).elim
    | hit v => exact extract_closed _ _
  constructor
  · rintro ⟨y,m,k⟩
    obtain ⟨x,m',rfl⟩ := List.mem_map.mp m
    clear m
    refine ⟨x,m',?_⟩
    rw [rename_draw] at k
    have go {a b : Token ℕ} (h : (Prod.map α id a,Prod.map α id b) ∈ (x.draw.rename α).edges)
        (ha : a ∈ Compound.ends l) (hb : b ∈ Compound.ends l) : (a,b) ∈ x.draw.edges := by
      obtain ⟨⟨a',b'⟩,n,e⟩ := Multiset.mem_map.mp h
      have s := closed x n
      have e₁ := inj (mem_ends.mpr ⟨x,m',s.1⟩) ha (congrArg Prod.fst e)
      have e₂ := inj (mem_ends.mpr ⟨x,m',s.2⟩) hb (congrArg Prod.snd e)
      have e₁ : a' = a := e₁
      have e₂ : b' = b := e₂
      subst e₁ e₂; exact n
    exact k.imp (fun h => go h hu hv) fun h => go h hv hu
  · rintro ⟨x,m,k⟩
    refine ⟨x.rename α,List.mem_map_of_mem m,?_⟩
    rw [rename_draw]
    exact k.imp (fun h => Multiset.mem_map.mpr ⟨_,h,rfl⟩) fun h => Multiset.mem_map.mpr ⟨_,h,rfl⟩

/-- For single copies every result of G8b is the coupling without the cut. -/
theorem large_joined {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}
    (f : Compound.Frame Γ Δ Ω i j A) (h : Clear Ω c) (hX : Single X i) (hY : Single Y j)
    (r : Large graphs i j X Y Z) :
    ∃ ν g, Joined ((ofAnnals X).encode (ofAnnals Y) f h) c (ofAnnals Z) ν g := by
  obtain ⟨zs,ws,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := r
  have tx := (f.tail e u.1).1
  have ty := (f.swap.tail d v.1).1
  have so := (graph_safe k (by rw [tx,ty]) s t).2.2
  rw [graph_forest] at k
  obtain ⟨α,β,rfl,rfl,mt⟩ := linear_names k (by rw [tx,ty]) (hX u e.1 s) (hY v d.1 t) s t
  obtain ⟨a,ha⟩ := view_reads u
  obtain ⟨b,hb⟩ := view_reads v
  obtain ⟨o,ho⟩ := view_reads w
  have lx : zs.length = l.length := Nat.succ.inj u.1.length
  have zip : (zs ++ ws).zip (tag α l ++ tag β m) = zs.zip (tag α l) ++ ws.zip (tag β m) :=
    List.zip_append (by simpa [tag] using lx)
  have nd := so.nd
  rw [ends_app] at nd
  obtain ⟨n₁,n₂,sep⟩ := Multiset.nodup_add.mp nd
  have sep {w} (h : w ∈ Compound.ends (tag α l)) (k : w ∈ Compound.ends (tag β m)) : False :=
    Multiset.disjoint_left.mp sep h k
  set E := (ofAnnals X).encode (ofAnnals Y) f h with hE
  have locL (n : Token (ofAnnals X).ι) :
      E.loc (.inl n.1,n.2) = plant i c false ((ofAnnals X).loc n) := rfl
  have locR (n : Token (ofAnnals Y).ι) :
      E.loc (.inr n.1,n.2) = plant j c true ((ofAnnals Y).loc n) := rfl
  have outL {n : Token (ofAnnals X).ι} (k : (E.loc (.inl n.1,n.2)).1 ≠ c) :
      ((ofAnnals X).loc n).1 ≠ i := fun g => k (by rw [locL]; simp [plant,g])
  have outR {n : Token (ofAnnals Y).ι} (k : (E.loc (.inr n.1,n.2)).1 ≠ c) :
      ((ofAnnals Y).loc n).1 ≠ j := fun g => k (by rw [locR]; simp [plant,g])
  have inL {n : Token (ofAnnals X).ι} (k : ((ofAnnals X).loc n).1 ≠ i) :
      E.loc (.inl n.1,n.2) = (ofAnnals X).loc n ∧ (E.loc (.inl n.1,n.2)).1 ≠ c := by
    rw [locL,plant_off k]
    exact ⟨rfl,(plant_first f h).off k ((ofAnnals X).leaf n).live⟩
  have inR {n : Token (ofAnnals Y).ι} (k : ((ofAnnals Y).loc n).1 ≠ j) :
      E.loc (.inr n.1,n.2) = (ofAnnals Y).loc n ∧ (E.loc (.inr n.1,n.2)).1 ≠ c := by
    rw [locR,plant_off k]
    exact ⟨rfl,(plant_second f h).off k ((ofAnnals Y).leaf n).live⟩
  let τ : Token E.ι → Token ℕ := fun n => match n with
    | (.inl n,r) => Prod.map α id (a (n,r))
    | (.inr n,r) => Prod.map β id (b (n,r))
  have memL {n r} (k : (E.loc (.inl n,r)).1 ≠ c) : τ (.inl n,r) ∈ Compound.ends (tag α l) :=
    tag_ends.mpr ⟨_,ha.mem (outL (n:=(n,r)) k),rfl⟩
  have memR {n r} (k : (E.loc (.inr n,r)).1 ≠ c) : τ (.inr n,r) ∈ Compound.ends (tag β m) :=
    tag_ends.mpr ⟨_,hb.mem (outR (n:=(n,r)) k),rfl⟩
  have key (n : Token E.ι) (k : (E.loc n).1 ≠ c) : ∃ w, o w = τ n := by
    refine ho.all _ ?_
    rw [ends_app,Multiset.mem_add]
    obtain ⟨n|n,r⟩ := n
    · exact .inl (memL k)
    · exact .inr (memR k)
  have : Nonempty (Token (ofAnnals Z).ι) := by
    obtain ⟨φ,_⟩ := ofAnnals_data Z
    exact ⟨φ.symm Z.isCograph.1.some⟩
  choose! g hg using key
  let ν : E.ι → ℕ := Sum.elim (fun n => α (a (n,false)).1) fun n => β (b (n,false)).1
  have name (n : Token E.ι) : (τ n).1 = ν n.1 := by
    obtain ⟨n|n,r⟩ := n
    · exact congrArg α ((ha.link (n,r) (n,false)).mpr rfl)
    · exact congrArg β ((hb.link (n,r) (n,false)).mpr rfl)
  have cross {n n' : _} {r r' : Bool} {s : Path} (e₁ : E.loc (.inl n,r) = (c,false :: s))
      (e₂ : E.loc (.inr n',r') = (c,true :: s)) : ν (.inl n) = ν (.inr n') := by
    have k₁ : (ofAnnals X).loc (n,r) = (i,s) := by
      by_cases k : ((ofAnnals X).loc (n,r)).1 = i
      · have := (locL (n,r)).symm.trans e₁
        simp only [plant,k,ite_true,Prod.mk.injEq,List.cons.injEq,true_and] at this
        exact Prod.ext k this
      · exact ((inL k).2 (congrArg Prod.fst e₁)).elim
    have k₂ : (ofAnnals Y).loc (n',r') = (j,s) := by
      by_cases k : ((ofAnnals Y).loc (n',r')).1 = j
      · have := (locR (n',r')).symm.trans e₂
        simp only [plant,k,ite_true,Prod.mk.injEq,List.cons.injEq,true_and] at this
        exact Prod.ext k this
      · exact ((inR k).2 (congrArg Prod.fst e₂)).elim
    have := mt (ha.port e.1 k₁) (hb.port d.1 k₂)
    exact (name (.inl n,r)).symm.trans (this.trans (name (.inr n',r')))
  have sideL {n r s b'} (e : E.loc (.inl n,r) = (c,b' :: s)) : b' = false := by
    by_cases k : ((ofAnnals X).loc (n,r)).1 = i
    · have := (locL (n,r)).symm.trans e
      simp only [plant,k,ite_true,Prod.mk.injEq,List.cons.injEq,true_and] at this
      exact this.1.symm
    · exact ((inL k).2 (congrArg Prod.fst e)).elim
  have sideR {n r s b'} (e : E.loc (.inr n,r) = (c,b' :: s)) : b' = true := by
    by_cases k : ((ofAnnals Y).loc (n,r)).1 = j
    · have := (locR (n,r)).symm.trans e
      simp only [plant,k,ite_true,Prod.mk.injEq,List.cons.injEq,true_and] at this
      exact this.1.symm
    · exact ((inR k).2 (congrArg Prod.fst e)).elim
  refine ⟨ν,g,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨n|n,r⟩ ⟨n'|n',r'⟩ b' s e₁ e₂
    · have := sideL e₁; have := sideL e₂; subst b'; cases this
    · obtain rfl := sideL e₁; exact cross e₁ e₂
    · obtain rfl := sideR e₁; exact (cross e₂ e₁).symm
    · have := sideR e₁; have := sideR e₂; subst b'; cases this
  · rintro ⟨n|n,r⟩ k
    · have k' := outL (n:=(n,r)) k
      rw [(inL k').1]
      refine (ho.loc _ _ _).mpr ?_
      obtain ⟨x',m',n'⟩ := ha.rest k'
      refine ⟨x'.rename α,by rw [zip]; exact List.mem_append_left _ (zip_tag m'),?_⟩
      rw [hg _ k]; exact draw_rename n'
    · have k' := outR (n:=(n,r)) k
      rw [(inR k').1]
      refine (ho.loc _ _ _).mpr ?_
      obtain ⟨x',m',n'⟩ := hb.rest k'
      refine ⟨x'.rename β,by rw [zip]; exact List.mem_append_right _ (zip_tag m'),?_⟩
      rw [hg _ k]; exact draw_rename n'
  · intro n n' k k'
    rw [← ho.link,hg _ k,hg _ k',name,name]
  · rintro ⟨n|n,r⟩ ⟨n'|n',r'⟩ k k'
    · rw [ho.adj,hg _ k,hg _ k']
      have h₁ := outL (n:=(n,r)) k
      have h₂ := outL (n:=(n',r')) k'
      refine Iff.trans ?_ (((tag_linked n₁ (ha.mem h₁) (ha.mem h₂)).trans
        (ha.edge s.nd h₁).symm))
      constructor
      · rintro ⟨x',m',c'⟩
        rcases List.mem_append.mp m' with m'|m'
        · exact ⟨x',m',c'⟩
        · refine (sep (memL k) (mem_ends.mpr ⟨x',m',(linked_ends ?_ c').1⟩)).elim
          cases x' with
          | gap A => exact fun {_ _} e => (Multiset.notMem_zero _ e).elim
          | hit v => exact extract_closed _ _
      · rintro ⟨x',m',c'⟩
        exact ⟨x',List.mem_append_left _ m',c'⟩
    · refine iff_of_false (fun h => ?_) fun h => outL (n:=(n,r)) k h.1
      rw [ho.adj,hg _ k,hg _ k'] at h
      obtain ⟨x',m',c'⟩ := h
      have cl : x'.draw.Closed := by
        cases x' with
        | gap A => exact fun {_ _} e => (Multiset.notMem_zero _ e).elim
        | hit v => exact extract_closed _ _
      rcases List.mem_append.mp m' with m'|m'
      · exact sep (mem_ends.mpr ⟨x',m',(linked_ends cl c').2⟩) (memR k')
      · exact sep (memL k) (mem_ends.mpr ⟨x',m',(linked_ends cl c').1⟩)
    · refine iff_of_false (fun h => ?_) fun h => outL (n:=(n',r')) k' h.1
      rw [ho.adj,hg _ k,hg _ k'] at h
      obtain ⟨x',m',c'⟩ := h
      have cl : x'.draw.Closed := by
        cases x' with
        | gap A => exact fun {_ _} e => (Multiset.notMem_zero _ e).elim
        | hit v => exact extract_closed _ _
      rcases List.mem_append.mp m' with m'|m'
      · exact sep (mem_ends.mpr ⟨x',m',(linked_ends cl c').1⟩) (memR k)
      · exact sep (memL k') (mem_ends.mpr ⟨x',m',(linked_ends cl c').2⟩)
    · rw [ho.adj,hg _ k,hg _ k']
      have h₁ := outR (n:=(n,r)) k
      have h₂ := outR (n:=(n',r')) k'
      refine Iff.trans ?_ (((tag_linked n₂ (hb.mem h₁) (hb.mem h₂)).trans
        (hb.edge t.nd h₁).symm))
      constructor
      · rintro ⟨x',m',c'⟩
        rcases List.mem_append.mp m' with m'|m'
        · refine (sep (mem_ends.mpr ⟨x',m',(linked_ends ?_ c').1⟩) (memR k)).elim
          cases x' with
          | gap A => exact fun {_ _} e => (Multiset.notMem_zero _ e).elim
          | hit v => exact extract_closed _ _
        · exact ⟨x',m',c'⟩
      · rintro ⟨x',m',c'⟩
        exact ⟨x',List.mem_append_right _ m',c'⟩
  · rintro ⟨n|n,r⟩ ⟨n'|n',r'⟩ k k' e
    · have e := (hg _ k).symm.trans ((congrArg o e).trans (hg _ k'))
      rw [ends_tag] at n₁
      have := ha.inj (Multiset.inj_on_of_nodup_map n₁ _ (ha.mem (outL (n:=(n,r)) k)) _
        (ha.mem (outL (n:=(n',r')) k')) e)
      cases this; rfl
    · exact (sep (memL k) (((hg _ k).symm.trans ((congrArg o e).trans (hg _ k'))) ▸ memR k')).elim
    · exact (sep (memL k') (((hg _ k').symm.trans ((congrArg o e.symm).trans (hg _ k))) ▸
        memR k)).elim
    · have e := (hg _ k).symm.trans ((congrArg o e).trans (hg _ k'))
      rw [ends_tag] at n₂
      have := hb.inj (Multiset.inj_on_of_nodup_map n₂ _ (hb.mem (outR (n:=(n,r)) k)) _
        (hb.mem (outR (n:=(n',r')) k')) e)
      cases this; rfl
  · intro w'
    obtain ⟨x',m',n'⟩ := (ho.loc w' _ _).mp rfl
    have m' := mem_ends.mpr ⟨x',(List.of_mem_zip m').2,support_of n'⟩
    rw [ends_app,Multiset.mem_add] at m'
    rcases m' with m'|m'
    · obtain ⟨n,h₁,h₂⟩ := tag_ends.mp m'
      obtain ⟨u',rfl⟩ := ha.all n (by rw [ends_cons]; exact Multiset.mem_add.mpr (.inr h₁))
      have k := (inL (ha.off e.1 s.nd h₁)).2
      exact ⟨(.inl u'.1,u'.2),k,ho.inj ((hg _ k).trans h₂)⟩
    · obtain ⟨n,h₁,h₂⟩ := tag_ends.mp m'
      obtain ⟨u',rfl⟩ := hb.all n (by rw [ends_cons]; exact Multiset.mem_add.mpr (.inr h₁))
      have k := (inR (hb.off d.1 t.nd h₁)).2
      exact ⟨(.inr u'.1,u'.2),k,ho.inj ((hg _ k).trans h₂)⟩

/-! ## Following a link through the cut -/

/-- The true end of k and the false end of l lie at the same leaf of the cut formula. -/
def Table.Next (T : Table κ) (c : Addr) (k l : κ) : Prop :=
  ∃ b p, T.loc (k,true) = (c,b :: p) ∧ T.loc (l,false) = (c,(!b) :: p)

/-- The links k with their false ends, and with the true ends of the links f k. -/
def Table.thread (T : Table κ) (f : κ → κ) : Table κ where
  loc := fun u => T.loc (cond u.2 (f u.1) u.1,u.2)
  adj := fun u v => T.adj (cond u.2 (f u.1) u.1,u.2) (cond v.2 (f v.1) v.1,v.2)

variable {E : Linking Θ} {Z Z' : Linking Ω} {T : Table κ} {ν : E.ι → ℕ}
  {g : Token E.ι → Token Z.ι}

/-- The table of the joined coupling. The links outside the cut are followed by f. -/
theorem Joined.shows (J : Joined E c Z ν g) (same : ∀ z, z ≠ c → Θ z = Ω z) {P : κ → Prop}
    (h : E.ShowsOn T P) (f : κ → κ)
    (ok : ∀ k, P k → (T.loc (k,false)).1 ≠ c → P (f k) ∧ (T.loc (f k,true)).1 ≠ c ∧
      Relation.ReflTransGen (fun k l => P k ∧ P l ∧ T.Next c k l) k (f k)) :
    Z.ShowsOn (T.thread f) fun k => P k ∧ (T.loc (k,false)).1 ≠ c := by
  obtain ⟨e,adj,loc⟩ := h
  have at_ {k} (m : P k) (b : Bool) : E.loc (e ⟨k,m⟩,b) = T.loc (k,b) := loc (⟨k,m⟩,b)
  have sign (u) (k : (E.loc u).1 ≠ c) : (g u).2 = u.2 := by
    obtain ⟨A,a,s⟩ := E.leaf u
    obtain ⟨B,b,t⟩ := Z.leaf (g u)
    rw [J.loc u k] at b t
    rw [same _ k,b] at a
    obtain rfl := Option.some.inj a
    have := spot_unique s t
    unfold litLabel at this
    revert this
    cases (g u).2 <;> cases u.2 <;> simp
  have run {k l} (r : Relation.ReflTransGen (fun k l => P k ∧ P l ∧ T.Next c k l) k l) (m : P k) :
      ∃ n : P l, ν (e ⟨k,m⟩) = ν (e ⟨l,n⟩) := by
    induction r with
    | refl => exact ⟨m,rfl⟩
    | tail _ s ih =>
      obtain ⟨n,ih⟩ := ih
      obtain ⟨_,n',b,p,x,y⟩ := s
      exact ⟨n',ih.trans (J.meet (u:=(e ⟨_,n⟩,true)) (v:=(e ⟨_,n'⟩,false))
        ((at_ n _).trans x) ((at_ n' _).trans y))⟩
  let κ' := {k // P k ∧ (T.loc (k,false)).1 ≠ c}
  let src (w : Token κ') : Token E.ι := cond w.2
    (e ⟨f w.1.val,(ok _ w.1.property.1 w.1.property.2).1⟩,true) (e ⟨w.1.val,w.1.property.1⟩,false)
  have out (w : Token κ') : (E.loc (src w)).1 ≠ c := by
    obtain ⟨⟨k,m,n⟩,_|_⟩ := w
    · exact fun h => n ((congrArg Prod.fst (at_ m false)).symm.trans h)
    · exact fun h => (ok k m n).2.1 ((congrArg Prod.fst (at_ (ok k m n).1 true)).symm.trans h)
  let φ (k : κ') : Z.ι := (g (src (k,false))).1
  have key (w : Token κ') : g (src w) = (φ w.1,w.2) := by
    refine Prod.ext ?_ ?_
    · obtain ⟨⟨k,m,n⟩,_|_⟩ := w
      · rfl
      · refine (J.link _ _ (out _) (out _)).mpr ?_
        obtain ⟨_,a⟩ := run (ok k m n).2.2 m
        exact a.symm
    · rw [sign _ (out w)]
      obtain ⟨k,_|_⟩ := w <;> rfl
  have bij : Function.Bijective φ := by
    constructor
    · intro k l h
      have h : (φ k,false) = (φ l,false) := congrArg (·,false) h
      have := J.inj _ _ (out (k,false)) (out (l,false))
        ((key (k,false)).trans (h.trans (key (l,false)).symm))
      have := e.injective (congrArg Prod.fst this)
      exact Subtype.ext (Subtype.mk.inj this)
    · intro r
      obtain ⟨⟨u,b⟩,k,h⟩ := J.all (r,false)
      obtain rfl : b = false := (sign _ k).symm.trans (congrArg Prod.snd h)
      obtain ⟨⟨k',m⟩,rfl⟩ := e.surjective u
      have n : (T.loc (k',false)).1 ≠ c := fun h => k ((congrArg Prod.fst (at_ m false)).trans h)
      exact ⟨⟨k',m,n⟩,congrArg Prod.fst h⟩
  refine ⟨Equiv.ofBijective φ bij,fun u v => ?_,fun u => ?_⟩
  · change Z.C.Adj (φ u.1,u.2) (φ v.1,v.2) ↔ _
    rw [← key u,← key v,J.adj _ _ (out u) (out v)]
    obtain ⟨⟨k,m,n⟩,_|_⟩ := u <;> obtain ⟨⟨k',m',n'⟩,_|_⟩ := v <;> exact adj (⟨_,_⟩,_) (⟨_,_⟩,_)
  · change Z.loc (φ u.1,u.2) = _
    rw [← key u,J.loc _ (out u)]
    obtain ⟨⟨k,m,n⟩,_|_⟩ := u <;> exact at_ _ _

end PWS.LKStar.Hughes
