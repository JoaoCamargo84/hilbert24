import ProofsWithoutSyntax.LKStarAgreementOrder

/-!
# Hughes's procedure on inputs outside the image

The test of G6 at the context roots is kept by every step, whatever happens at the pending
cuts. So a cut formula that fails the test does no harm. Couples that lift by themselves and
do not meet the cut stay in every result. So a failing part of the context can stay.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking Hughes.State
open Image (Annals JoinOK)
open Perm (Addr ASeq)

variable {Γ Δ Θ Ω : ASeq} {A B A₀ A₁ B₀ B₁ : Formula} {c d i j z : Addr} {x : ℕ} {s b : Bool}
  {X : Linking Γ}

/-! ## The test at a root of the context -/

lemma tight_free (h : Γ z = none) : TightAt X z := by
  intro u _ _ q
  obtain ⟨F,k,_⟩ := X.leaf u
  rw [q,h] at k; cases k

lemma reflect_at {S : Set Loc} {φ : Loc → Loc} {K : Set X.ι} {h : Carry Γ Δ S φ}
    {k : ∀ u, u.1 ∈ K → X.loc u ∈ S} (g : Reflects Γ S φ)
    (t : ∀ u : Token X.ι, u.1 ∈ K → (φ (X.loc u)).1 = z → TightAt X (X.loc u).1) :
    TightAt (X.carry K h k) z := by
  intro x y w q c d i r
  have mem (u : Token K) := k (u.1.val,u.2) u.1.property
  have lf (u : Token K) := X.leaf (u.1.val,u.2)
  exact t (x.1.val,x.2) x.1.property q rfl c d (g (mem x) (mem y) (mem w) (lf x) (lf y) (lf w) r.1
    ((X.carry K h k).hom c).1 i) ((h.adj (mem x) (mem y) (lf x) (lf y)).mp r)

lemma project_at (h : Γ c = some (conj A B)) (b : Bool) (n : z ≠ c) (t : TightAt X z) :
    TightAt (X.project h b) z := by
  refine carry_at (mirrors_strip h b) fun u _ e => ?_
  by_cases g : (X.loc u).1 = c
  · rw [strip,ite_eq_left g] at e
    exact (n e.symm).elim
  · rw [strip,ite_eq_right g] at e
    exact e ▸ t

lemma opened_at (f : Fresh Γ c) (h : Γ c = some (conj A B)) (b : Bool)
    (e : cond b B A = disj A₀ A₁) (n : z ≠ c) (n₀ : z ≠ 0 :: c) (n₁ : z ≠ 1 :: c)
    (t : TightAt X z) : TightAt (X.opened f h b e) z := by
  refine reflect_at (X:=X.project h b) (unpar_reflects f _ e) fun u _ q => ?_
  by_cases g : ((X.project h b).loc u).1 = c
  · obtain ⟨d,p,k,_⟩ := ((X.project h b).leaf u).at_disj
      ((update_self_eq _).trans (congrArg some e)) g
    rw [k,unpar_at] at q
    cases d
    · exact (n₀ q.symm).elim
    · exact (n₁ q.symm).elim
  · rw [unpar_off g] at q
    rw [q]; exact project_at h b n t

lemma conjoin_off {X : Linking Γ} {Y : Linking Θ} (f : Plant Γ Δ i c false A B)
    (g : Plant Θ Δ j c true A B) (n : z ≠ c) (t : TightAt X z) (t' : TightAt Y z) :
    TightAt (X.conjoin Y f g) z := by
  have back {Θ : ASeq} {Y : Linking Θ} {k : Addr} {d : Bool} {u : Token Y.ι}
      (e : (plant k c d (Y.loc u)).1 = z) : (Y.loc u).1 = z := by
    by_cases q : (Y.loc u).1 = k
    · rw [plant,ite_eq_left q] at e
      exact (n e.symm).elim
    · rwa [plant_off q] at e
  exact conjoin_at f g (fun u e => by rw [back e]; exact t) fun u e => by rw [back e]; exact t'

lemma graft_at {X : Linking Γ} {Y : Linking Δ} {K : Set X.ι} (t : TightAt X z)
    (t' : TightAt Y z) (h : Graft X Δ Ω K i j x s) : TightAt (X.graft Y h) z := by
  intro u v w q d e k r
  cases hw : origin Y K j w with
  | inl w' =>
    cases hu : origin Y K j u with
    | inr u' => exact (graft_adj_cross hw hu d.symm).elim
    | inl u' =>
    cases hv : origin Y K j v with
    | inr v' => exact (graft_adj_cross hw hv e).elim
    | inl v' =>
    rw [graft_loc_left hu] at q
    rw [graft_loc_left hu,graft_loc_left hv] at r
    rw [graft_loc_left hu,graft_loc_left hv,graft_loc_left hw] at k
    exact (graft_adj_left hu hv).mpr (t q ((graft_adj_left hu hw).mp d)
      ((graft_adj_left hw hv).mp e) k ((raw_congr (h.left u' (h.origin_left hu))).mp r))
  | inr w' =>
    obtain ⟨m,w'⟩ := w'
    cases hu : origin Y K j u with
    | inl u' => exact (graft_adj_cross hu hw d).elim
    | inr u' =>
    cases hv : origin Y K j v with
    | inl v' => exact (graft_adj_cross hv hw e.symm).elim
    | inr v' =>
    obtain ⟨m',u'⟩ := u'
    obtain ⟨m'',v'⟩ := v'
    rw [graft_loc_right hu] at q
    rw [graft_loc_right hu,graft_loc_right hv] at r
    rw [graft_loc_right hu,graft_loc_right hv,graft_loc_right hw] at k
    obtain ⟨rfl,d⟩ := (graft_adj_right hu hw).mp d
    obtain ⟨rfl,e⟩ := (graft_adj_right hw hv).mp e
    exact (graft_adj_right hu hv).mpr ⟨rfl,t' q d e k
      ((raw_congr (h.right (origin_right hu).1 (Y.leaf u').live)).mp r)⟩

/-- Every root that is not a pending cut passes the test. -/
def Around (s : State) : Prop := ∀ z ∉ s.cuts, TightAt s.X z

lemma split_self : split Γ c A B c = none := by simp [split]

theorem cut_around {s t : State} (h : Hughes.Cut s c t) (l : Around s) : Around t := by
  obtain ⟨Θ,K,Y⟩ := t
  intro z m
  have compound (cuts : K = insert (0 :: c) (insert (1 :: c) (s.cuts.erase c)))
      (n : z ≠ c) : z ≠ 0 :: c ∧ z ≠ 1 :: c ∧ TightAt s.X z := by
    change z ∉ K at m
    rw [cuts] at m
    simp only [Finset.mem_insert,Finset.mem_erase,not_or,not_and] at m
    exact ⟨m.1,m.2.1,l z (m.2.2 n)⟩
  by_cases n : z = c
  · subst n
    refine tight_free ?_
    cases h with
    | orAnd A B f h out | andOr A B f h out => exact out ▸ split_self
    | literal x b side h out => exact out ▸ by simp
  cases h with
  | orAnd A B f h out cuts iso =>
    cases out
    obtain ⟨n₀,n₁,t⟩ := compound cuts n
    have u (b : Bool) := project_at h b n t
    exact TightAt.iso iso (conjoin_off _ _ n₁ (conjoin_off _ _ n₀ (opened_at f h _ rfl n n₀ n₁ t)
      (project_at _ _ n (u true))) (project_at _ _ n (u true)))
  | andOr A B f h out cuts iso =>
    cases out
    obtain ⟨n₀,n₁,t⟩ := compound cuts n
    have u (b : Bool) := project_at h b n t
    exact TightAt.iso iso (conjoin_off _ _ n₁ (project_at _ _ n (u false)) (conjoin_off _ _ n₀
      (project_at _ _ n (u false)) (opened_at f h _ rfl n n₀ n₁ t)))
  | literal x b side h out cuts iso =>
    cases out
    have t : TightAt s.X z := l z fun k => m (by
      exact cuts ▸ Finset.mem_erase.mpr ⟨n,k⟩)
    refine TightAt.iso iso ?_
    cases side
    · exact graft_at (project_at h false n t) (project_at h true n t) (facing_first.graft _)
    · exact graft_at (project_at h true n t) (project_at h false n t) (facing_second.graft _)

theorem run_around {s t : State} (r : Run s t) (l : Around s) : Around t := by
  induction r with
  | refl => exact l
  | @tail u v _ h ih =>
    rcases h with ⟨_,_,h⟩|⟨out,cuts,i,_,iso⟩
    · exact cut_around h ih
    · obtain ⟨Θ,K,Y⟩ := v
      obtain ⟨Θ',K',Y'⟩ := u
      cases out; cases cuts
      exact fun z m => TightAt.iso iso ((ih z m).keep _)

/-- If the contexts of both inputs pass the test of G6, every result of Hughes's procedure
passes it. Nothing is asked of the cut formula. -/
theorem hughes_context {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}
    {Z : Annals Ω} (h : Eliminate f P Q Z) (p : ∀ z ≠ i, Passes P z)
    (q : ∀ z ≠ j, Passes Q z) : JoinOK Z := by
  obtain ⟨c,k,t,r,e,iso⟩ := h
  have good {Θ : ASeq} {R : Annals Θ} {z : Addr} (h : Passes R z) : TightAt (ofAnnals R) z := by
    cases m : Θ z with
    | none => exact tight_free m
    | some F => exact (passes_iff R m).mp h
  have start_ : Around (start f k (ofAnnals P) (ofAnnals Q)) := by
    intro z m
    have n : z ≠ c := fun h => m (Finset.mem_singleton.mpr h)
    have back {Θ : ASeq} {Y : Linking Θ} {k : Addr} {d : Bool} {u : Token Y.ι}
        (e : (plant k c d (Y.loc u)).1 = z) : (Y.loc u).1 = z ∧ z ≠ k := by
      by_cases q : (Y.loc u).1 = k
      · rw [plant,ite_eq_left q] at e
        exact (n e.symm).elim
      · rw [plant_off q] at e
        exact ⟨e,fun h => q (e.trans h)⟩
    refine conjoin_at (plant_first f k) (plant_second f k) (fun u e => ?_) fun u e => ?_
    · obtain ⟨a,b⟩ := back e
      rw [a]
      cases o : Γ z with
      | none => exact tight_free o
      | some F => exact (passes_iff P o).mp (p z b)
    · obtain ⟨a,b⟩ := back e
      rw [a]
      cases o : Δ z with
      | none => exact tight_free o
      | some F => exact (passes_iff Q o).mp (q z b)
  have all := run_around r start_
  obtain ⟨_,b,_⟩ := r.sound (start_ok k) (start_lax k P Q)
  have w : t.Γ = Ω := (State.rest_empty e.1).symm.trans (b.trans (start_rest k))
  refine (joinOK_iff_tight Z).mpr (iso.tight w.symm (tight_all.mpr fun z => all z ?_))
  rw [e.1]; exact Finset.notMem_empty _

/-! ## Couples away from the cut -/

variable {G : Linking Θ}

lemma guest_project (h : Γ c = some (conj A B)) (b : Bool) (o : Away G c) (g : Sub G X) :
    Sub G (X.project h b) :=
  Sub.still g (fun j k s n => by obtain ⟨u,e⟩ := k s; exact o u (e ▸ n.1))
    fun u => strip_off (o u)

lemma guest_opened (f : Fresh Γ c) (h : Γ c = some (conj A B)) (b : Bool)
    (e : cond b B A = disj A₀ A₁) (o : Away G c) (g : Sub G X) : Sub G (X.opened f h b e) :=
  Sub.still (guest_project h b o g) (fun _ _ => trivial) fun u => unpar_off (o u)

lemma guest_left {X : Linking Γ} {Y : Linking Ω} (f : Plant Γ Δ i c false A B)
    (h : Plant Ω Δ j c true A B) (o : Away G i) (g : Sub G X) : Sub G (X.conjoin Y f h) := by
  obtain ⟨e,x,a,b⟩ := g
  refine ⟨Sum.inl ∘ e,Sum.inl_injective.comp x,a,fun u => ?_⟩
  exact (congrArg (plant i c false) (b u)).trans (plant_off (o u))

lemma guest_graft {X : Linking Γ} {Y : Linking Δ} {K : Set X.ι} (h : Graft X Δ Ω K i j x s)
    (o : Away G i) (g : Sub G X) : Sub G (X.graft Y h) := by
  obtain ⟨e,y,a,b⟩ := g
  refine ⟨fun k => .inl ⟨e k,fun m => o (k,s) (by rw [← b]; exact h.hits _ m)⟩,
    fun _ _ q => y (congrArg Subtype.val (Sum.inl_injective q)),a,b⟩

/-- G lies in the state, over its context. -/
def Guest (G : Linking Ω) (s : State) : Prop := Sub G s.X ∧ s.rest = Ω

lemma Guest.clear {G : Linking Ω} {s : State} (g : Guest G s) (u : Token G.ι) :
    (G.loc u).1 ∉ s.cuts ∧ s.Γ (G.loc u).1 = Ω (G.loc u).1 := by
  have n := (G.leaf u).live
  have e := congrFun g.2 (G.loc u).1
  unfold State.rest at e
  split at e
  · exact (n e.symm).elim
  · rename_i m
    exact ⟨m,e⟩

theorem step_guest {G : Linking Ω} {s t : State} (l : G.Lifts Set.univ) (h : Step s t)
    (o : s.Ok) (lax : s.X.Lax) (g : Guest G s) : Guest G t := by
  have w := (Run.sound (Relation.ReflTransGen.single h) o lax).2.1
  refine ⟨?_,w.trans g.2⟩
  obtain ⟨Θ,K,Y⟩ := t
  rcases h with ⟨c,m,h⟩|⟨out,cuts,i,f,iso⟩
  · have o₀ : Away G c := fun u e => (g.clear u).1 (e ▸ m)
    have live (u) : s.Γ (G.loc u).1 ≠ none := by
      rw [(g.clear u).2]; exact (G.leaf u).live
    cases h with
    | orAnd A B f h out cuts iso =>
      cases out
      exact (guest_left _ _ (fun u => (f.off (live u)).2) (guest_left _ _
        (fun u => (f.off (live u)).1) (guest_opened f h _ rfl o₀ g.1))).trans (Sub.of_iso iso)
    | andOr A B f h out cuts iso =>
      cases out
      exact (guest_left _ _ o₀ (guest_project _ _ o₀ (guest_project h _ o₀ g.1))).trans
        (Sub.of_iso iso)
    | literal x b side h out cuts iso =>
      cases out
      refine Sub.trans ?_ (Sub.of_iso iso)
      cases side
      · exact guest_graft (facing_first.graft _) o₀ (guest_project h _ o₀ g.1)
      · exact guest_graft (facing_second.graft _) o₀ (guest_project h _ o₀ g.1)
  · cases out
    refine Sub.trans ?_ (Sub.of_iso iso)
    have clear := g.clear
    obtain ⟨⟨e,x,a,b⟩,_⟩ := g
    refine ⟨fun k => ⟨e k,fun q => ?_⟩,fun _ _ q => x (congrArg Subtype.val q),a,b⟩
    obtain ⟨d,y,r,no⟩ := f
    cases q
    rw [b (k,d)] at r
    obtain ⟨v,_,p,q⟩ := l (u:=(k,d)) trivial ((raw_congr (clear (k,d)).2.symm).mpr r)
    refine q ((raw_congr (clear v).2.symm).mpr ?_)
    rw [← b v]
    exact no _ trivial ((a (k,d) v).mp p)

/-- Couples of the first input that lift by themselves and do not meet the cut are in every
result of Hughes's procedure. -/
theorem guest_stays {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}
    {Z : Annals Ω} (h : Eliminate f P Q Z) {G : Linking Ω} (l : G.Lifts Set.univ)
    (o : Away G i) (g : Sub G (ofAnnals P)) : Sub G (ofAnnals Z) := by
  obtain ⟨c,k,t,r,_,iso⟩ := h
  have first : Guest G (start f k (ofAnnals P) (ofAnnals Q)) :=
    ⟨guest_left (plant_first f k) (plant_second f k) o g,start_rest k⟩
  have all : Guest G t := by
    clear iso
    rename_i final
    clear final
    induction r with
    | refl => exact first
    | tail r' h ih =>
      obtain ⟨a,_,b⟩ := Run.sound r' (start_ok k) (start_lax k P Q)
      exact step_guest l h a b ih
  exact all.1.trans (Sub.of_iso iso)

/-- If such a part of the context fails the test, every result fails it. -/
theorem hughes_fails {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ}
    {Z : Annals Ω} (h : Eliminate f P Q Z) {G : Linking Ω} (l : G.Lifts Set.univ)
    (o : Away G i) (g : Sub G (ofAnnals P)) (n : ¬ TightAt G z) : ¬ JoinOK Z :=
  fun k => n ((guest_stays h l o g).tight (tight_all.mp ((joinOK_iff_tight Z).mp k) z))

/-! ## An example -/

namespace Pairs

open Compound (Frame Target)
open Hughes.Every Hughes.Figure

def beyond : ASeq :=
  fun z => if z = [3] then none else if z = [6] then some (form [3]).dual.dual else double z

lemma beyond_frame : Frame double (mirror (form [3])) beyond [3] [5] (form [3]) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · intro z n k
    have : z ≠ [6] := by
      rintro rfl
      rcases double_live k with e|e|e|e <;> cases e
    simp [beyond,n,this]
  · intro z n k
    rcases axOp_live k with rfl|rfl
    · exact (n rfl).elim
    · rfl
  · intro z _ k n l
    rcases axOp_live l with rfl|rfl
    · exact n rfl
    · rcases double_live k with e|e|e|e <;> cases e
  · intro z k
    by_cases e : z = [3]
    · exact (k (ite_eq_left e)).elim
    by_cases s : z = [6]
    · subst s
      exact .inr ⟨by decide,by simp [mirror,Perm.axOp]⟩
    · exact .inl ⟨e,by simpa [beyond,e,s] using k⟩

lemma at_beyond : ∀ u, beyond ((half false).loc u).1 = some (form ((half false).loc u).1) := by
  decide +kernel

/-- The copy that does not meet the cut. -/
def guest : Linking beyond := Table.linking (fits_half false) at_beyond

lemma guest_sub : Sub guest (ofAnnals beside) :=
  Sub.trans (Y:=(side false).mix (side true))
    ⟨Sum.inl,Sum.inl_injective,fun _ _ => Iff.rfl,fun _ => rfl⟩
    (Sub.of_iso (ofAnnals_proof _ _ both_lift).symm)

lemma guest_away : Away guest [3] := side_away false

lemma guest_lifts : guest.Lifts Set.univ := by
  intro u m y r
  have e : beyond (guest.loc u).1 = double (guest.loc u).1 :=
    (at_beyond u).trans (at_double false u).symm
  obtain ⟨v,k,p,q⟩ := side_lifts false (u:=u) m ((raw_congr e).mp r)
  exact ⟨v,k,p,fun h => q ((raw_congr ((at_beyond v).trans (at_double false v).symm)).mp h)⟩

lemma guest_fails : ¬ TightAt guest [2] := fun t => side_fails false fun _ _ _ q a b i r =>
  t q a b i ((raw_congr ((at_beyond _).trans (at_double false _).symm)).mpr r)

/-- The two copies cut at the fourth root with an identity. Every result of Hughes's procedure
fails the test of G6 at the third root. -/
theorem hughes_keeps_failure : (∀ Z, Eliminate beyond_frame beside (identity (form [3])) Z →
    ¬ JoinOK Z) ∧ ∃ Z, Eliminate beyond_frame beside (identity (form [3])) Z :=
  ⟨fun _ h => hughes_fails h guest_lifts guest_away guest_sub guest_fails,
    eliminate_total beyond_frame (beyond_frame.finite double_target (mirror_target _)) _ _⟩

end Pairs

end PWS.LKStar.Mend
