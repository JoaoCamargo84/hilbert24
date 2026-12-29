import ProofsWithoutSyntax.LKStarMRestrict

noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar PWS.LKStar.Formula PWS.LKStar.Perm

variable {ι κ : Type}

open PWS.LKStar.Graph

variable {Γ Δ : ASeq} {N M : Drawing ι} {S : Set Addr} {K J : Set ι}
  {t p q : MPT} {x y z : Addr} {A B : Formula} {r : URule} {f : t.Wire → ι}
  {g k : Graph ι} {name : ι → ℕ}

/-- The two ingredients a context acts on before taking its greatest sub-coupling. -/
structure Trace (ι : Type) where
  net : Drawing ι
  dead : Set (Token ι)

def raw (p : MPT) (f : p.Wire → ι) : Trace ι := ⟨lax p f, forced p f⟩
def tidy (p : MPT) (f : p.Wire → ι) : Trace ι := ⟨sem p f, ∅⟩

namespace Trace
variable (X Y : Trace ι)

def cap (J : Set ι) : Trace ι := ⟨cut X.net J, {u | u ∈ X.dead ∧ u.1 ∈ J}⟩
def read (Γ : ASeq) := harvest Γ X.net X.dead
def un (r : URule) (x : Addr) : Trace ι := ⟨unOp r x (r.graph x X.net) X.net, X.dead⟩
def wk (x : Addr) : Trace ι := ⟨addRoot x empty X.net, X.dead⟩
def mark (x : Addr) : Trace ι := ⟨X.net, X.dead ∪ {u | u ∈ endsAt X.net x}⟩
def mix : Trace ι := ⟨mixOp X.net Y.net, X.dead ∪ Y.dead⟩
def pair (x : Addr) : Trace ι :=
  ⟨andOp x (andV (fork true) x X.net Y.net) X.net Y.net, X.dead ∪ Y.dead⟩

lemma cap_un (J : Set ι) : (X.un r x).cap J = (X.cap J).un r x := by
  refine congrArg (fun m => Trace.mk m _) ?_
  funext z
  simp only [cut,un,map_unOp,keep_un]
  rfl

lemma cap_wk (J : Set ι) : (X.wk x).cap J = (X.cap J).wk x := by
  simp only [cap,wk,Trace.mk.injEq,and_true]
  funext z
  by_cases n : z = x <;> simp [addRoot,cut,n]

lemma cap_mark (J : Set ι) : (X.mark x).cap J = (X.cap J).mark x := by
  simp only [cap,mark,Trace.mk.injEq,true_and]
  ext u
  cases e : X.net x <;> simp [endsAt,cut,e]; tauto

lemma cap_mix (J : Set ι) : (X.mix Y).cap J = (X.cap J).mix (Y.cap J) := by
  simp only [cap,mix,Trace.mk.injEq]
  constructor
  · funext z; simp only [cut,map_mixOp]; rfl
  ext u; simp

lemma cap_pair (J : Set ι) : (X.pair Y x).cap J = (X.cap J).pair (Y.cap J) x := by
  simp only [cap,pair,Trace.mk.injEq]
  constructor
  · funext z; simp only [cut,map_andOp,keep_and]; rfl
  ext u; simp

lemma eligible_cap : Eligible Γ (X.cap J).net (X.cap J).dead K ↔
    Eligible Γ X.net X.dead (J ∩ K) := by
  simp only [Eligible,cap,allowed_cut,Clear,Set.mem_ofPred_eq,Set.mem_inter_iff]
  grind

lemma read_cap (a : ∀ K, Eligible Γ X.net X.dead K → K ⊆ J) :
    (X.cap J).read Γ = X.read Γ := by
  change cut (cut X.net J) _ = cut X.net _
  rw [cut_twice]
  congr 1
  apply Set.Subset.antisymm
  · exact ((X.eligible_cap).mp (pool_valid _ _ _)).subset_pool
  have h := pool_valid Γ X.net X.dead
  have s := a _ h
  exact Set.subset_inter s ((X.eligible_cap.mpr (by rw [Set.inter_eq_right.mpr s]; exact h)).subset_pool)

end Trace

lemma raw_cap (h : MGood t) (hf : Function.Injective f) (s : Set.range f ⊆ J) :
    (raw t f).cap J = raw t f := by
  simp only [raw,Trace.cap,cut_self h hf s,Trace.mk.injEq,true_and]
  ext u
  exact ⟨And.left,fun m => ⟨m,s (forced_range h hf m)⟩⟩

def Trim (p : MPT) (f : p.Wire → ι) (X : Trace ι) : Prop :=
  ∃ J : Set ι, (Set.range f)ᶜ ⊆ J ∧ X = (raw p f).cap J ∧ (∀ K, Accept p f K → K ⊆ J)

lemma trim_tidy (h : MGood t) (hf : Function.Injective f) : Trim t f (tidy t f) := by
  let K := pool t.concl (lax t f) (forced t f)
  refine ⟨K ∪ (Set.range f)ᶜ,Set.subset_union_right,?_,fun _ v => v.subset_pool.trans
    Set.subset_union_left⟩
  have e := cut_range h hf (K := K) (J := K ∪ (Set.range f)ᶜ)
    (fun i => (or_iff_left (fun a => a ⟨i,rfl⟩)).symm)
  refine congrArg₂ Trace.mk e ?_
  ext u
  exact ⟨False.elim, fun ⟨m,a⟩ => a.elim (fun b => (pool_valid _ _ _).2 m b)
    (fun b => b (forced_range h hf m))⟩

lemma Trim.up {X : Trace ι} {i : p.Wire → ι} (h : Trim t f X)
    (B : Trace ι → Trace ι) (r : Set.range f ⊆ Set.range i)
    (a : ∀ K, Accept p i K → Accept t f K)
    (c : ∀ J, (Set.range f)ᶜ ⊆ J → ((raw p i).cap J) = B ((raw t f).cap J)) :
    Trim p i (B X) := by
  obtain ⟨J,s,rfl,d⟩ := h
  exact ⟨J,(Set.compl_subset_compl.mpr r).trans s,(c J s).symm,fun K v => d K (a K v)⟩

def Context.fill (p : MPT) (B : (p.Wire → ι) → Trace ι) :
    (C : Context) → ((C.plug p).Wire → ι) → Trace ι
  | .hole, f => B f
  | .wk x _ C, f => (C.fill p B f).wk x
  | .un r x C, f => (C.fill p B f).un r x
  | .mark x C, f => (C.fill p B f).mark x
  | .andL x C q, f => (C.fill p B (f ∘ Sum.inl)).pair (raw q (f ∘ Sum.inr)) x
  | .andR x q C, f => (raw q (f ∘ Sum.inl)).pair (C.fill p B (f ∘ Sum.inr)) x
  | .mixL C q, f => (C.fill p B (f ∘ Sum.inl)).mix (raw q (f ∘ Sum.inr))
  | .mixR q C, f => (raw q (f ∘ Sum.inl)).mix (C.fill p B (f ∘ Sum.inr))

variable {C : Context} {i : (C.plug p).Wire → ι}

theorem Context.fill_raw (C : Context) (p : MPT) (f : (C.plug p).Wire → ι) :
    C.fill p (raw p) f = raw (C.plug p) f := by
  induction C with
  | hole => rfl
  | wk x _ _ ih => exact congrArg (fun X => X.wk x) (ih f)
  | un r x _ ih => exact congrArg (fun X => X.un r x) (ih f)
  | mark x _ ih => exact congrArg (fun X => X.mark x) (ih f)
  | andL x _ q ih => exact congrArg (fun X => X.pair (raw q (f ∘ Sum.inr)) x) (ih (f ∘ Sum.inl))
  | andR x q _ ih => exact congrArg (fun X => (raw q (f ∘ Sum.inl)).pair X x) (ih (f ∘ Sum.inr))
  | mixL _ q ih => exact congrArg (fun X => X.mix (raw q (f ∘ Sum.inr))) (ih (f ∘ Sum.inl))
  | mixR q _ ih => exact congrArg (fun X => (raw q (f ∘ Sum.inl)).mix X) (ih (f ∘ Sum.inr))

lemma Context.fill_tidy (h : MGood (C.plug p)) (hi : Function.Injective i) :
    Trim (C.plug p) i (C.fill p (tidy p) i) := by
  induction C with
  | hole => exact trim_tidy h hi
  | wk x A C ih =>
    exact (ih h.wk hi).up (fun X => X.wk x) (Set.Subset.refl _)
      (fun _ v => ⟨(valid_wk h).mp v.1,v.2⟩) (fun J _ => Trace.cap_wk (raw (C.plug p) i) (x:=x) J)
  | mark x C ih =>
    exact (ih h.mark hi).up (fun X => X.mark x) (Set.Subset.refl _)
      (fun _ v => ⟨v.1,fun _ a => v.2 (.inl a)⟩) (fun J _ => Trace.cap_mark (raw (C.plug p) i) (x:=x) J)
  | un r x C ih =>
    exact (ih h.un hi).up (fun X => X.un r x) (Set.Subset.refl _)
      (fun _ v => ⟨valid_shrink ((valid_un h hi).mp v.1) (Set.empty_subset _),v.2⟩)
      (fun J _ => Trace.cap_un (raw (C.plug p) i) (x:=x) (r:=r) J)
  | andL x C q ih =>
    have hi' := hi.comp Sum.inl_injective
    refine (ih h.and.1 hi').up (fun X => X.pair (raw q (i ∘ Sum.inr)) x)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inl w,rfl⟩)
      (fun _ v => (accept_and h hi v).1) ?_
    intro J a
    have e := raw_cap h.and.2 (hi.comp Sum.inr_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Trace.cap_pair (raw (C.plug p) (i ∘ Sum.inl)) (raw q (i ∘ Sum.inr)) (x:=x) J).trans
      (congrArg (fun Y => ((raw (C.plug p) (i ∘ Sum.inl)).cap J).pair Y x) e)
  | andR x q C ih =>
    have hi' := hi.comp Sum.inr_injective
    refine (ih h.and.2 hi').up (fun X => (raw q (i ∘ Sum.inl)).pair X x)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inr w,rfl⟩)
      (fun _ v => (accept_and h hi v).2) ?_
    intro J a
    have e := raw_cap h.and.1 (hi.comp Sum.inl_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Trace.cap_pair (raw q (i ∘ Sum.inl)) (raw (C.plug p) (i ∘ Sum.inr)) (x:=x) J).trans
      (congrArg (fun Y => Y.pair ((raw (C.plug p) (i ∘ Sum.inr)).cap J) x) e)
  | mixL C q ih =>
    have hi' := hi.comp Sum.inl_injective
    refine (ih h.mix.1 hi').up (fun X => X.mix (raw q (i ∘ Sum.inr)))
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inl w,rfl⟩)
      (fun _ v => (accept_mix h v).1) ?_
    intro J a
    have e := raw_cap h.mix.2 (hi.comp Sum.inr_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Trace.cap_mix (raw (C.plug p) (i ∘ Sum.inl)) (raw q (i ∘ Sum.inr)) J).trans
      (congrArg (fun Y => ((raw (C.plug p) (i ∘ Sum.inl)).cap J).mix Y) e)
  | mixR q C ih =>
    have hi' := hi.comp Sum.inr_injective
    refine (ih h.mix.2 hi').up (fun X => (raw q (i ∘ Sum.inl)).mix X)
      (by rintro _ ⟨w,rfl⟩; exact ⟨.inr w,rfl⟩)
      (fun _ v => (accept_mix h v).2) ?_
    intro J a
    have e := raw_cap h.mix.1 (hi.comp Sum.inl_injective) (J:=J) (by
      rintro _ ⟨w,rfl⟩
      apply a
      rintro ⟨u,d⟩
      cases hi d)
    exact (Trace.cap_mix (raw q (i ∘ Sum.inl)) (raw (C.plug p) (i ∘ Sum.inr)) J).trans
      (congrArg (fun Y => Y.mix ((raw (C.plug p) (i ∘ Sum.inr)).cap J)) e)

/-- Lemma G‡. The outer hub sees only the marks of the context when its
hole has already been evaluated. -/
theorem lemmaG (h : MGood (C.plug p)) (hi : Function.Injective i) :
    sem (C.plug p) i = (C.fill p (tidy p) i).read (C.plug p).concl := by
  obtain ⟨J,_,e,a⟩ := Context.fill_tidy h hi
  rw [e]
  exact ((raw (C.plug p) i).read_cap a).symm
