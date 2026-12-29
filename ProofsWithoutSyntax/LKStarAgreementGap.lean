import ProofsWithoutSyntax.LKStarAgreementBridge
import ProofsWithoutSyntax.LKStarAgreementOnce

/-!
# Between the two conditions

Two Mix-free proofs that use every leaf of the cut formula once and every leaf of the context
at most once. They have no bridge and still they are not clean: two links to the two halves of
a conjunction meet only at another part of the cut formula. So the condition of
`contact_unbridged` is weaker than the one of `clean_agrees`.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals strongProof)
open Linking State Eval

/-- The connective at which the paths part is a conjunction. -/
def parting : Formula → Path → Path → Bool
  | conj A B, a :: p, b :: q => if a = b then parting (cond a B A) p q else true
  | disj A B, a :: p, b :: q => if a = b then parting (cond a B A) p q else false
  | _, _, _ => false

lemma forks_parting {F : Formula} {w p q : Path} {x y : Bool} (h : Forks F w) (n : x ≠ y) :
    parting F (w ++ x :: p) (w ++ y :: q) = true := by
  induction w generalizing F with
  | nil =>
    cases F with
    | conj A B => simp [parting,n]
    | lit | disj => simp [Forks] at h
  | cons b w ih =>
    cases F with
    | lit => simp [Forks] at h
    | conj A B | disj A B => simp only [List.cons_append,parting,ite_true]; exact ih h

section Labels

variable {S : State} {c : Addr} {F : Formula} {κ : Type} [Fintype κ] {T : Table κ}

omit [Fintype κ] in
/-- Labels that agree along every path and differ at the two halves exclude a bridge. -/
lemma unbridged (one : S.cuts = {c}) (sh : S.X.Shows T) (root : S.Γ c = some F) (lab : κ → ℕ)
    (step : ∀ u v, (T.loc u).1 ≠ c → T.adj u v = true → lab u.1 = lab v.1)
    (split : ∀ u v, lab u.1 = lab v.1 → (T.loc u).1 = c → (T.loc v).1 = c →
      (T.loc (mate u)).1 ≠ c → (T.loc (mate v)).1 ≠ c →
        parting F (T.loc u).2 (T.loc v).2 = false) : ¬ Bridged S c := by
  obtain ⟨e,adj,loc⟩ := sh
  have at_ (u : Token S.X.ι) : S.X.loc u = T.loc (e.symm u.1,u.2) := by
    rw [← loc,e.apply_symm_apply]
  have out {u : Token S.X.ι} : S.Out u ↔ (T.loc (e.symm u.1,u.2)).1 ≠ c := by
    unfold State.Out; rw [one,at_]; exact not_congr Finset.mem_singleton
  rintro ⟨s,w,a,b,⟨G,k,fk⟩,path,oa,ob,⟨p,la⟩,q,lb⟩
  cases Option.some.inj (k.symm.trans root)
  have same : lab (e.symm a.1) = lab (e.symm b.1) := by
    clear la lb oa ob
    induction path with
    | rel u v h =>
      obtain ⟨n,h|⟨rfl,_⟩⟩ := h
      · refine step (e.symm u.1,u.2) (e.symm v.1,v.2) (out.mp n) ((adj _ _).mp ?_)
        simpa only [e.apply_symm_apply] using h
      · rfl
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  rw [at_] at la lb
  have back (u : Token S.X.ι) : mate (e.symm (mate u).1,(mate u).2) = (e.symm u.1,u.2) :=
    Prod.ext rfl (Bool.not_not _)
  have := split (e.symm (mate a).1,(mate a).2) (e.symm (mate b).1,(mate b).2) same
    (congrArg Prod.fst la) (congrArg Prod.fst lb) (by rw [back]; exact out.mp oa)
    (by rw [back]; exact out.mp ob)
  rw [la,lb] at this
  exact Bool.false_ne_true (this.symm.trans (forks_parting (w:=s :: w) fk (by decide)))

omit [Fintype κ] in
lemma sparse_of (one : S.cuts = {c}) (sh : S.X.Shows T)
    (h : ∀ u v, (T.loc u).1 ≠ c → T.loc u = T.loc v → u = v) : Sparse S := by
  obtain ⟨e,adj,loc⟩ := sh
  have at_ (u : Token S.X.ι) : S.X.loc u = T.loc (e.symm u.1,u.2) := by
    rw [← loc,e.apply_symm_apply]
  intro u v a _ k
  have a : (S.X.loc u).1 ≠ c := by
    unfold State.Out at a; rw [one] at a; exact fun x => a (Finset.mem_singleton.mpr x)
  rw [at_] at a
  rw [at_,at_] at k
  have := h _ _ a k
  exact Prod.ext (e.symm.injective (congrArg Prod.fst this)) (congrArg Prod.snd this :)

end Labels

/-! ## The example -/

namespace Gap

open Sample (p n ax par tens)

/-- The cut formula is (p ∨ p̄) ∧ (p̄ ∧ p). The first context is p ∧ (p ∨ p̄), p̄ and the second one
is empty. -/
def cut : Trial := ⟨conj (disj p n) (conj n p),
  tens [0] (par [0,0] (ax [0,0,0] [1,0,0])) (tens [1,0] (tens [2] (ax [0,2] [0,1,0])
    (par [1,2] (ax [0,1,2] [1,1,2]))) (ax [1,1,0] [3])),
  par [1] (par [1,1] (tens [0,1] (ax [0,1,1] [0,0,1]) (ax [1,0,1] [1,1,1])))⟩

def J : Tab := join 128 1 2 (table cut.x) (table cut.y)

/-- The code of the root, and the path. -/
def rt (u : Token (Fin J.length)) : ℕ := (pick J[u.1] u.2).root
def pth (u : Token (Fin J.length)) : Path := (pick J[u.1] u.2).path

lemma loc_eq (u) : J.table.loc u = (dec (rt u),pth u) := rfl

lemma dec_cut : dec 128 = [7] := dec_code [7]

lemma at_cut {u} : (J.table.loc u).1 = [7] ↔ rt u = 128 := by
  rw [loc_eq,← dec_cut]; exact dec_inj

/-- 1 for the link with an end at the root [3], and 0 for the others. -/
def label (k : Fin J.length) : ℕ := if rt (k,false) = 8 ∨ rt (k,true) = 8 then 1 else 0

lemma ready : (setting cut).isSome = true := by decide +kernel

lemma simple : simply cut = true := by decide +kernel

lemma label_step : ∀ u v : Token (Fin J.length), (J.table.loc u).1 ≠ [7] →
    J.table.adj u v = true → label u.1 = label v.1 := by
  have : ∀ u v, rt u ≠ 128 → J.table.adj u v = true → label u.1 = label v.1 := by decide +kernel
  exact fun u v a => this u v (mt at_cut.mpr a)

lemma label_split : ∀ u v : Token (Fin J.length), label u.1 = label v.1 →
    (J.table.loc u).1 = [7] → (J.table.loc v).1 = [7] → (J.table.loc (mate u)).1 ≠ [7] →
      (J.table.loc (mate v)).1 ≠ [7] → parting (conj cut.A cut.A.dual) (J.table.loc u).2
        (J.table.loc v).2 = false := by
  have : ∀ u v, label u.1 = label v.1 → rt u = 128 → rt v = 128 → rt (mate u) ≠ 128 →
      rt (mate v) ≠ 128 → parting (conj cut.A cut.A.dual) (pth u) (pth v) = false := by
    decide +kernel
  exact fun u v a b c d e => this u v a (at_cut.mp b) (at_cut.mp c) (mt at_cut.mpr d)
    (mt at_cut.mpr e)

lemma once_each : ∀ u v : Token (Fin J.length), (J.table.loc u).1 ≠ [7] →
    J.table.loc u = J.table.loc v → u = v := by
  have : ∀ u v, rt u ≠ 128 → rt u = rt v → pth u = pth v → u = v := by decide +kernel
  exact fun u v a e => this u v (mt at_cut.mpr a) (dec_inj.mp (congrArg Prod.fst e))
    (congrArg Prod.snd e)

lemma meeting : ∃ u v : Token (Fin J.length), J.table.loc u = ([7],[true,false,false]) ∧
    J.table.loc v = ([7],[true,false,true]) ∧ J.table.loc (mate u) = ([7],[true,true,false]) ∧
      J.table.loc (mate v) = ([7],[true,true,true]) := by
  have : ∃ u v, (rt u = 128 ∧ pth u = [true,false,false]) ∧ (rt v = 128 ∧
      pth v = [true,false,true]) ∧ (rt (mate u) = 128 ∧ pth (mate u) = [true,true,false]) ∧
        rt (mate v) = 128 ∧ pth (mate v) = [true,true,true] := by decide +kernel
  have go {u q} (h : rt u = 128 ∧ pth u = q) : J.table.loc u = ([7],q) :=
    Prod.ext (at_cut.mpr h.1) h.2
  obtain ⟨u,v,a,b,c,d⟩ := this
  exact ⟨u,v,go a,go b,go c,go d⟩

/-- No bridge, but not clean. -/
theorem separates : ∃ (k : cut.Cut) (h : Clear cut.rest [7]),
    OnceEach (strongProof k.left) (strongProof k.right) [0] [1] cut.A ∧
      Sparse (start k.frame h (ofAnnals (strongProof k.left)) (ofAnnals (strongProof k.right))) ∧
        ¬ Bridged (start k.frame h (ofAnnals (strongProof k.left))
          (ofAnnals (strongProof k.right))) [7] ∧
            ¬ Clean k.frame (strongProof k.left) (strongProof k.right) := by
  obtain ⟨⟨G,H⟩,e⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨k,s,bx,by_⟩ := setting_spec e
  have d₁ : dec 1 = [0] := dec_code [0]
  have d₂ : dec 2 = [1] := dec_code [1]
  have d₇ : dec 128 = [7] := dec_code [7]
  have h : Clear cut.rest [7] := by
    obtain ⟨_,_,a,b,_⟩ := s.parts
    have := flat_clear (n:=7) a b
    rw [dec_code] at this
    rw [s.rest]; exact this
  have a := strong_shows k.left bx
  have b := strong_shows k.right by_
  have sh : (start k.frame h (ofAnnals (strongProof k.left)) (ofAnnals (strongProof k.right))).X.Shows
      J.table := by
    have := (a.encode b k.frame h).like (by
      have := same_join (c:=128) (i:=1) (j:=2) (T:=table cut.x) (S:=table cut.y)
      rw [d₁,d₂,d₇] at this
      exact this)
    exact this
  have root : (start k.frame h (ofAnnals (strongProof k.left)) (ofAnnals (strongProof k.right))).Γ
      [7] = some (conj cut.A cut.A.dual) :=
    cut_at (Ω:=cut.rest) (c:=[7]) (A:=cut.A)
  refine ⟨k,h,?_,sparse_of rfl sh once_each,unbridged rfl sh root label label_step label_split,
    fun cl => ?_⟩
  · have x := lone_iff (c:=1) (A:=cut.A) a (by rw [d₁]; exact k.frame.first)
    have y := lone_iff (c:=2) (A:=cut.A.dual) b (by rw [d₂]; exact k.frame.second)
    rw [d₁] at x
    rw [d₂] at y
    obtain ⟨p,q⟩ := cond_true_iff.mp simple
    exact ⟨x.mp p,y.mp q⟩
  · obtain ⟨u,v,hu,hv,mu,mv⟩ := meeting
    obtain ⟨e,adj,loc⟩ := sh
    have := cl [7] h [false] (u:=(e u.1,u.2)) (v:=(e v.1,v.2)) (s:=true) (t:=true) (p:=[false])
      (q:=[true]) ((loc u).trans hu) ((loc v).trans hv) (.rel _ _ (.port
        (S:=start k.frame h (ofAnnals (strongProof k.left)) (ofAnnals (strongProof k.right)))
        (u:=(e u.1,!u.2)) (v:=(e v.1,!v.2)) ((loc (mate u)).trans mu) ((loc (mate v)).trans mv)
          ⟨rfl,.inl (by decide)⟩))
    refine (this.2 rfl rfl).elim (by decide) fun n => n ?_
    rw [(loc u).trans hu,(loc v).trans hv]
    refine (raw_at (l:=([7],[true,false,false])) root).mpr ⟨rfl,?_⟩
    exact ⟨⟨_,rfl⟩,_,rfl⟩

end Gap

end PWS.LKStar.Hughes
