import ProofsWithoutSyntax.LKStarMFContext

/-! # Simulation of an arbitrary finite marked path

A finite bound is obtained from a particular equivalence witness.
It is not a condition on the calculus or on the endpoints.
-/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Weak.Marked

open PWS.LKStar.Formula PWS.LKStar.Perm PWS.LKStar.MixFree

variable {Γ : ASeq} {p q t u v : MPT} {x y z : Addr} {A B D E : Formula} {r : URule}

variable {n m : ℕ} {l k j : List Addr}

def Continue (A B : Formula) (p q : MPT) (n : ℕ) : Prop :=
  ∀ {l u j}, Code A B p l u → Safe p.concl (j++l) → n ≤ (j++l).length →
    ∃ k v r, Code A B q k v ∧ (j++l).Perm (r++k) ∧ Walk (pad A B j u) (pad A B r v)

lemma Runs.continue (a : Runs A B p q) (h : MGood p) : Continue A B p q (mMixes p + 1) := by
  intro l u j c s n
  cases j with
  | nil => simp [c.length] at n
  | cons z j =>
    have sf : Safe p.concl (z::(j++l)) := s
    obtain ⟨k,v,b,d⟩ := a c sf.zright
    cases d with
    | same e r =>
      exact ⟨_,_,_,b,e.append_left (z::j),r.pad _ _ _⟩
    | take e r =>
      have w : MGood (pad A B (z::j) u) :=
        (c.interpret (s.right.good h A B)).pad A B (z::j) |>.good
          (by rw [← pad_append]; exact s.good h A B)
      have t : (z::j).Perm (j++[z]) := by slot_perm
      have g := perm_pad t w
      rw [pad_append] at g
      exact ⟨_,_,j,b,(show ((z::j)++l).Perm (j++(z::l)) from by slot_perm).trans
        (e.append_left j),g.trans (r.pad A B j)⟩
    | @give x e r =>
      refine ⟨_,_,(z::j)++[x],b,(e.append_left _).trans (by slot_perm),?_⟩
      rw [pad_append]
      exact r.pad A B (z::j)

lemma Continue.trans (a : Continue A B p q n) (b : Continue A B q t m)
    (eq : p.concl = q.concl) : Continue A B p t (max n m) := by
  intro l u j c s hn
  obtain ⟨k,v,r,d,e,f⟩ := a c s (le_trans (le_max_left _ _) hn)
  have s' := s.perm e
  rw [eq] at s'
  obtain ⟨k',v',r',d',e',f'⟩ := b d s' (by rw [← e.length_eq]; exact le_trans (le_max_right _ _) hn)
  exact ⟨_,_,_,d',e.trans e',f.trans f'⟩

lemma Continue.mono (a : Continue A B p q n) (d : n ≤ m) : Continue A B p q m :=
  fun c s h => a c s (d.trans h)

theorem Steps.reserve {b : Bool} (a : Steps b p q) (h : MGood p) (A B : Formula) :
    ∃ n, Continue A B p q n ∧ Continue A B q p n := by
  induction a with
  | rel p q e =>
    have r : Sim A B p q := e.sim h
    exact ⟨_,Continue.mono (Runs.continue r.1 h) (le_max_left _ _),
      Continue.mono (Runs.continue r.2 ((Steps.one e).good h)) (le_max_right _ _)⟩
  | refl =>
    exact ⟨0,fun c _ _ => ⟨_,_,_,c,.rfl,Walk.refl _⟩,fun c _ _ => ⟨_,_,_,c,.rfl,Walk.refl _⟩⟩
  | symm _ _ e i =>
    obtain ⟨n,l,r⟩ := i ((Steps.symm e).good h)
    exact ⟨_,r,l⟩
  | trans _ _ _ e f i j =>
    obtain ⟨n,l,r⟩ := i h
    obtain ⟨m,u,v⟩ := j (Steps.good e h)
    exact ⟨_, Continue.trans l u (Steps.structural e).2,
      by rw [max_comm]; exact Continue.trans v r (Steps.structural f).2.symm⟩

theorem Steps.simulate {b : Bool} (a : Steps b p q) (h : MGood p)
    (mp : mMixes p = 0) (mq : mMixes q = 0) (A B : Formula) :
    ∃ n, ∀ l : List Addr, Safe p.concl l → n ≤ l.length → Walk (Marked.pad A B l p) (Marked.pad A B l q) := by
  obtain ⟨n,f,_⟩ := a.reserve h A B
  refine ⟨n,fun l s hn => ?_⟩
  obtain ⟨k,v,r,d,e,g⟩ := f (j:=l) (Code.base A B mp) (by simpa) (by simpa)
  obtain ⟨rfl,rfl⟩ := d.empty mq
  simp only [List.append_nil] at e
  exact g.trans (perm_pad e.symm (g.good (s.good h A B)))

lemma double_wk :
    Route (.un .ctr x (.wk (2::x) (.conj A B) (.wk (3::x) (.conj A B) p)))
      (.wk x (.conj A B) p) := by
  intro h
  have a := (only_copy (c:=3) (.inl ⟨rfl,rfl⟩) h).1
  have e := Walk.rule (.o2 (c:=3) (.inl ⟨rfl,rfl⟩)) h (by simp [mMixes])
  have d : Apart x p.concl := by
    intro y m
    have n : y ≠ 3::x := by rintro rfl; exact m h.un.wk.1.2
    have b : (MPT.wk (3::x) (.conj A B) p).concl y ≠ none := by simp [MPT.concl,addRoot,n,m]
    exact ⟨fun f => n (a.only _ b f),fun f => n (h.un.wk.2 _ _ b a.main
      (f.trans (List.suffix_cons _ _)))⟩
  simp only [MPT.readdress,show dropCopy x 3 (3::x) = x from drop_append x 3 [],
    fixed_outside h.un.wk.wk d (σ:=dropCopy x 3) (fun _ a => drop_out a.1)] at e
  exact e

/-- Build a common contraction tree with enough leaves. Its shape and
addresses depend on the chosen bound, never on a generator. -/
lemma absorbSlots (n : ℕ) (h : MGood (.wk x (.conj A B) p)) (w : MGood (.wk x (.conj A B) q)) :
    ∃ l : List Addr, Safe p.concl l ∧ n ≤ l.length ∧
      (Walk (Marked.pad A B l p) (Marked.pad A B l q) → Walk (.wk x (.conj A B) p) (.wk x (.conj A B) q)) := by
  induction n generalizing x p q with
  | zero => exact ⟨[],.nil,le_refl _,fun a => a.wk⟩
  | succ n i =>
    have hp := double_good h
    have hq := double_good w
    obtain ⟨l,s,len,close⟩ := i hp.un hq.un
    refine ⟨l++[3::x],safe_pad (A:=A) (B:=B) (by rw [pad_append]; exact s.good hp.un.wk A B),
      by simpa,?_⟩
    rw [pad_append,pad_append]
    exact fun e => (double_wk hp).symm.trans ((close e).un.trans (double_wk hq))

/-- The unrestricted path is internal to this construction. All edges
of its output preserve the Mix count and have the weakened root in scope. -/
theorem Steps.withRoot {b : Bool} (a : Steps b p q) (mp : mMixes p = 0) (mq : mMixes q = 0)
    (h : MGood (.wk x (.conj A B) p)) :
    Walk (.wk x (.conj A B) p) (.wk x (.conj A B) q) := by
  obtain ⟨n,f⟩ := a.simulate h.wk mp mq A B
  obtain ⟨l,s,len,g⟩ := absorbSlots n h (a.wk.good h)
  exact g (f l s len)

end PWS.LKStar.Weak.Marked
