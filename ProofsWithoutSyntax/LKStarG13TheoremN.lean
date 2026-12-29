import ProofsWithoutSyntax.LKStarG13Tokens

/-!
# H1 · Lemma N1 and Theorem N for the first family

`Psi n k t` is the largest number of tokens over an occurrence of Z_k in t, as in G5_LOCAL §5.3.
`lemmaN1`: a step of a sound scheme of size at most s between proofs of Σ_n does not decrease Ψ_{s+1} if
this number is at least s. `theoremN`: for every s ≥ 4 that bounds the sizes, π_{2s} and its collected
proof are not connected.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G13.N1

open PWS.LKStar.Formula Perm Weak Weak.Full
open PWS.LKStar.Graph
open G12 G12.TheoremN

variable {t p q a b : FPT} {x z : Addr} {A F G : Formula} {c l : Path} {n m k s i j K : ℕ}
  {Λ : Set Path}

/-! ## The leaves of Z -/

lemma leaf_zed (h : (zed m k).LeafPath l) :
    ∃ i ≤ k, (zed m k).sub l = some (.lit (atomB (m+i)) false) := by
  induction k generalizing m l with
  | zero =>
    cases l with
    | nil => exact ⟨0,le_rfl,rfl⟩
    | cons => exact h.elim
  | succ k ih =>
    match l with
    | [] => exact h.elim
    | false::l =>
      cases l with
      | nil => exact ⟨0,Nat.zero_le _,rfl⟩
      | cons => exact h.elim
    | true::l =>
      obtain ⟨i,hi,e⟩ := ih (m:=m+1) h
      exact ⟨i+1,by omega,by rw [show m+(i+1) = m+1+i by omega]; exact e⟩

/-- Different leaves of Z have different atoms. -/
lemma leaf_inj {l' : Path} (h : (zed m k).LeafPath l) (h' : (zed m k).LeafPath l')
    (e : (zed m k).sub l = (zed m k).sub l') : l = l' := by
  induction k generalizing m l l' with
  | zero =>
    cases l with
    | cons => exact h.elim
    | nil => cases l' with
      | cons => exact h'.elim
      | nil => rfl
  | succ k ih =>
    match l,l' with
    | [],_ => exact h.elim
    | _,[] => exact h'.elim
    | false::l,false::l' =>
      cases l with
      | cons => exact h.elim
      | nil => cases l' with
        | cons => exact h'.elim
        | nil => rfl
    | false::l,true::l' =>
      cases l with
      | cons => exact h.elim
      | nil =>
        obtain ⟨i,-,f⟩ := leaf_zed (m:=m+1) (l:=l') h'
        have e : some (Formula.lit (atomB m) false) = (zed (m+1) k).sub l' := e
        rw [f] at e
        simp [atomB] at e; omega
    | true::l,false::l' =>
      cases l' with
      | cons => exact h'.elim
      | nil =>
        obtain ⟨i,-,f⟩ := leaf_zed (m:=m+1) (l:=l) h
        have e : (zed (m+1) k).sub l = some (Formula.lit (atomB m) false) := e
        rw [f] at e
        simp [atomB] at e; omega
    | true::l,true::l' => rw [ih (m:=m+1) h h' e]

def leaves (F : Formula) : Set Path := {l | F.LeafPath l}

lemma leaves_finite (F : Formula) : (leaves F).Finite := by
  induction F with
  | lit =>
    refine (Set.finite_singleton ([] : Path)).subset fun l h => ?_
    cases l with
    | nil => rfl
    | cons => exact h.elim
  | conj A B i j | disj A B i j =>
    refine ((i.image (List.cons false)).union (j.image (List.cons true))).subset fun l h => ?_
    match l with
    | [] => exact h.elim
    | false::l => exact .inl ⟨l,h,rfl⟩
    | true::l => exact .inr ⟨l,h,rfl⟩

lemma leaves_card (m k : ℕ) : (leaves (zed m k)).ncard = k+1 := by
  induction k generalizing m with
  | zero =>
    rw [show leaves (zed m 0) = {[]} by
      ext l; cases l with
      | nil => exact ⟨fun _ => rfl,fun _ => trivial⟩
      | cons => exact ⟨fun h => h.elim,fun h => by cases h⟩]
    exact Set.ncard_singleton _
  | succ k ih =>
    rw [show leaves (zed m (k+1)) = insert [false] (List.cons true '' leaves (zed (m+1) k)) by
      ext l
      match l with
      | [] => exact ⟨fun h => h.elim,fun h => by rcases h with h|⟨_,_,h⟩ <;> cases h⟩
      | false::l =>
        cases l with
        | nil => exact ⟨fun _ => .inl rfl,fun _ => trivial⟩
        | cons => exact ⟨fun h => h.elim,fun h => by rcases h with h|⟨_,_,h⟩ <;> cases h⟩
      | true::l =>
        exact ⟨fun h => .inr ⟨l,h,rfl⟩,fun h => by
          rcases h with h|⟨_,h,e⟩
          · cases h
          · cases e; exact h⟩]
    rw [Set.ncard_insert_of_notMem (by rintro ⟨_,_,h⟩; cases h) ((leaves_finite _).image _),
      Set.ncard_image_of_injective _ (List.cons_injective),ih]

/-! ## Above Z -/

/-- At depth at most s above Z_{s+1} there are only disjunctions. -/
lemma shallow (hi : SubOf (sigmaN (s+K+2)) A) (e : A.sub c = some (zed (s+1) (K+1)))
    (hc : c.length ≤ s) : ∃ i, A = zed (s+1-i) (K+1+i) ∧ c = List.replicate i true ∧ i ≤ s := by
  rcases sigma_sub hi with ⟨m',b,rfl⟩|rfl|⟨i,h,rfl⟩
  · cases (Formula.sub_lit e).2
  · match c with
    | [] => cases e
    | false::c => cases (Formula.sub_lit e).2
    | true::c =>
      rcases zed_sub e with ⟨i,-,rfl,f⟩|⟨i,-,f⟩
      · have := (zed_inj f).1
        simp at hc; omega
      · cases f
  · rcases zed_sub e with ⟨j,h',rfl,f⟩|⟨j,-,f⟩
    · obtain ⟨a,b⟩ := zed_inj f
      exact ⟨j,by congr 1 <;> omega,rfl,by omega⟩
    · cases f

/-- A proof that has tokens over at least s leaves of Z inside has more than s roots. -/
theorem width (hΛ : Λ ⊆ leaves (zed m k)) (ne : Λ.Nonempty) (hs : s ≤ Λ.ncard) (h : FGood t)
    (hi : Inh (sigmaN n) t) (hc : Inside (Holds Λ (zed m k)) t) : s + 1 ≤ t.width := by
  obtain ⟨D,p,rfl,x,hx,q⟩ := hc
  have hp : FGood p := Full.Context.good h
  have fin : Λ.Finite := (leaves_finite _).subset hΛ
  have tok : ∀ l ∈ Λ, ∃ w : p.Wire, (zed m k).sub l = some (.lit (p.atom w) false) := by
    intro l hl
    obtain ⟨g,u,hg,o⟩ := q l hl
    have r := record_sub hp Function.injective_id hx hg (w := u.1) (b := u.2) o
    rw [List.nil_append] at r
    obtain ⟨i,-,e⟩ := leaf_zed (hΛ hl)
    refine ⟨u.1,?_⟩
    have := e.symm.trans r
    simp only [Option.some.injEq,Formula.lit.injEq] at this
    rw [r,← this.2]
  have atom : ∀ w : p.Wire, (D.plug p).atom (D.holeLab _root_.id w) = p.atom w :=
    atom_holeLab D _root_.id _ (fun _ => rfl)
  let f : Path → Option Formula := fun l => ((zed m k).sub l).map Formula.dual
  have neg : ∀ l ∈ Λ, ∃ z, (D.plug p).concl z = f l ∧ (D.plug p).concl z ≠ none := by
    intro l hl
    obtain ⟨w,e⟩ := tok l hl
    obtain ⟨z,-,-,hz,-⟩ := negative_end h hi (D.holeLab _root_.id w)
    refine ⟨z,?_,by rw [hz]; simp⟩
    rw [hz,atom]
    simp only [f,e]; rfl
  obtain ⟨l₁,hl₁⟩ := ne
  obtain ⟨w₁,-⟩ := tok l₁ hl₁
  obtain ⟨z₀,A₀,hz₀,n₀⟩ := positive_end h (D.holeLab _root_.id w₁)
  let Z := (candidates (D.plug p)).filter (fun z => (D.plug p).concl z ≠ none)
  let V : Finset (Option Formula) := insert (some A₀) (fin.toFinset.image f)
  have sub : V ⊆ Z.image (D.plug p).concl := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact Finset.mem_image.mpr ⟨z₀,Finset.mem_filter.mpr
        ⟨covered (by rw [hz₀]; simp),by rw [hz₀]; simp⟩,hz₀⟩
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨z,hz,nz⟩ := neg l (fin.mem_toFinset.mp hl)
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨covered nz,nz⟩,hz⟩
  have inj : Set.InjOn f (fin.toFinset : Set Path) := by
    intro l hl l' hl' e
    have hl := hΛ (fin.mem_toFinset.mp hl)
    have hl' := hΛ (fin.mem_toFinset.mp hl')
    refine leaf_inj hl hl' ?_
    obtain ⟨i,-,a⟩ := leaf_zed hl
    obtain ⟨j,-,b⟩ := leaf_zed hl'
    simp only [f,a,b,Option.map_some,Formula.dual] at e
    rw [a,b]
    simpa using e
  have card : V.card = Λ.ncard + 1 := by
    rw [Finset.card_insert_of_notMem,Finset.card_image_of_injOn inj,
      Set.ncard_eq_toFinset_card _ fin]
    intro o
    obtain ⟨l,hl,e⟩ := Finset.mem_image.mp o
    obtain ⟨i,-,a⟩ := leaf_zed (hΛ (fin.mem_toFinset.mp hl))
    simp only [f,a,Option.map_some,Formula.dual] at e
    exact n₀ _ (Option.some.inj e).symm
  calc s + 1 ≤ V.card := by omega
    _ ≤ (Z.image (D.plug p).concl).card := Finset.card_le_card sub
    _ ≤ Z.card := Finset.card_image_le
    _ = (D.plug p).width := rfl

/-! ## A bounded replacement keeps the tokens -/

theorem deep_case (ne : Λ.Nonempty) (ha : FGood a) (hb : FGood b) (ma : a.MarkFree)
    (mb : b.MarkFree) (Tb : Tame b) (iso : Full.Iso a b) (ia : Inh (sigmaN (s+K+2)) a)
    (hab : a.concl = b.concl) (d : Deep Λ a (zed (s+1) (K+1)) s) :
    Inside (Holds Λ (zed (s+1) (K+1))) b := by
  obtain ⟨z,A,c,hz,hY,hl,hc⟩ := d
  obtain ⟨i,rfl,rfl,hi⟩ := shallow (ia z A hz) hY hl
  exact origin (M:=s+1) (m:=s+1-i) (i:=i) ne hb Tb (by omega) (hab ▸ hz) fun l hl =>
    loose ha ma mb iso ia z _ _ hz (zed_pos _ _) (hc l hl)

theorem step (hΛ : Λ ⊆ leaves (zed (s+1) (K+1))) (ne : Λ.Nonempty) (hs : s ≤ Λ.ncard) {σ σ' : FPT}
    (st : BRepIso s σ σ' ∨ BRepIso s σ' σ) (h : FProves σ (sigmaN (s+K+2)))
    (h' : FProves σ' (sigmaN (s+K+2))) (T : Tame σ') :
    Inside (Holds Λ (zed (s+1) (K+1))) σ → Inside (Holds Λ (zed (s+1) (K+1))) σ' := by
  have sub (C : Full.Context) {t} : Tame (C.plug t) → Tame t := by
    induction C with
    | hole => exact id
    | wk _ _ _ ih | mark _ _ ih => exact ih
    | un _ _ _ ih | andL _ _ _ ih | mixL _ _ ih => exact fun h => ih h.1
    | andR _ _ _ ih | mixR _ _ ih => exact fun h => ih h.2
  rcases st with st|st
  · obtain ⟨C,L,R,θ,rfl,rfl,m1,m2,ip,rl,-,s2,-,tr,g1,g2,c,iso⟩ := st
    have ma := (Context.markFree_plug.mp m1).2
    have mb := (Context.markFree_plug.mp m2).2
    have ia := inh_of_plug C h
    refine inside_plug (zed_pos _ _) C h.good h'.good c (loose g1 ma mb iso ia) fun hc => ?_
    rcases frame_cov L θ g1 hc with ⟨⟨i,f⟩,m,k⟩|d
    · obtain rfl : f = none := ip.2 _ m
      rcases s2 i (List.mem_map.mpr ⟨_,m,rfl⟩) with ri|w
      · obtain ⟨⟨i',f'⟩,m',rfl⟩ := List.mem_map.mp ri
        obtain ⟨E',eE'⟩ := OT.part (θ := θ) m'
        rw [eE']
        apply Inside.plug
        cases f' with
        | none => exact k
        | some g =>
          obtain ⟨j1,-,j3⟩ := tr _ _ m'
          exact (inside_transport j1 j3).mpr k
      · obtain ⟨gi,ii⟩ := hole m g1 ia
        have := (width hΛ ne hs gi ii k).trans w
        omega
    · exact deep_case ne g1 g2 ma mb (sub C T) iso ia c (d.mono rl)
  · obtain ⟨C,L,R,θ,rfl,rfl,m1,m2,ip,-,rr,-,s2',tr,g1,g2,c,iso⟩ := st
    have mb := (Context.markFree_plug.mp m1).2
    have ma := (Context.markFree_plug.mp m2).2
    have ia := inh_of_plug C h
    refine inside_plug (zed_pos _ _) C h.good h'.good c.symm (loose g2 ma mb iso.symm ia) fun hc => ?_
    rcases frame_cov R θ g2 hc with ⟨⟨i,f⟩,m,k⟩|d
    · have k' : Inside (Holds Λ (zed (s+1) (K+1))) (θ i) := by
        cases f with
        | none => exact k
        | some g =>
          obtain ⟨j1,-,j3⟩ := tr _ _ m
          exact (inside_transport j1 j3).mp k
      obtain ⟨⟨i',f'⟩,m',e⟩ := List.mem_map.mp (s2' i (List.mem_map.mpr ⟨_,m,rfl⟩))
      simp only at e
      subst e
      obtain rfl : f' = none := ip.2 _ m'
      obtain ⟨E,eE⟩ := OT.part (θ := θ) m'
      rw [eE]
      exact k'.plug E
    · exact deep_case ne g2 g1 ma mb (sub C T) iso.symm ia c.symm (d.mono rr)

/-! ## Ψ -/

/-- The token set of an occurrence of F at the root z of p: the leaves of F that carry a token. -/
def tok (p : FPT) (z : Addr) (F : Formula) : Set Path := {l | F.LeafPath l ∧ Tok p z l}

/-- The sizes of the token sets of the occurrences of F in t. An occurrence is a root of a subproof. -/
def counts (F : Formula) (t : FPT) : Set ℕ :=
  {m | ∃ (C : Full.Context) (p : FPT) (z : Addr), t = C.plug p ∧ p.concl z = some F ∧
    m = (tok p z F).ncard}

/-- Ψ_k of G5_LOCAL §5.3, for proofs of Σ_n: the maximum over the occurrences of Z_k, or 0. -/
def Psi (n k : ℕ) (t : FPT) : ℕ := sSup (counts (zed k (n-k)) t)

lemma tok_sub (p : FPT) (z : Addr) (F : Formula) : tok p z F ⊆ leaves F := fun _ h => h.1

lemma counts_le {m : ℕ} (h : m ∈ counts F t) : m ≤ (leaves F).ncard := by
  obtain ⟨C,p,z,-,-,rfl⟩ := h
  exact Set.ncard_le_ncard (tok_sub ..) (leaves_finite F)

lemma counts_bdd (F : Formula) (t : FPT) : BddAbove (counts F t) := ⟨_,fun _ => counts_le⟩

lemma le_psi (h : Inside (Holds Λ (zed k (n-k))) t) (hΛ : Λ ⊆ leaves (zed k (n-k))) :
    Λ.ncard ≤ Psi n k t := by
  obtain ⟨C,p,e,z,hz,o⟩ := h
  refine (Set.ncard_le_ncard (t:=tok p z (zed k (n-k))) (fun l hl => ⟨hΛ hl,o l hl⟩)
    ((leaves_finite _).subset (tok_sub ..))).trans (le_csSup (counts_bdd _ _) ⟨C,p,z,e,hz,rfl⟩)

/-- A positive value is attained. -/
lemma psi_attained (h : 0 < Psi n k t) : ∃ Λ : Set Path, Λ ⊆ leaves (zed k (n-k)) ∧ Λ.Nonempty ∧
    Λ.ncard = Psi n k t ∧ Inside (Holds Λ (zed k (n-k))) t := by
  have ne : (counts (zed k (n-k)) t).Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty] at e
    simp [Psi,e] at h
  obtain ⟨C,p,z,e,hz,c⟩ := Nat.sSup_mem ne (counts_bdd _ _)
  refine ⟨tok p z (zed k (n-k)),tok_sub ..,?_,c.symm,C,p,e,z,hz,fun l hl => hl.2⟩
  exact (Set.ncard_pos ((leaves_finite _).subset (tok_sub ..))).mp (by rw [← c]; exact h)

/-- Lemma N1 for bounded replacements. -/
theorem psi_step (hk : s+1 < n) {σ σ' : FPT} (st : BRepIso s σ σ' ∨ BRepIso s σ' σ)
    (h : FProves σ (sigmaN n)) (h' : FProves σ' (sigmaN n)) (T : Tame σ')
    (l : s ≤ Psi n (s+1) σ) : Psi n (s+1) σ ≤ Psi n (s+1) σ' := by
  rcases Nat.eq_zero_or_pos (Psi n (s+1) σ) with z|pos
  · rw [z]; exact Nat.zero_le _
  obtain ⟨Λ,sub,ne,c,i⟩ := psi_attained pos
  obtain ⟨K,rfl⟩ : ∃ K, n = s+K+2 := ⟨n-s-2,by omega⟩
  rw [show s+K+2-(s+1) = K+1 by omega] at sub i
  rw [← c]
  have := step sub ne (c ▸ l) st h h' T i
  refine le_psi ?_ ?_ <;> rw [show s+K+2-(s+1) = K+1 by omega]
  · exact this
  · exact sub

/-- **Lemma N1.** A step, forward or backward, of a sound scheme of size at most s between proofs of Σ_n,
where s+1 < n. If Ψ_{s+1} is at least s, then it does not decrease. -/
theorem lemmaN1 {S : SchemeOn InWeak} {σ σ' : FPT} (size : S.size ≤ s) (hk : s+1 < n)
    (st : S.Step σ σ' ∨ S.Step σ' σ) (h : FProves σ (sigmaN n)) (h' : FProves σ' (sigmaN n))
    (w : InWeak σ) (w' : InWeak σ') (l : s ≤ Psi n (s+1) σ) :
    Psi n (s+1) σ ≤ Psi n (s+1) σ' :=
  psi_step hk (st.imp (fun st => BRepBy.mono (st.brepIso weak_hereditary w w') size)
    fun st => BRepBy.mono (st.brepIso weak_hereditary w' w) size) h h' (InWeak.tame w') l

/-! ## The two proofs -/

lemma holds_cov (h : Inside (RootCov F) t) : Inside (Holds (leaves F) F) t := by
  obtain ⟨C,p,e,z,hz,k⟩ := h
  exact ⟨C,p,e,z,hz,fun l hl => k l hl⟩

/-- Ψ_k(π_n) = n-k+1. The conclusion of ρ_k has a token over each atom of Z_k. -/
theorem psi_piN (hk : 1 ≤ k) (hn : k ≤ n) : Psi n k (ofW (piN n)) = n-k+1 := by
  refine le_antisymm ?_ ?_
  · unfold Psi
    refine csSup_le' fun m hm => ?_
    rw [← leaves_card k (n-k)]
    exact counts_le hm
  · have i := rho_inside 1 (n-1) (k-1) (by omega)
    rw [show 1+(k-1) = k by omega,show n-1-(k-1) = n-k by omega] at i
    have i : Inside (RootCov (zed k (n-k))) (ofW (piN n)) := i.plug (.andR yy _ .hole)
    have := le_psi (holds_cov i) (fun _ h => h)
    rwa [leaves_card] at this

/-- Weakened roots have no tokens. -/
lemma restore_none (ne : Λ.Nonempty) (Γ : ASeq) (l : List Addr) (u : FPT)
    (h : ∀ z G c, u.concl z = some G → Tok u z c → ∃ m b, G = lit m b)
    (k : ¬ Inside (Holds Λ (.disj A F)) u) : ¬ Inside (Holds Λ (.disj A F)) (Full.restore Γ l u) := by
  induction l generalizing u with
  | nil => exact k
  | cons x l ih =>
    have h' : ∀ z G c, (Full.put Γ x u).concl z = some G → Tok (Full.put Γ x u) z c →
        ∃ m b, G = lit m b := by
      intro z G c hz ht
      by_cases zx : z = x
      · subst zx; exact (not_tok_wk ht).elim
      · exact h z G c (by simpa [Full.put,FPT.concl,addRoot,zx] using hz) ((tok_wk zx).mp ht)
    refine ih _ h' fun i => ?_
    rcases inside_wk i with ⟨z,hz,hc⟩|i
    · obtain ⟨l,t⟩ := on_ne ne hc
      obtain ⟨m,b,e⟩ := h' z _ _ hz t
      cases e
    · exact k i

/-- Ψ_k of the collected proof is 0. -/
theorem psi_gc (hn : k < n) : Psi n k (Full.gc (ofW (piN n))) = 0 := by
  by_contra e
  obtain ⟨Λ,-,ne,-,i⟩ := psi_attained (Nat.pos_of_ne_zero e)
  obtain ⟨j,hj⟩ : ∃ j, n-k = j+1 := ⟨n-k-1,by omega⟩
  rw [hj] at i
  have h : ∀ z G c, (excCore (ofW (piN n))).concl z = some G → Tok (excCore (ofW (piN n))) z c →
      ∃ m b, G = lit m b := by
    rw [core_piN]
    intro z G c hz _
    simp only [FPT.concl,axOp] at hz
    split_ifs at hz <;> cases hz <;> exact ⟨_,_,rfl⟩
  refine restore_none (A:=lit (atomB k) false) (F:=zed (k+1) j) ne _ _ _ h (fun i => ?_) i
  rw [core_piN] at h i
  obtain ⟨z,hz,hc⟩ := inside_ax i
  obtain ⟨l,t⟩ := on_ne ne hc
  obtain ⟨m,b,e⟩ := h z _ _ hz t
  cases e

/-- The schemes, and the fixed moves with the 24 rotations. -/
def Moves (𝓜 : List (SchemeOn InWeak)) (p q : FPT) : Prop := (∃ S ∈ 𝓜, S.Step p q) ∨ GenMove p q

/-- **Theorem N.** Let s ≥ 4 bound the sizes of finitely many sound schemes of LK*W. Then π_{2s} and its
collected proof prove Σ_{2s} and have isomorphic combinatorial proofs, but no path of the schemes and the
fixed moves through proofs of Σ_{2s} connects them. -/
theorem theoremN (𝓜 : List (SchemeOn InWeak)) (s : ℕ) (four : 4 ≤ s) (h : ∀ S ∈ 𝓜, S.size ≤ s) :
    WProves (piN (2*s)) (sigmaN (2*s)) ∧ WProves (Weak.gc (piN (2*s))) (sigmaN (2*s)) ∧
    Weak.HubIso (piN (2*s)) (Weak.gc (piN (2*s))) ∧
    ¬ MixFree.PathIn (fun t => FProves t (sigmaN (2*s)) ∧ InWeak t) (Moves 𝓜)
      (ofW (piN (2*s))) (ofW (Weak.gc (piN (2*s)))) := by
  have pr := piN_proves (n:=2*s) (by omega)
  have g : Weak.WGood (piN (2*s)) := ⟨pr.1,by rw [pr.2.1]; exact pr.2.2⟩
  have bound : sizeBound 𝓜 ≤ s := by
    clear pr g
    induction 𝓜 with
    | nil => exact four
    | cons S 𝓜 i =>
      exact max_le (h S (List.mem_cons_self ..)) (i fun T m => h T (List.mem_cons_of_mem _ m))
  refine ⟨pr,?_,(Weak.lemmaG .hole g).2,fun e => ?_⟩
  · have := Weak.gc_proves g
    rwa [pr.2.1] at this
  · rw [← Weak.Full.gc_ofW g] at e
    have key := (invariant_path (I:=fun t => s ≤ Psi (2*s) (s+1) t) (fun ha hb e => ?_) e).mp
      (by rw [psi_piN (by omega) (by omega)]; omega)
    · rw [psi_gc (by omega)] at key; omega
    · have st := move_brepIso weak_hereditary bound ha.2 hb.2 e
      exact ⟨fun l => l.trans (psi_step (by omega) st ha.1 hb.1 (InWeak.tame hb.2) l),
        fun l => l.trans (psi_step (by omega) st.symm hb.1 ha.1 (InWeak.tame ha.2) l)⟩

end PWS.LKStar.G13.N1
