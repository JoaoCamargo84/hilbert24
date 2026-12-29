import ProofsWithoutSyntax.LKStarG12Token
import ProofsWithoutSyntax.LKStarG12Transport
import ProofsWithoutSyntax.LKStarFAgree
import ProofsWithoutSyntax.LKStarWCanon

/-!
# c8 · Theorem N for the original family

For n = 2s and k = s+1 some proof inside π_n has the root Z_k with a token over each of its s atoms. The
collected proof has none. A bounded replacement between proofs of Σ_n in LK*W keeps this:

* `width`: a proof with such a root inside has more than s roots, so no scheme can drop it;
* `shallow`: at depth at most s only disjunctions lie above Z_k, so its tokens are live and
  an isomorphism of combinatorial proofs keeps them;
* `origin`: if the leaves of Z_k in a root Z_j have tokens, then some proof inside has the covered root
  Z_k. This uses that LK*W contracts no disjunction.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.TheoremN

open PWS.LKStar.Formula Perm Weak Weak.Full
open PWS.LKStar.Graph

variable {t p q a b : FPT} {x z : Addr} {A F G : Formula} {c l : Path} {m n k s i j : ℕ}

/-! ## The formulas -/

lemma zed_pos (m k : ℕ) : PosDisj (zed m k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => exact ⟨rfl,ih _⟩

lemma posDisj_leaf {b' : Bool} (h : PosDisj F) (e : F.sub l = some (.lit m b')) : b' = false := by
  induction F generalizing l with
  | lit n b =>
    obtain ⟨-,e⟩ := Formula.sub_lit e
    cases e; exact h
  | conj => exact h.elim
  | disj A B ia ib =>
    match l with
    | [] => cases e
    | false::l => exact ia h.1 e
    | true::l => exact ib h.2 e

lemma posDisj_above (h : PosDisj F) {c₁ c₂ : Path} {d : Bool} (e : F.sub (c₁ ++ d::c₂) ≠ none) :
    ∃ D E, F.sub c₁ = some (.disj D E) := by
  induction F generalizing c₁ with
  | lit n b => cases c₁ <;> exact (e rfl).elim
  | conj => exact h.elim
  | disj A B ia ib =>
    match c₁ with
    | [] => exact ⟨A,B,rfl⟩
    | false::l => exact ia h.1 e
    | true::l => exact ib h.2 e

/-- The subformulas of Z_m. -/
lemma zed_sub (h : (zed m k).sub c = some G) :
    (∃ i ≤ k, c = List.replicate i true ∧ G = zed (m+i) (k-i)) ∨
      ∃ i ≤ k, G = lit (atomB (m+i)) false := by
  induction k generalizing m c with
  | zero => obtain ⟨rfl,rfl⟩ := Formula.sub_lit h; exact .inl ⟨0,le_rfl,rfl,rfl⟩
  | succ k ih =>
    match c with
    | [] => cases h; exact .inl ⟨0,Nat.zero_le _,rfl,rfl⟩
    | false::c => obtain ⟨-,rfl⟩ := Formula.sub_lit h; exact .inr ⟨0,Nat.zero_le _,rfl⟩
    | true::c =>
      rcases ih h with ⟨i,hi,rfl,rfl⟩|⟨i,hi,rfl⟩
      · exact .inl ⟨i+1,by omega,rfl,by rw [show m+1+i = m+(i+1) by omega,Nat.add_sub_add_right]⟩
      · exact .inr ⟨i+1,by omega,by rw [show m+1+i = m+(i+1) by omega]⟩

lemma zed_at (h : i ≤ k) : (zed m k).sub (List.replicate i true) = some (zed (m+i) (k-i)) := by
  induction i generalizing m k with
  | zero => exact Formula.sub_nil _
  | succ i ih =>
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
    rw [show m+(i+1) = m+1+i by omega,Nat.add_sub_add_right]
    exact ih (by omega)

lemma zed_inj {m' k' : ℕ} (h : zed m k = zed m' k') : m = m' ∧ k = k' := by
  induction k generalizing m m' k' with
  | zero =>
    cases k' with
    | zero => simp [zed,atomB] at h; exact ⟨h,rfl⟩
    | succ => cases h
  | succ k ih =>
    cases k' with
    | zero => cases h
    | succ k' =>
      simp only [zed,Formula.disj.injEq] at h
      obtain ⟨a,b⟩ := ih h.2
      exact ⟨by omega,by omega⟩

/-- Every atom of Z_m is a leaf. -/
lemma zed_leaf (h : i ≤ k) : ∃ l, (zed m k).sub l = some (.lit (atomB (m+i)) false) := by
  have e := zed_at (m:=m) h
  cases f : k-i with
  | zero => exact ⟨_,by rw [e,f]; rfl⟩
  | succ j => exact ⟨List.replicate i true ++ [false],by rw [Formula.sub_append e,f]; rfl⟩

/-- The subformulas of Σ_n. -/
lemma sigma_sub (h : SubOf (sigmaN n) G) : (∃ m b, G = .lit m b) ∨
    G = .conj (.lit atomE false) (zed 1 (n-1)) ∨ ∃ i ≤ n-1, G = zed (1+i) (n-1-i) := by
  obtain ⟨w,H,c,hw,hs⟩ := h
  unfold sigmaN at hw
  split_ifs at hw
  · cases hw; exact .inl ⟨_,_,(Formula.sub_lit hs).2⟩
  · cases hw; exact .inl ⟨_,_,(Formula.sub_lit hs).2⟩
  · cases hw
    match c with
    | [] => cases hs; exact .inr (.inl rfl)
    | false::c => exact .inl ⟨_,_,(Formula.sub_lit hs).2⟩
    | true::c =>
      rcases zed_sub hs with ⟨i,hi,-,e⟩|⟨i,-,e⟩
      · exact .inr (.inr ⟨i,hi,e⟩)
      · exact .inl ⟨_,_,e⟩
  · cases hw; exact .inl ⟨_,_,(Formula.sub_lit hs).2⟩

/-- Negative leaves are root formulas. -/
lemma negative (hi : SubOf (sigmaN n) G) (e : G.sub l = some (.lit m true)) : G = .lit m true := by
  rcases sigma_sub hi with ⟨m',b,rfl⟩|rfl|⟨i,-,rfl⟩
  · exact (Formula.sub_lit e).2.symm
  · match l with
    | [] => cases e
    | false::l => cases (Formula.sub_lit e).2
    | true::l => cases posDisj_leaf (zed_pos _ _) e
  · cases posDisj_leaf (zed_pos _ _) e

/-- Above Z_{s+1} there are few disjunctions only if the ∧ is not there. -/
lemma shallow (hs : 2 ≤ s) (hi : SubOf (sigmaN (2*s)) A) (e : A.sub c = some (zed (s+1) (s-1)))
    (hc : c.length ≤ s) : ∃ i j, i ≤ j ∧ A = zed (s+1-i) (s-1+i) ∧ c = List.replicate i true ∧ i ≤ s := by
  obtain ⟨s,rfl⟩ : ∃ s', s = s'+2 := ⟨s-2,by omega⟩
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
      exact ⟨j,j,le_rfl,by congr 1 <;> omega,rfl,by omega⟩
    · cases f

/-! ## Ends of wires, liveness and width -/

lemma negative_end (h : FGood t) (hi : Inh (sigmaN n) t) (w : t.Wire) : ∃ z g l,
    t.concl z = some (.lit (t.atom w) true) ∧ Ilax t z = some g ∧ ((w,true),l) ∈ g.vertices := by
  obtain ⟨z,hz⟩ := end_exists h.1 _root_.id w true
  cases eg : lax t _root_.id z with
  | none => simp [endsAt,eg] at hz
  | some g =>
    rw [endsAt_of_some eg] at hz
    obtain ⟨l,m⟩ := mem_support.mp hz
    obtain ⟨A,hA⟩ := Option.ne_none_iff_exists'.mp
      (fun e => by rw [(lax_none h.1).mpr e] at eg; cases eg)
    have r := record_sub h Function.injective_id hA eg (w := w) (b := true) m
    exact ⟨z,g,l,by rw [hA,negative (hi z A hA) r],eg,m⟩

/-- Tokens over disjunctions of positive literals are live, so an isomorphism keeps them. -/
theorem loose (ha : FGood a) (ma : a.MarkFree) (mb : b.MarkFree) (iso : Full.Iso a b)
    (ia : Inh (sigmaN n) a) : Loose a b := by
  rintro z G c hz hG ⟨g,u,hg,m⟩
  have r := record_sub ha Function.injective_id hz hg (w := u.1) (b := u.2) m
  have ub := posDisj_leaf hG r
  have k : FullClique g (.lit (a.atom u.1) u.2) c {u} := by
    refine ⟨fun l hl => ⟨u,rfl,?_⟩,?_,?_⟩
    · cases l with
      | nil => simpa using m
      | cons => exact hl.elim
    · rintro _ rfl; exact ⟨[],trivial,by simpa using m⟩
    · rintro _ rfl _ rfl h; exact (h rfl).elim
  have live := lemmaΛ_ilax ha hz hg r (fun c₁ d c₂ e => posDisj_above hG (d:=d) (c₂:=c₂) (by
    rw [e,r]; simp)) k (by
      intro v hv
      rw [show v = u from hv]
      obtain ⟨z',g',l',h₁,h₂,h₃⟩ := negative_end ha ia u.1
      exact ⟨z',_,_,g',h₁,h₂,by rw [ub]; exact mem_support.mpr ⟨l',h₃⟩⟩)
  exact (tok_iff _ _).mpr (transfer ma mb iso hg k live)

/-- A proof with the covered root Z_{s+1} inside has more than s roots. -/
theorem width (hs : 2 ≤ s) (h : FGood t) (hi : Inh (sigmaN (2*s)) t)
    (hc : Inside (RootCov (zed (s+1) (s-1))) t) : s + 1 ≤ t.width := by
  obtain ⟨D,p,rfl,x,hx,k⟩ := hc
  have hp : FGood p := Full.Context.good h
  have tok : ∀ i < s, ∃ w : p.Wire, p.atom w = atomB (s+1+i) := by
    intro i hi
    obtain ⟨l,hl⟩ := zed_leaf (m:=s+1) (k:=s-1) (i:=i) (by omega)
    obtain ⟨g,u,hg,m⟩ := k l (Formula.leafPath_iff.mpr ⟨_,_,hl⟩)
    have r := record_sub hp Function.injective_id hx hg (w := u.1) (b := u.2) m
    rw [List.nil_append,hl] at r
    exact ⟨u.1,(Formula.lit.inj (Option.some.inj r)).1.symm⟩
  have atom : ∀ w : p.Wire, (D.plug p).atom (D.holeLab _root_.id w) = p.atom w :=
    atom_holeLab D _root_.id _ (fun _ => rfl)
  have neg : ∀ i < s, ∃ z, (D.plug p).concl z = some (.lit (atomB (s+1+i)) true) := by
    intro i h1
    obtain ⟨w,hw⟩ := tok i h1
    obtain ⟨z,-,-,hz,-⟩ := negative_end h hi (D.holeLab _root_.id w)
    exact ⟨z,by rw [hz,atom,hw]⟩
  obtain ⟨w₁,-⟩ := tok 0 (by omega)
  obtain ⟨z₀,A₀,hz₀,n₀⟩ := positive_end h (D.holeLab _root_.id w₁)
  let Z := (candidates (D.plug p)).filter (fun z => (D.plug p).concl z ≠ none)
  let V : Finset (Option Formula) :=
    insert (some A₀) ((Finset.range s).image (fun m => some (Formula.lit (atomB (s+1+m)) true)))
  have sub : V ⊆ Z.image (D.plug p).concl := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact Finset.mem_image.mpr ⟨z₀,Finset.mem_filter.mpr
        ⟨covered (by rw [hz₀]; simp),by rw [hz₀]; simp⟩,hz₀⟩
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨z,hz⟩ := neg m (Finset.mem_range.mp hm)
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
        ⟨covered (by rw [hz]; simp),by rw [hz]; simp⟩,hz⟩
  have card : V.card = s + 1 := by
    rw [Finset.card_insert_of_notMem,Finset.card_image_of_injective _ (fun a b e => by
      simpa [atomB] using e),Finset.card_range]
    intro m
    obtain ⟨j,-,e⟩ := Finset.mem_image.mp m
    exact n₀ _ (Option.some.inj e).symm
  calc s + 1 = V.card := card.symm
    _ ≤ (Z.image (D.plug p).concl).card := Finset.card_le_card sub
    _ ≤ Z.card := Finset.card_image_le
    _ = (D.plug p).width := rfl

/-! ## The origin of the tokens -/

lemma cov_ne (h : Cov t z F c) : ∃ l, Tok t z (c ++ l) := by
  obtain ⟨l,hl⟩ := F.exists_leaf
  exact ⟨l,h l hl⟩

theorem origin {M : ℕ} (h : FGood t) (T : Tame t) (e : m + i = M)
    (hz : t.concl z = some (zed m (k+i))) (hc : Cov t z (zed M k) (List.replicate i true)) :
    Inside (RootCov (zed M k)) t := by
  induction t generalizing z m i with
  | ident => exact T.elim
  | star => cases hz
  | ax x y n =>
    cases i with
    | zero => cases e; exact .root ⟨z,hz,hc⟩
    | succ i =>
      have hz : (FPT.ax x y n).concl z = some (.disj (lit (atomB m) false) (zed (m+1) (k+i))) := hz
      simp only [FPT.concl,axOp] at hz
      split_ifs at hz <;> cases hz
  | mark x t ih => exact (ih h.mark T e hz hc).plug (.mark x .hole)
  | wk x A t ih =>
    by_cases zx : z = x
    · subst zx; obtain ⟨l,h⟩ := cov_ne hc; exact (not_tok_wk h).elim
    have j : t.concl z = some (zed m (k+i)) := by simpa [FPT.concl,addRoot,zx] using hz
    exact (ih h.wk T e j fun l hl => (tok_wk zx).mp (hc l hl)).plug (.wk x A .hole)
  | un r x t ih =>
    by_cases zx : z = x
    · subst zx
      cases i with
      | zero => cases e; exact .root ⟨z,hz,hc⟩
      | succ i =>
      have hz : (FPT.un r z t).concl z = some (.disj (lit (atomB m) false) (zed (m+1) (k+i))) := hz
      have hz : r.fseq z t.concl = some (.disj (lit (atomB m) false) (zed (m+1) (k+i))) := by
        simpa [FPT.concl,unOp] using hz
      have step (j : t.concl (1::z) = some (zed (m+1) (k+i)))
          (f : ∀ l, (zed M k).LeafPath l → Tok t (1::z) (List.replicate i true ++ l)) :
          Inside (RootCov (zed M k)) t := ih h.un T.1 (by omega) j f
      cases r with
      | or₀ B =>
        obtain ⟨l,h⟩ := cov_ne hc
        obtain ⟨d,e,-⟩ := tok_or₀.mp h
        cases e
      | or₁ A =>
        obtain ⟨B,j,f⟩ := Option.map_eq_some_iff.mp hz
        cases f
        refine (step j fun l hl => ?_).plug (.un (.or₁ _) z .hole)
        obtain ⟨d,e,h⟩ := tok_or₁.mp (hc l hl)
        cases e; exact h
      | or₂ =>
        simp only [URule.fseq] at hz
        split at hz
        next A B k k' =>
          cases hz
          refine (step k' fun l hl => ?_).plug (.un .or₂ z .hole)
          rcases (tok_or₂ h.1).mp (hc l hl) with ⟨d,e,h⟩|⟨d,e,h⟩
          · cases e
          · cases e; exact h
        · cases hz
      | ctr =>
        obtain ⟨A,k₁,k₂⟩ := fctr_seq_ne_none h.1.2.1
        rw [fctr_seq_eq k₁ k₂] at hz
        cases hz
        cases T.2 rfl _ k₁
    by_cases j : z ∈ Inputs r x
    · simp [FPT.concl,unOp,zx,j] at hz
    · have w : t.concl z = some (zed m (k+i)) := by simpa [FPT.concl,unOp,zx,j] using hz
      exact (ih h.un T.1 e w fun l hl => (tok_un_other zx j).mp (hc l hl)).plug (.un r x .hole)
  | and x p q ip iq =>
    by_cases zx : z = x
    · subst zx
      cases i with
      | zero => cases e; exact .root ⟨z,hz,hc⟩
      | succ i =>
      have hz : (FPT.and z p q).concl z = some (.disj (lit (atomB m) false) (zed (m+1) (k+i))) := hz
      obtain ⟨F₀,a₀⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.1
      obtain ⟨F₁,a₁⟩ := Option.ne_none_iff_exists'.mp h.1.2.2.2.1
      simp [FPT.concl,andSeq,andV,a₀,a₁] at hz
    by_cases e0 : z = 0::x
    · subst e0; simp [FPT.concl,andOp] at hz
    by_cases e1 : z = 1::x
    · subst e1; simp [FPT.concl,andOp] at hz
    by_cases pz : p.concl z = none
    · have qz : q.concl z ≠ none := by intro n; simp [FPT.concl,andOp,zx,e0,e1,pz,n] at hz
      have w : q.concl z = some (zed m (k+i)) := by rw [← concl_andR h.1 qz e1]; exact hz
      exact (iq h.and.2 T.2 e w fun l hl => (tok_andR h.1 qz e1).mp (hc l hl)).plug (.andR x p .hole)
    · have w : p.concl z = some (zed m (k+i)) := by rw [← concl_andL h.1 pz e0]; exact hz
      exact (ip h.and.1 T.1 e w fun l hl => (tok_andL h.1 pz e0).mp (hc l hl)).plug (.andL x .hole q)
  | mix p q ip iq =>
    by_cases pz : p.concl z = none
    · have qz : q.concl z ≠ none := by intro n; simp [FPT.concl,mixOp,pz,n] at hz
      have w : q.concl z = some (zed m (k+i)) := by rw [← concl_mixR h.1 qz]; exact hz
      exact (iq h.mix.2 T.2 e w fun l hl => (tok_mixR h.1 qz).mp (hc l hl)).plug (.mixR p .hole)
    · have w : p.concl z = some (zed m (k+i)) := by rw [← concl_mixL pz]; exact hz
      exact (ip h.mix.1 T.1 e w fun l hl => (tok_mixL h.1 pz).mp (hc l hl)).plug (.mixL .hole q)

/-! ## A bounded replacement keeps the invariant -/

/-- Some proof inside has Z_{s+1} as a covered root. -/
def Has (s : ℕ) (t : FPT) : Prop := Inside (RootCov (zed (s+1) (s-1))) t

theorem deep_case (hs : 2 ≤ s) (ha : FGood a) (hb : FGood b) (ma : a.MarkFree) (mb : b.MarkFree)
    (Tb : Tame b) (iso : Full.Iso a b) (ia : Inh (sigmaN (2*s)) a) (hab : a.concl = b.concl)
    (d : Depth a (zed (s+1) (s-1)) s) : Has s b := by
  obtain ⟨z,A,c,hz,hY,hl,hc⟩ := d
  obtain ⟨i,-,-,rfl,rfl,hi⟩ := shallow hs (ia z A hz) hY hl
  exact origin (M:=s+1) (m:=s+1-i) (i:=i) hb Tb (by omega) (hab ▸ hz) fun l hl =>
    loose ha ma mb iso ia z _ _ hz (zed_pos _ _) (hc l hl)

lemma hole {θ : ℕ → FPT} {L : OT} {h : ℕ × Option (Addr → Addr)} (m : h ∈ L.holes)
    (ga : FGood (L.fill θ)) (ia : Inh (sigmaN n) (L.fill θ)) :
    FGood (OT.read θ h) ∧ Inh (sigmaN n) (OT.read θ h) := by
  obtain ⟨E,eE⟩ := OT.part (θ := θ) m
  rw [eE] at ga ia
  exact ⟨Full.Context.good ga,ia.sub (rootSub_plug E ga.1)⟩

theorem step (hs : 2 ≤ s) {σ σ' : FPT} (st : BRepIso s σ σ' ∨ BRepIso s σ' σ)
    (h : FProves σ (sigmaN (2*s))) (h' : FProves σ' (sigmaN (2*s))) (T : Tame σ') : Has s σ → Has s σ' := by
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
        have := (width hs gi ii k).trans w
        omega
    · exact deep_case hs g1 g2 ma mb (sub C T) iso ia c (d.mono rl)
  · obtain ⟨C,L,R,θ,rfl,rfl,m1,m2,ip,-,rr,-,s2',tr,g1,g2,c,iso⟩ := st
    have mb := (Context.markFree_plug.mp m1).2
    have ma := (Context.markFree_plug.mp m2).2
    have ia := inh_of_plug C h
    refine inside_plug (zed_pos _ _) C h.good h'.good c.symm (loose g2 ma mb iso.symm ia) fun hc => ?_
    rcases frame_cov R θ g2 hc with ⟨⟨i,f⟩,m,k⟩|d
    · have k' : Inside (RootCov (zed (s+1) (s-1))) (θ i) := by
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
    · exact deep_case hs g2 g1 ma mb (sub C T) iso.symm ia c.symm (d.mono rr)

/-! ## The endpoints -/

lemma ones_length (m : ℕ) : (ones m yy).length = m + 1 := by simp [ones,yy]

lemma qq_ne_ones : qq i ≠ ones m yy := by
  intro e
  have l := congrArg List.length e
  rw [ones_length] at l
  obtain rfl : m = 0 := by simpa [qq] using l.symm
  simp [ones,qq,yy] at e

lemma qq_ne_cons {d : ℕ} : qq i ≠ d::ones m yy := by
  intro e
  have l := congrArg List.length e
  simp [ones_length,qq] at l

lemma cons_ne_ones {d : ℕ} : d::ones m yy ≠ ones m yy := by
  intro e
  have l := congrArg List.length e
  simp at l

/-- The roots of ρ_m. -/
structure Roots (m k : ℕ) : Prop where
  wf : (rho m k).WF
  main : (rho m k).concl (ones m yy) = some (zed m k)
  side : ∀ i, m ≤ i → i ≤ m+k → (rho m k).concl (qq i) = some (lit (atomB i) true)
  only : ∀ z, z ≠ ones m yy → (∀ i, m ≤ i → i ≤ m+k → z ≠ qq i) → (rho m k).concl z = none

lemma roots (m k : ℕ) : Roots m k := by
  induction k generalizing m with
  | zero =>
    refine ⟨qq_ne_ones.symm,by simp [rho,WPT.concl,axOp,zed],fun i h h' => ?_,fun z h h' => ?_⟩
    · obtain rfl : i = m := by omega
      simp [rho,WPT.concl,axOp,qq_ne_ones]
    · simp [rho,WPT.concl,axOp,h,h' m le_rfl le_rfl]
  | succ k ih =>
    have R := ih (m+1)
    have o1 : ones (m+1) yy = 1::ones m yy := rfl
    have r1 : (rho (m+1) k).concl (1::ones m yy) = some (zed (m+1) k) := R.main
    have r0 : (rho (m+1) k).concl (0::ones m yy) = none :=
      R.only _ (by simp [o1]) fun i _ _ => qq_ne_cons.symm
    have rx : (rho (m+1) k).concl (ones m yy) = none :=
      R.only _ (by rw [o1]; exact cons_ne_ones.symm) fun i _ _ => qq_ne_ones.symm
    have rq : (rho (m+1) k).concl (qq m) = none :=
      R.only _ qq_ne_ones fun i h _ e => by simp [qq] at e; omega
    have n10 : (1::ones m yy) ≠ 0::ones m yy := by simp
    refine ⟨⟨⟨qq_ne_cons.symm,R.wf,?_⟩,?_,?_⟩,?_,?_,?_⟩
    · intro z
      by_cases a : z = 0::ones m yy
      · exact .inr (a ▸ r0)
      by_cases b : z = qq m
      · exact .inr (b ▸ rq)
      · exact .inl (by simp [WPT.concl,axOp,a,b])
    · simp [URule.seq,WPT.concl,mixOp,axOp,r1,qq_ne_cons.symm]
    · simp [WPT.concl,mixOp,axOp,rx,qq_ne_ones.symm,cons_ne_ones.symm]
    · simp [rho,WPT.concl,unOp,URule.seq,mixOp,axOp,r1,qq_ne_cons.symm,zed]
    · intro i h h'
      by_cases e : i = m
      · subst e
        simp [rho,WPT.concl,unOp,URule.digits,mixOp,axOp,qq_ne_ones,qq_ne_cons]
      · have ne : qq i ≠ qq m := by simpa [qq] using e
        simp [rho,WPT.concl,unOp,URule.digits,mixOp,axOp,qq_ne_ones,qq_ne_cons,ne,
          R.side i (by omega) (by omega)]
    · intro z h h'
      have a := h' m le_rfl (by omega)
      by_cases b : z = 0::ones m yy
      · simp [rho,WPT.concl,unOp,URule.digits,h,b]
      by_cases c : z = 1::ones m yy
      · simp [rho,WPT.concl,unOp,URule.digits,h,c]
      · simp [rho,WPT.concl,unOp,URule.digits,mixOp,axOp,h,a,b,c,
          R.only z c fun i h₁ h₂ => h' i (by omega) (by omega)]

theorem piN_proves (h : 1 ≤ n) : WProves (piN n) (sigmaN n) := by
  have R := roots 1 (n-1)
  have r1 : (rho 1 (n-1)).concl [1,2] = some (zed 1 (n-1)) := R.main
  have none' (z : Addr) (a : z ≠ [1,2]) (b : ∀ i, 1 ≤ i → i ≤ n → z ≠ qq i) :
      (rho 1 (n-1)).concl z = none := R.only z a fun i h₁ h₂ => b i h₁ (by omega)
  have rp : (rho 1 (n-1)).concl [0] = none := none' _ (by decide) fun i _ _ => by simp [qq]
  have rn : (rho 1 (n-1)).concl [1] = none := none' _ (by decide) fun i _ _ => by simp [qq]
  have ry : (rho 1 (n-1)).concl [2] = none := none' _ (by decide) fun i _ _ => by simp [qq]
  have r0 : (rho 1 (n-1)).concl [0,2] = none := none' _ (by decide) fun i _ _ => by simp [qq]
  have ec : (piN n).concl = sigmaN n := by
    funext z
    unfold sigmaN
    by_cases a : z = [0]
    · subst a; simp [piN,WPT.concl,andOp,addRoot,axOp,pp,pn,yy]
    by_cases b : z = [1]
    · subst b; simp [piN,WPT.concl,andOp,addRoot,axOp,pp,pn,yy]
    by_cases c : z = [2]
    · subst c; simp [piN,WPT.concl,andOp,andSeq,andV,addRoot,axOp,pp,pn,yy,r1]
    have a' : z ≠ pp := a
    have b' : z ≠ pn := b
    have c' : z ≠ yy := c
    simp only [a',b',c',ite_false]
    split_ifs with k
    · obtain ⟨h₁,h₂,e⟩ := k.choose_spec
      have l := R.side k.choose h₁ (by omega)
      rw [← e] at l
      have d : z ≠ 0::yy := by rw [e]; simp [qq]
      have d' : z ≠ 1::yy := by rw [e]; simp [qq]
      simp [piN,WPT.concl,andOp,addRoot,axOp,a',b',c',d,d',l]
    · by_cases d : z = 0::yy
      · subst d; simp [piN,WPT.concl,andOp]
      by_cases d' : z = 1::yy
      · subst d'; simp [piN,WPT.concl,andOp]
      simp [piN,WPT.concl,andOp,addRoot,axOp,a',b',c',d,d',
        none' z d' fun i h₁ h₂ e => k ⟨i,h₁,h₂,e⟩]
  refine ⟨?_,ec,?_⟩
  · refine ⟨⟨show ([0] : Addr) ≠ [1] by simp,?_⟩,R.wf,?_,?_,?_,ry,?_⟩
    · simp [WPT.concl,axOp,pp,pn,yy]
    · simp [WPT.concl,addRoot]
    · change (rho 1 (n-1)).concl [1,2] ≠ none; rw [r1]; simp
    · simp [WPT.concl,addRoot,axOp,pp,pn,yy]
    · intro z
      by_cases a : z = [0]
      · exact .inr (a ▸ rp)
      by_cases b : z = [1]
      · exact .inr (b ▸ rn)
      by_cases c : z = [0,2]
      · exact .inr (c ▸ r0)
      · exact .inl (by simp [WPT.concl,addRoot,axOp,pp,pn,yy,a,b,c])
  · intro y z hy hz e
    have one {z} (h : sigmaN n z ≠ none) : z.length = 1 := by
      unfold sigmaN at h
      split_ifs at h with a b c d
      · rw [a]; rfl
      · rw [b]; rfl
      · rw [c]; rfl
      · obtain ⟨i,-,-,e⟩ := d; rw [e]; rfl
      · exact (h rfl).elim
    exact e.eq_of_length ((one hy).trans (one hz).symm)

lemma ofW_un (r : URule) (x : Addr) (w : WPT) : ofW (.un r x w) = .un r x (ofW w) := rfl

lemma good_rho (m k : ℕ) : (ofW (rho m k)).WF ∧ (ofW (rho m k)).concl = (rho m k).concl :=
  ⟨ofW_wf (roots m k).wf,ofW_concl (roots m k).wf⟩

lemma rho_cov (m k : ℕ) : Cov (ofW (rho m k)) (ones m yy) (zed m k) [] := by
  induction k generalizing m with
  | zero =>
    intro l hl
    cases l with
    | nil => exact (tok_iff _ _).mpr (hasClq_ax _root_.id)
    | cons => exact hl.elim
  | succ k ih =>
    have w := (good_rho m (k+1)).1
    have w' : (FPT.mix (ofW (.ax (0::ones m yy) (qq m) (atomB m))) (ofW (rho (m+1) k))).WF := w.1
    intro l hl
    refine (tok_or₂ w).mpr ?_
    match l with
    | [] => exact hl.elim
    | false::l =>
      refine .inl ⟨_,rfl,(tok_mixL w' (by simp [ofW,Marked.embed,ofM,FPT.concl,axOp])).mpr ?_⟩
      cases l with
      | nil => exact (tok_iff _ _).mpr (hasClq_ax _root_.id)
      | cons => exact hl.elim
    | true::l =>
      refine .inr ⟨_,rfl,(tok_mixR w' ?_).mpr (ih (m+1) l hl)⟩
      rw [(good_rho _ _).2]
      change (rho (m+1) k).concl (ones (m+1) yy) ≠ none
      rw [(roots _ _).main]; simp

lemma rho_inside (m k i : ℕ) (h : i ≤ k) :
    Inside (RootCov (zed (m+i) (k-i))) (ofW (rho m k)) := by
  induction i generalizing m k with
  | zero => exact .root ⟨_,by rw [(good_rho _ _).2]; exact (roots _ _).main,rho_cov m k⟩
  | succ i ih =>
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
    have := ih (m+1) k (by omega)
    rw [show m+1+i = m+(i+1) by omega,← Nat.add_sub_add_right k 1 i] at this
    exact this.plug (.un .or₂ (ones m yy) (.mixR _ .hole))

lemma has_piN (hs : 1 ≤ s) : Has s (ofW (piN (2*s))) := by
  have := rho_inside 1 (2*s-1) s (by omega)
  rw [show 1+s = s+1 by omega,show 2*s-1-s = s-1 by omega] at this
  exact this.plug (.andR yy _ .hole)

lemma rho_prune {ι : Type} (m k : ℕ) (f : (ofW (rho m k)).Wire → ι) (S : Set Addr) (h : ones m yy ∈ S) :
    Full.prune (ofW (rho m k)) f S = .zero := by
  induction k generalizing m S with
  | zero => exact ite_eq_left (.inl h)
  | succ k ih =>
    have p (d : ℕ) (hd : d = 0 ∨ d = 1) : d::ones m yy ∈ pull S .or₂ (ones m yy) := by
      have : d::ones m yy ∈ Inputs .or₂ (ones m yy) := by
        rcases hd with rfl|rfl <;> simp [Inputs,URule.digits]
      simp only [pull,Set.mem_ofPred_eq,this,ite_true]; exact h
    have a : Full.prune (ofW (.ax (0::ones m yy) (qq m) (atomB m))) (f ∘ Sum.inl)
        (pull S .or₂ (ones m yy)) = .zero := ite_eq_left (.inl (p 0 (.inl rfl)))
    have b := ih (m+1) (f ∘ Sum.inr) (pull S .or₂ (ones m yy)) (p 1 (.inr rfl))
    change (Full.Part.join (Full.prune (ofW (.ax (0::ones m yy) (qq m) (atomB m))) (f ∘ Sum.inl) _)
      (Full.prune (ofW (rho (m+1) k)) (f ∘ Sum.inr) _)).rebuild _ _ _ = _
    rw [a,b]
    simp [Full.Part.join,Full.Part.rebuild,Full.Part.concl]

lemma prune_half {ι : Type} {x p q : Addr} {A : Formula} {m : ℕ} {Q : FPT} (hp : p ≠ 0::x) (hq : q ≠ 0::x)
    (f : (FPT.and x (.wk (0::x) A (.ax p q m)) Q).Wire → ι)
    (h : ∀ g : Q.Wire → ι, Full.prune Q g (force ∅ (1::x) True) = .zero) :
    ∃ j, Full.prune (.and x (.wk (0::x) A (.ax p q m)) Q) f ∅ = .tree (.ax p q m) j := by
  have a : Full.prune (.wk (0::x) A (.ax p q m)) (f ∘ Sum.inl) (force ∅ (0::x) (x ∈ (∅ : Set Addr))) =
      .tree (.ax p q m) (f ∘ Sum.inl) := ite_eq_right (by simp [force,hp,hq])
  refine ⟨f ∘ Sum.inl,?_⟩
  simp only [Full.prune]
  simp only [Full.prune] at a
  simp only [a,h]
  have c : (Full.Part.tree (.ax p q m) (f ∘ Sum.inl) : Full.Part ι).concl (0::x) = none := by
    simp [Full.Part.concl,FPT.concl,axOp,hp.symm,hq.symm]
  simp only [c,ite_true]
  rfl

lemma core_piN (n : ℕ) : excCore (ofW (piN n)) = .ax pp pn atomD := by
  obtain ⟨j,e⟩ := prune_half (x:=yy) (p:=pp) (q:=pn) (A:=lit atomE false) (m:=atomD)
    (Q:=ofW (rho 1 (n-1))) (by simp [pp,yy]) (by simp [pn,yy]) _root_.id
    fun g => rho_prune 1 (n-1) g _ (by simp [force,ones])
  have e : Full.prune (ofW (piN n)) _root_.id ∅ = .tree (.ax pp pn atomD) j := e
  simp only [excCore,Full.ε,Full.excise,e,Full.Part.proof,Option.getD_some]

/-- Tokens only over literals, and no covered disjunction inside. -/
lemma restore_none (Γ : ASeq) (l : List Addr) (u : FPT)
    (h : ∀ z G c, u.concl z = some G → Tok u z c → ∃ m b, G = lit m b)
    (k : ¬ Inside (RootCov (.disj A F)) u) : ¬ Inside (RootCov (.disj A F)) (Full.restore Γ l u) := by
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
    · obtain ⟨l,t⟩ := cov_ne hc
      obtain ⟨m,b,e⟩ := h' z _ _ hz t
      cases e
    · exact k i

lemma not_has_gc (hs : 2 ≤ s) (n : ℕ) : ¬ Has s (Full.gc (ofW (piN n))) := by
  obtain ⟨s,rfl⟩ : ∃ s', s = s'+2 := ⟨s-2,by omega⟩
  have h : ∀ z G c, (excCore (ofW (piN n))).concl z = some G → Tok (excCore (ofW (piN n))) z c →
      ∃ m b, G = lit m b := by
    rw [core_piN]
    intro z G c hz _
    simp only [FPT.concl,axOp] at hz
    split_ifs at hz <;> cases hz <;> exact ⟨_,_,rfl⟩
  refine restore_none _ _ _ h fun i => ?_
  rw [core_piN] at h i
  obtain ⟨z,hz,hc⟩ := inside_ax i
  obtain ⟨l,t⟩ := cov_ne hc
  obtain ⟨m,b,e⟩ := h z _ _ hz t
  cases e

theorem weak_hereditary : Hereditary InWeak where
  bare h := h.1
  sub C t h := by
    obtain ⟨m,k,w,e⟩ := h
    refine ⟨(Context.markFree_plug.mp m).2,?_⟩
    have T := tame_ofM w
    have W := (ofM_concl_wf w).2
    rw [← e] at T W
    clear e m
    have : Tame t ∧ t.WF := by
      induction C with
      | hole => exact ⟨T,W⟩
      | wk _ _ _ ih | mark _ _ ih => exact ih T W.1
      | un _ _ _ ih => exact ih T.1 W.1
      | andL _ _ _ ih | mixL _ _ ih => exact ih T.1 W.1
      | andR _ _ _ ih | mixR _ _ ih => exact ih T.2 W.2.1
    obtain ⟨m,a,b⟩ := tame_lift this.1 this.2
    exact ⟨m,a,b.symm⟩

lemma InWeak.tame (h : InWeak t) : Tame t := by
  obtain ⟨-,m,w,rfl⟩ := h; exact tame_ofM w

end TheoremN

open TheoremN in
/-- c8. Theorem N for the original family. -/
theorem c8 : Qc8 := by
  intro 𝓜
  let s := sizeBound 𝓜
  have two : 2 ≤ s := (by omega : 2 ≤ 4).trans (four_le 𝓜)
  have pr := piN_proves (n:=2*s) (by omega)
  have g : Weak.WGood (piN (2*s)) := ⟨pr.1,by rw [pr.2.1]; exact pr.2.2⟩
  refine ⟨s,by omega,pr,?_,(Weak.lemmaG .hole g).2,fun h => ?_⟩
  · have := Weak.gc_proves g
    rwa [pr.2.1] at this
  · rw [← Weak.Full.gc_ofW g] at h
    refine not_has_gc two _ ((invariant_path (I:=Has s) (fun ha hb e => ?_) h).mp (has_piN (by omega)))
    have st := move_brepIso weak_hereditary le_rfl ha.2 hb.2 e
    exact ⟨step two st ha.1 hb.1 (InWeak.tame hb.2),step two st.symm hb.1 ha.1 (InWeak.tame ha.2)⟩

end PWS.LKStar.G12
