import ProofsWithoutSyntax.LKStarG12Settle

/-!
# b4 · An unmarked tensor after the sweeps of its premises

The two results are joined at their first roots, their other rows return to their places, and the vertices
without skew lifts are removed.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Program.Check

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar (Path Token Graph)
open PWS.LKStar.Units (Formula Seq)
open PWS.LKStar.Units.Structural.Compound (Cell Rows Slot Cut Safe ctx blanks ends live Sound ctx_app ctx_cons
  ctx_blanks ctx_tag tag tag_app tag_cons AddCell Sweep forest Marks Route stay stay_false quiet Fold even odd Rejoin Spin)
open PWS.LKStar.Units.Structural.Derivation (Figure Drawn Named)
open PWS.LKStar.Units.Structural.Perm (Val andVal)

variable {p q r g g' G : Sheet} {l l' f D D' : Rows} {z₀ x' y' : Slot} {x y : Val ℕ} {R : Cut} {w I J : List ℕ}
  {Q Q' : ℕ → Slot} {j : ℕ}

/-! ## Places -/

lemma place_path (K U : List ℕ) (k : ℕ) : (place K U k).2 = [] := by
  unfold place; split <;> rfl

/-- A row and its place have the same formula. -/
lemma place_type {K U : List ℕ} {P Q : ℕ → Slot} {C D : Rows} (s : ∀ t ∈ U, t ∈ K ∧ (P t).ty = (Q t).ty)
    (e : ctx C = ctx D) (r : ℕ) :
    (ctx (K.map P ++ C))[(place K U r).1]? = (ctx (U.map Q ++ D))[r]? := by
  unfold place
  rcases Nat.lt_or_ge r U.length with h|h
  · rw [List.getElem?_eq_getElem h]
    obtain ⟨a,b⟩ := s _ (List.getElem_mem h)
    have q := List.idxOf_lt_length_iff.mpr a
    change (ctx (K.map P ++ C))[K.idxOf U[r]]? = _
    rw [ctx_app,ctx_app,List.getElem?_append_left (by simpa [ctx] using q),
      List.getElem?_append_left (by simpa [ctx] using h)]
    simp [ctx,h,q,b]
  · rw [List.getElem?_eq_none h]
    change (ctx (K.map P ++ C))[K.length + (r - U.length)]? = _
    rw [ctx_app,ctx_app,List.getElem?_append_right (by simp [ctx]),List.getElem?_append_right (by simpa [ctx] using h),e]
    simp [ctx]

/-! ## The joined figures -/

/-- The places that the program gives to the roots of the joined proofs. The first one has n roots. -/
def seat (K U V : List ℕ) (z n k : ℕ) : Place :=
  if k = 0 then (K.idxOf z,[false])
  else if k < n then place K U (k-1)
  else if k = n then (K.idxOf z,[true])
  else place K V (k - n - 1)

/-- The same roots after the tensor. -/
def gather (K U V : List ℕ) (z N : ℕ) : ℕ → ℕ
  | 0 => K.idxOf z
  | a+1 => if a < N then (place K U a).1 else (place K V (a - N)).1

lemma enter_zero_iff {b : Bool} {n : ℕ} {s : ℕ × Path} : (Derivation.enter b n s).1 = 0 ↔ s.1 = 0 := by
  obtain ⟨i,σ⟩ := s
  cases i <;> simp [Derivation.enter]

lemma beside_fuse {K U V : List ℕ} {z N : ℕ} (s : List Formula) (hN : g.seq.length = N + 1)
    (low : ∀ u ∈ g.vs, g.root u < g.seq.length) :
    (((fig g).fuse N (fig g')).move fun t => (gather K U V z N t.1,t.2)).Iso
      (fig ((Sheet.beside true g g').route s (seat K U V z g.seq.length))) := by
  refine ⟨sides true g g',?_,sides_same true g g' (· = 0) _ _,?_⟩
  · rintro (u|u) (v|v)
    · exact Iff.rfl
    · change ((Derivation.enter false 0 (g.site u.1)).1 = 0 ∧ (Derivation.enter true N (g'.site v.1)).1 = 0) ↔
        (true && g.root u.1 == 0 && g'.root v.1 == 0) = true
      rw [enter_zero_iff,enter_zero_iff]
      simp [Sheet.root]
    · change ((Derivation.enter false 0 (g.site v.1)).1 = 0 ∧ (Derivation.enter true N (g'.site u.1)).1 = 0) ↔
        (true && g'.root u.1 == 0 && g.root v.1 == 0) = true
      rw [enter_zero_iff,enter_zero_iff]
      simp [Sheet.root,and_comm]
    · exact Iff.rfl
  · rintro (u|u)
    · have lo := low u.1 u.2
      change Sheet.move (seat K U V z g.seq.length) (g.site u.1) =
        (gather K U V z N (Derivation.enter false 0 (g.site u.1)).1,(Derivation.enter false 0 (g.site u.1)).2)
      change (g.site u.1).1 < _ at lo
      generalize g.site u.1 = s at lo ⊢
      obtain ⟨i,σ⟩ := s
      cases i with
      | zero => rfl
      | succ i =>
        have a : i < N := by have : i + 1 < _ := lo; omega
        have e : seat K U V z g.seq.length (i+1) = place K U i := by
          unfold seat; rw [if_neg (by omega),if_pos (by omega)]; rfl
        change ((seat K U V z g.seq.length (i+1)).1,(seat K U V z g.seq.length (i+1)).2 ++ σ) =
          (if 0 + i < N then (place K U (0+i)).1 else (place K V (0 + i - N)).1,σ)
        rw [e,place_path,if_pos (by omega),Nat.zero_add]; rfl
    · change Sheet.move (seat K U V z g.seq.length) (Sheet.move (fun k => (g.seq.length + k,[])) (g'.site u.1)) =
        (gather K U V z N (Derivation.enter true N (g'.site u.1)).1,(Derivation.enter true N (g'.site u.1)).2)
      generalize g'.site u.1 = s
      obtain ⟨i,σ⟩ := s
      cases i with
      | zero =>
        have e : seat K U V z g.seq.length (g.seq.length + 0) = (K.idxOf z,[true]) := by
          unfold seat; rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
        change ((seat K U V z g.seq.length (g.seq.length+0)).1,(seat K U V z g.seq.length (g.seq.length+0)).2 ++ σ) = _
        rw [e]; rfl
      | succ i =>
        have e : seat K U V z g.seq.length (g.seq.length + (i+1)) = place K V i := by
          unfold seat; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
          congr 1; omega
        change ((seat K U V z g.seq.length (g.seq.length+(i+1))).1,
          (seat K U V z g.seq.length (g.seq.length+(i+1))).2 ++ σ) =
            (if N + i < N then (place K U (N+i)).1 else (place K V (N + i - N)).1,σ)
        rw [e,place_path,if_neg (by omega),Nat.add_sub_cancel_left]; rfl

/-! ## The tensor -/

theorem tensor_join (c : Around R z₀ f) (hf : ctx f = r.seq.eraseIdx j) (hl : ctx l = p.seq) {z n : ℕ}
    {A B : List ℕ} (hz : l[z]? = some (.hit (andVal x y)))
    (pm : (z :: (A ++ B)).Perm (List.range l.length)) (nz : z ∉ w)
    (h : SweptHead R z₀ f l w A (.hit x) x' Q D g) (h' : SweptHead R z₀ f l w B (.hit y) y' Q' D' g')
    (st : Sheet.settle n ((Sheet.beside true g g').route (goal p.seq w r j)
      (seat (unmarked p.seq.length w) (free w A) (free w B) z g.seq.length)) = some G) :
    Swept R z₀ f l w G := by
  obtain ⟨s,d⟩ := h
  obtain ⟨s',d'⟩ := h'
  have lp : p.seq.length = l.length := by rw [← hl]; simp [ctx]
  rw [lp] at st
  have nd : (z :: (A ++ B)).Nodup := pm.nodup_iff.mpr List.nodup_range
  obtain ⟨zn,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨nA,nB,ap⟩ := List.nodup_append.mp nd'
  have zA : z ∉ A := fun h => zn (List.mem_append_left _ h)
  have zB : z ∉ B := fun h => zn (List.mem_append_right _ h)
  obtain ⟨t₁,tD,so₁⟩ := s.safe c.safe Around.back c.sound
  obtain ⟨t₂,tD',so₂⟩ := s'.safe c.safe Around.back c.sound
  rw [stay_false,stay_marks,ctx_cons,ctx_cons,List.cons.injEq] at t₁ t₂
  obtain ⟨z₁,p₁,C,a,b,c',g₁,S,ha,hb,hc,hg,rfl,F⟩ := Rejoin.total x' y' ((free w A).map Q) ((free w B).map Q')
    (tD.trans tD'.symm)
  have T : Sweep forest R z₀.ty.dual z₀ f ((.hit (andVal x y),false) :: (marks l w A ++ marks l w B))
      (z₁ :: (a ++ c')) C := .tensor s s' ⟨a,b,c',g₁,S,ha,hb,hc,hg,rfl,F⟩
  have la : (free w A).length = a.length := by
    have := congrArg List.length ha; simpa [ctx] using this.symm
  have lc : (free w B).length = c'.length := by
    have := congrArg List.length hc; simpa [ctx] using this.symm
  have fA := free_nodup (w:=w) nA
  have fB := free_nodup (w:=w) nB
  let P : ℕ → Slot := fun t => if t = z then z₁ else if t ∈ A then look (free w A) a t else look (free w B) c' t
  have PA : ∀ t ∈ free w A, P t = look (free w A) a t := fun t m => by
    have h := (mem_free.mp m).1
    change (if t = z then _ else if t ∈ A then _ else _) = _
    rw [if_neg (by rintro rfl; exact zA h),if_pos h]
  have PB : ∀ t ∈ free w B, P t = look (free w B) c' t := fun t m => by
    have h := (mem_free.mp m).1
    change (if t = z then _ else if t ∈ A then _ else _) = _
    rw [if_neg (by rintro rfl; exact zB h),if_neg fun h' => ap t h' t h rfl]
  have Pz : P z = z₁ := if_pos rfl
  have mA : (free w A).map P = a := (List.map_congr_left PA).trans (look_map fA la)
  have mB : (free w B).map P = c' := (List.map_congr_left PB).trans (look_map fB lc)
  have T' : Sweep forest R z₀.ty.dual z₀ f (marks l w (z :: (A ++ B))) ((free w (z :: (A ++ B))).map P) C := by
    rw [marks_free nz,marks_app,free_free nz,free_app,List.map_cons,List.map_append,mA,mB,Pz,
      row_of hz]
    exact T
  have T'' := sweep_perm c T' pm
  have gs := goal_seq c hf hl T''
  have zK : z ∈ unmarked l.length w :=
    mem_free.mpr ⟨pm.mem_iff.mp List.mem_cons_self,nz⟩
  have inA : ∀ t ∈ free w A, t ∈ unmarked l.length w := fun t m => mem_free.mpr
    ⟨pm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_free.mp m).1)),(mem_free.mp m).2⟩
  have inB : ∀ t ∈ free w B, t ∈ unmarked l.length w := fun t m => mem_free.mpr
    ⟨pm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_free.mp m).1)),(mem_free.mp m).2⟩
  have E := Drawn.tensor (x:=x') (y:=y') (l:=(free w A).map Q ++ D) (m:=(free w B).map Q' ++ D')
    d.drawn d'.drawn so₁ so₂ (by rw [tag_app,tag_app]; exact S)
  have N₁ : g.seq.length = ((free w A).map Q ++ D).length + 1 := by rw [← d.seq]; simp [ctx]
  have Nb : ((free w A).map Q ++ D).length = (free w A).length + b.length := by
    have := congrArg List.length hb
    simp only [ctx,List.length_map,List.length_append] at this ⊢; omega
  have eC : ctx C = ctx D := F.types.1.trans hb
  have se := Seated.fuse (seated_rows d.drawn so₁) (seated_rows d'.drawn so₂)
  have len : (ctx ((free w A).map Q ++ D)).length = ((free w A).map Q ++ D).length := by simp [ctx]
  rw [List.length_map Cell.ty] at se
  change Seated (.conj x'.ty y'.ty :: (ctx ((free w A).map Q ++ D) ++ ctx ((free w B).map Q' ++ D'))) _ at se
  generalize hN : ((free w A).map Q ++ D).length = N at *
  have tyA : ∀ t ∈ free w A, (P t).ty = (Q t).ty := by
    have := ha
    rw [← mA,ctx,ctx,List.map_map,List.map_map] at this
    exact List.map_inj_left.mp this
  have tyB : ∀ t ∈ free w B, (P t).ty = (Q' t).ty := by
    have := hc
    rw [← mB,ctx,ctx,List.map_map,List.map_map] at this
    exact List.map_inj_left.mp this
  have re : Renames (.conj x'.ty y'.ty :: (ctx ((free w A).map Q ++ D) ++ ctx ((free w B).map Q' ++ D')))
      (goal p.seq w r j) ((fig g).fuse N (fig g'))
      (fun t => (gather (unmarked l.length w) (free w A) (free w B) z N t.1,t.2))
      (gather (unmarked l.length w) (free w A) (free w B) z N) := by
    refine ⟨fun u => rfl,fun u => ?_⟩
    obtain ⟨E',e,_⟩ := se.leaf u
    rw [e,← gs]
    generalize ((Figure.fuse N (fig g) (fig g')).spot u).1 = i at e ⊢
    cases i with
    | zero =>
      obtain rfl := Option.some.inj e
      have q := place_type (K:=unmarked l.length w) (U:=[z]) (P:=P) (Q:=P) (C:=C) (D:=C)
        (fun t m => by obtain rfl := List.mem_singleton.mp m; exact ⟨zK,rfl⟩) rfl 0
      refine Eq.trans q ?_
      change some (P z).ty = _
      rw [Pz,S.types.1]; simp
    | succ i =>
      change (ctx ((free w A).map Q ++ D) ++ ctx ((free w B).map Q' ++ D'))[i]? = some E' at e
      change (ctx ((unmarked l.length w).map P ++ C))[if i < N then _ else _]? = _
      split_ifs with q
      · rw [place_type (Q:=Q) (D:=D) (fun t m => ⟨inA t m,tyA t m⟩) eC i,← e,List.getElem?_append_left (by omega)]
      · rw [place_type (Q:=Q') (D:=D') (fun t m => ⟨inB t m,tyB t m⟩) (eC.trans (tD.trans tD'.symm)) (i-N),← e,
          List.getElem?_append_right (by omega),len]
  let Z : List Mail := (.inl z,[],z₁.draw) :: (block (free w A) id (fun _ => []) (look (free w A) a) b ++
    block (free w B) id (fun _ => []) (look (free w B) c') g₁)
  have dr : (Z.map fun e => e.2.2) = (z₁ :: (a ++ b ++ (c' ++ g₁))).map Cell.draw := by
    change z₁.draw :: (List.map _ (_ ++ _)) = _
    rw [List.map_append,block_draw,block_draw,look_map fA la,look_map fB lc,← List.map_append]; rfl
  rw [← dr] at E
  have lz : (block (free w A) id (fun _ => []) (look (free w A) a) b).length = N := by
    rw [block_length]; exact Nb.symm
  obtain ⟨f₁,f₂⟩ := fold_length F
  have M := drawn_gather (K:=unmarked l.length w) (R:=P) (D:=C)
    (k:=fun t => (gather (unmarked l.length w) (free w A) (free w B) z N t.1,t.2)) E (free_nodup List.nodup_range)
    ?_ ?_ ?_ ?_ ?_
  · have low : ∀ u ∈ g.vs, g.root u < g.seq.length := fun u m => by
      have := d.low m
      rw [N₁]; simp only [List.length_cons] at this ⊢; omega
    have iso := (core_move se re).trans ((beside_fuse (g:=g) (g':=g') (K:=unmarked l.length w)
      (U:=free w A) (V:=free w B) (z:=z) (goal p.seq w r j) N₁ low).core (goal p.seq w r j))
    have cl := closed_beside (b:=true) d.closed d'.closed
    obtain ⟨q₁,q₂,q₃⟩ := settle_core (placed_of (g:=(Sheet.beside true g g').route (goal p.seq w r j)
      (seat (unmarked l.length w) (free w A) (free w B) z g.seq.length)) cl ((se.move re).iso
        (beside_fuse (goal p.seq w r j) N₁ low))) st
    exact swept_intro c hf hl pm T' q₁ q₂ (M.map (iso.trans q₃))
  · intro n a' ρ G' σ e
    cases n with
    | zero =>
      obtain ⟨rfl,rfl,rfl⟩ : .inl z = a' ∧ [] = ρ ∧ z₁.draw = G' := by simpa [Z] using e
      rfl
    | succ n =>
      change (block _ _ _ _ _ ++ block _ _ _ _ _)[n]? = _ at e
      change ((if n < N then (place _ (free w A) n).1 else (place _ (free w B) (n-N)).1),σ) = _
      rcases Nat.lt_or_ge n N with q|q
      · rw [List.getElem?_append_left (by omega)] at e
        obtain ⟨a₁,rfl⟩ := place_block (K:=unmarked l.length w) e
        rw [if_pos q,a₁]; rfl
      · rw [List.getElem?_append_right (by omega),lz] at e
        obtain ⟨a₁,rfl⟩ := place_block (K:=unmarked l.length w) e
        rw [if_neg (Nat.not_lt.mpr q),a₁]; rfl
  · intro t ρ G' m
    rcases List.mem_cons.mp m with m|m
    · obtain ⟨m₁,m₂⟩ := Prod.mk.inj m
      obtain ⟨-,rfl⟩ := Prod.mk.inj m₂
      obtain rfl := Sum.inl.inj m₁
      rw [Pz]; exact ⟨zK,.refl _⟩
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,o,rfl,rfl,rfl⟩ := block_left.mp m
      exact ⟨inA i o,by rw [id,PA i o]; exact .refl _⟩
    · obtain ⟨i,o,rfl,rfl,rfl⟩ := block_left.mp m
      exact ⟨inB i o,by rw [id,PB i o]; exact .refl _⟩
  · intro t m
    refine .one ?_
    obtain ⟨m₁,m₂⟩ := mem_free.mp m
    rcases List.mem_cons.mp (pm.mem_iff.mpr m₁) with rfl|m₃
    · rw [Pz]; exact List.mem_cons_self
    refine List.mem_cons_of_mem _ ?_
    rcases List.mem_append.mp m₃ with m₃|m₃
    · have o := mem_free.mpr ⟨m₃,m₂⟩
      rw [PA t o]
      exact List.mem_append_left _ (block_left.mpr ⟨t,o,rfl,rfl,rfl⟩)
    · have o := mem_free.mpr ⟨m₃,m₂⟩
      rw [PB t o]
      exact List.mem_append_right _ (block_left.mpr ⟨t,o,rfl,rfl,rfl⟩)
  · intro i ρ G' m
    rcases List.mem_cons.mp m with m|m
    · cases (Prod.mk.inj m).1
    rcases List.mem_append.mp m with m|m
    · obtain ⟨_,x,e,rfl⟩ := block_right.mp m
      have q : i < g₁.length := by
        rw [f₂,← f₁]; exact (List.getElem?_eq_some_iff.mp e).1
      obtain ⟨z,a,b⟩ := fold_get' F e (List.getElem?_eq_getElem q)
      exact ⟨z,a,(Under.add b).1⟩
    · obtain ⟨_,x,e,rfl⟩ := block_right.mp m
      have q : i < b.length := by
        rw [f₁,← f₂]; exact (List.getElem?_eq_some_iff.mp e).1
      obtain ⟨z,a,b⟩ := fold_get' F (List.getElem?_eq_getElem q) e
      exact ⟨z,a,(Under.add b).2⟩
  · intro i x e
    obtain ⟨a,b,h₁,h₂,o⟩ := fold_get F e
    exact .add o (.one (List.mem_cons_of_mem _ (List.mem_append_left _ (block_right.mpr ⟨rfl,a,h₁,rfl⟩))))
      (.one (List.mem_cons_of_mem _ (List.mem_append_right _ (block_right.mpr ⟨rfl,b,h₂,rfl⟩))))

end PWS.LKStar.Units.Structural.Program.Check
