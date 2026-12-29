import ProofsWithoutSyntax.LKStarAgreementFork

/-!
# Example 15: all runs of McKinley's reductions

Every cut-free net that the reductions reach is the net with six links, whatever subnet the
contraction copies.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley.Example15

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks left right
open PWS.LKStar.Compound hiding Cut
open PWS.LKStar.McKinley.Colour (Ty Has HasS Of)
open PWS.LKStar.McKinley.Tinted
open Perm (Val andVal Addr ASeq NetAt)
open Compound.Cell
open Gentzen (Shuffle)
open Compound.Examples (port board)

/-- Two sound rows of one proof: the second renames the wires of the first. -/
theorem renamed {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l₀ l : Rows} (v₀ : View X zs l₀)
    (v : View X zs l) (hi : Perm.Incomp Γ) (e : Enumerates Γ zs) (s₀ : Sound l₀) (s : Sound l) :
    ∃ g : ℕ → ℕ, l = tag g l₀ := by
  obtain ⟨φ,ψ,iφ,-,h⟩ := view_names v v₀ hi e s s₀
  obtain ⟨f,hf⟩ := iφ.hasLeftInverse
  refine ⟨f ∘ ψ,?_⟩
  have h := congrArg (tag f) h
  simp only [tag,List.map_map] at h ⊢
  rw [show Cell.rename (f ∘ ψ) = Cell.rename f ∘ Cell.rename (ι:=ℕ) ψ from
    funext fun x => (rename_twice ψ f x).symm,← h]
  rw [List.map_congr_left (g:=id) fun x _ => ?_,List.map_id]
  change (x.rename φ).rename f = x
  rw [rename_twice,show f ∘ φ = id from funext hf]
  cases x with
  | gap => rfl
  | hit v => exact congrArg (fun t => Cell.hit ⟨v.1,t⟩) (tree_rename_self v.1 v.2)

lemma root_types {χ : ℕ → ℕ} {x : Slot} (h : RootOK χ x) :
    (x.ty = lit 0 false → HasS χ tyL x) ∧
    (x.ty = conj (lit 1 false) (lit 1 false) → HasS χ tyT x ∧
      ∀ v, x = .hit v → Thin χ v.1 v.2 ∧ Slim True v.1 v.2) ∧
    (x.ty = conj PP QP → HasS χ tyD x) := by
  rcases h with ⟨t,h⟩|⟨t,h⟩|⟨t,h⟩ <;> rw [t]
  · exact ⟨fun _ => h,(fun e => by cases e),fun e => by cases e⟩
  · exact ⟨(fun e => by cases e),fun _ => h,fun e => by cases e⟩
  · exact ⟨(fun e => by cases e),(fun e => by cases e),fun _ => h⟩

lemma fit_twin {χ : ℕ → ℕ} {x : Slot} (t : x.ty = conj (lit 1 false) (lit 1 false)) (h : HasS χ tyT x)
    (k : ∀ v, x = .hit v → Thin χ v.1 v.2 ∧ Slim True v.1 v.2) : Fit (.hit (twin 4 3)) x := by
  cases x with
  | gap => exact .empty (congrArg gap t)
  | hit v =>
    obtain ⟨A,T⟩ := v
    obtain rfl : A = _ := t
    obtain ⟨th,sl⟩ := k _ rfl
    refine .on ⟨fun w m => ⟨_,Multiset.mem_singleton_self _,?_,?_⟩,fun _ => (sl.2 trivial).le⟩
    all_goals
      obtain ⟨_,a,b⟩ := h.has _ rfl w m
      obtain ⟨c,d⟩ := th w m
    · refine (c.resolve_left fun c => ?_).le
      obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty w.1)
      exact (c i hi).1 (a i hi)
    · refine (d.resolve_left fun d => ?_).le
      obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Expansion.nonempty w.2)
      exact (d i hi).2 (b i hi)

lemma slim_lean {A : Formula} {t : Tree ℕ A} (h : Slim False A t) : Lean A t := by
  induction A with
  | lit => exact fun e => (h e).le
  | conj A B i j => exact fun w m => ⟨i (h.1 w m).1,j (h.1 w m).2⟩
  | disj A B i j =>
    cases t with
    | left => exact i h
    | right => exact j h
    | both => exact ⟨i h.1,j h.2⟩

lemma wires_apart (i j c k' l' o m n' z : ℕ) {l : Rows}
    (pl : ([.hit (three i j c),.hit (twin l' k')] : Rows).Perm l)
    (h : Sound (.hit (cutX i j c k' l') :: l)) (k : Sound [.hit (cutY o m n' z),.hit (dee o m n' z)])
    (d : Disjoint (ends (.hit (cutX i j c k' l') :: l)) (ends [.hit (cutY o m n' z),.hit (dee o m n' z)])) :
    [i,j,k',l',c,o,m,n',z].Nodup := by
  have el : ends l = [i,j,c,l',k'].map fun x => (x,false) := by
    have : ends l = ends [.hit (three i j c),.hit (twin l' k')] := (bag_perm (pl.filterMap Cell.val)).symm
    rw [this]
    refine (ends_hits [three i j c,twin l' k']).trans ?_
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,toks_three,toks_twin]
    rfl
  have ey : (Cell.hit (cutY o m n' z) : Slot).draw.support = [o,m,n',z].map fun x => (x,false) := by
    change (cutY o m n' z).toks = _
    rw [cutY,toks_or,toks_tee,Smaller.toks_atom]; rfl
  have a := h.nd
  have b := k.nd
  rw [ends_cons] at a b
  have a := (Multiset.nodup_add.mp a).2.1
  have b := (Multiset.nodup_add.mp b).1
  rw [el] at a
  rw [ey] at b
  have a := (Multiset.coe_nodup.mp a).of_map
  have b := (Multiset.coe_nodup.mp b).of_map
  have c' : ∀ x ∈ [i,j,c,l',k'], ∀ y ∈ [o,m,n',z], x ≠ y := by
    rintro x hx y hy rfl
    refine Multiset.disjoint_left.mp d (?_ : (x,false) ∈ _) ?_
    · rw [ends_cons,el]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_coe.mpr (List.mem_map_of_mem hx)))
    · rw [ends_cons,ey]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hy)))
  have a' : [k',l',c,j,i].Nodup := List.nodup_reverse.mpr a
  have p : [i,j,k',l',c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,
      List.nodup_nil,and_true] at a a' ⊢
    simp only [a,a',not_false_eq_true,and_true]
  exact List.nodup_append.mpr ⟨p,b,fun x hx y hy => c' x (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto) y hy⟩

/-- Every result of McKinley's reductions on Example 15 is the net with six links. -/
theorem reached_six {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} (vX : View X (port :: zs) first)
    (vY : View Y (port :: ws) second) (h : Reaches port port X Y Z) :
    ∃ t : ℕ → ℕ, Function.Injective t ∧ View Z (zs ++ ws) (tag t six) := by
  obtain ⟨pX,eX,-⟩ := posX.target
  obtain ⟨pY,eY,-⟩ := posY.target
  obtain ⟨us,vs,a,b,l,m,r,e,d,p,q,h,k,n,s,v⟩ := h
  obtain ⟨σ,hσ⟩ := Derivation.tails_perm eX e
  obtain rfl := eq_singleton (Derivation.tails_perm eY d)
  subst hσ
  have vX' : View X (port :: σ.act zs) (.hit (cutX 0 1 2 3 4) :: σ.act [.hit (three 0 1 2),.hit (twin 4 3)]) :=
    Derivation.view_act vX (.keep σ)
  have sX' : Sound (.hit (cutX 0 1 2 3 4) :: σ.act [.hit (three 0 1 2),.hit (twin 4 3)]) :=
    first_sound.perm ((σ.perm _).cons _)
  obtain ⟨g,hg⟩ := renamed vX' p pX.inc e sX' h
  obtain ⟨g',hg'⟩ := renamed vY q pY.inc eY second_sound k
  obtain ⟨ea,el⟩ := List.cons.inj hg
  obtain ⟨eb,em⟩ := List.cons.inj hg'
  obtain rfl : a = cutX (g 0) (g 1) (g 2) (g 3) (g 4) := Cell.hit.inj ea
  obtain rfl : b = cutY (g' 5) (g' 6) (g' 7) (g' 8) := Cell.hit.inj eb
  have em : m = [.hit (dee (g' 5) (g' 6) (g' 7) (g' 8))] := em
  have el : l = σ.act [.hit (three (g 0) (g 1) (g 2)),.hit (twin (g 4) (g 3))] := by
    rw [el]; exact Shuffle.map σ _ _
  have pl : ([.hit (three (g 0) (g 1) (g 2)),.hit (twin (g 4) (g 3))] : Rows).Perm l := el ▸ σ.perm _
  subst em
  have good := McKinley.start_good (a:=cutX (g 0) (g 1) (g 2) (g 3) (g 4))
    (b:=cutY (g' 5) (g' 6) (g' 7) (g' 8)) rfl h k n
  have so := (s.good good).sound
  have nd : [g 0,g 1,g 3,g 4,g 2,g' 5,g' 6,g' 7,g' 8].Nodup :=
    wires_apart (g 0) (g 1) (g 2) (g 3) (g 4) _ _ _ _ pl h k n
  let W : Wires := ⟨g 0,g 1,g 3,g 4,g 2,g' 5,g' 6,g' 7,g' 8,nd⟩
  have cl : Tinted.Closed W ⟨[⟨cutX (g 0) (g 1) (g 2) (g 3) (g 4),cutY (g' 5) (g' 6) (g' 7) (g' 8)⟩],
      l ++ [.hit (dee (g' 5) (g' 6) (g' 7) (g' 8))]⟩ := by
    refine ⟨.inl rfl,List.mem_append_right _ List.mem_cons_self,fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx|hx
    · have hx := pl.mem_iff.mpr hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · refine .inr (.inr ⟨_,rfl,fun q hq => ?_⟩)
        have : q = g 1 ∨ q = g 0 ∨ q = g 2 := by simpa [contract,Expansion.plus,Expansion.one] using hq
        exact this.elim (fun h => .inr (.inl h)) fun h => h.imp id fun h => .inr (.inl h)
      · exact .inr (.inl rfl)
    · exact .inl (List.mem_singleton.mp hx)
  obtain ⟨set,χ,-,hr⟩ := all_coloured cl s
  have types : Compound.ctx r = σ.act [lit 0 false,conj (lit 1 false) (lit 1 false)] ++ [conj PP QP] := by
    have c : Compound.ctx r = Compound.ctx (l ++ [.hit (dee (g' 5) (g' 6) (g' 7) (g' 8))]) := by
      clear * - s
      generalize hN : (⟨[],r⟩ : State ℕ) = N at s
      have : ctx N.roots = Compound.ctx (l ++ [.hit (dee (g' 5) (g' 6) (g' 7) (g' 8))]) := by
        clear hN
        induction s with
        | refl => rfl
        | tail _ t ih => exact t.conclusion.trans ih
      rw [← hN] at this; exact this
    rw [c,el,Compound.ctx_app]
    exact congrArg (· ++ _) (Shuffle.map σ Cell.ty _)
  obtain ⟨r₁,r₂,rfl,h₁,h₂⟩ := List.map_eq_append_iff.mp types
  have len : (σ.act zs).length = r₁.length := by
    have := congrArg List.length h₁
    rw [List.length_map,← (σ.perm _).length_eq] at this
    exact (σ.perm zs).length_eq.symm.trans this.symm
  have w' := Derivation.view_act v (Derivation.beside σ.rev (σ.act zs).length .nil)
  rw [Derivation.beside_act _ _ _ _ rfl,Derivation.beside_act _ _ _ _ len.symm,Shuffle.rev_act] at w'
  have pp : (r₁ ++ r₂).Perm (σ.rev.act r₁ ++ r₂) := (σ.rev.perm r₁).append_right _
  have so' : Sound (σ.rev.act r₁ ++ r₂) := so.perm pp
  have c₁ : (σ.rev.act r₁).map Cell.ty = [lit 0 false,conj (lit 1 false) (lit 1 false)] := by
    rw [Shuffle.map,h₁,Shuffle.rev_act]
  have hr' : ∀ x ∈ σ.rev.act r₁ ++ r₂, RootOK χ x ∧ ∀ v, x = .hit v → SlimV False v := fun x hx =>
    ⟨hr x (pp.mem_iff.mpr hx),fun v e => set.2 v (live_mem.mpr (e ▸ pp.mem_iff.mpr hx))⟩
  generalize σ.rev.act r₁ = p' at w' so' c₁ hr'
  obtain ⟨x₁,p₁,rfl,t₁,c'⟩ := List.map_eq_cons_iff.mp c₁
  obtain ⟨x₂,p₂,rfl,t₂,c'⟩ := List.map_eq_cons_iff.mp c'
  obtain rfl := List.map_eq_nil_iff.mp c'
  obtain ⟨x₃,p₃,rfl,t₃,c'⟩ := List.map_eq_cons_iff.mp h₂
  obtain rfl := List.map_eq_nil_iff.mp c'
  have o₁ := (root_types (hr' x₁ (by simp)).1).1 t₁
  have o₂ := (root_types (hr' x₂ (by simp)).1).2.1 t₂
  have o₃ := (root_types (hr' x₃ (by simp)).1).2.2 t₃
  obtain ⟨t,it,ht⟩ := six_of so' t₁ t₂ t₃ o₁ o₂.1 o₃ (fit_twin t₂ o₂.1 o₂.2)
    fun v e => slim_lean ((hr' x₃ (by simp)).2 v e)
  exact ⟨t,it,ht ▸ w'⟩

lemma Reaches.iso {i j : Addr} {Γ Δ Ω : ASeq} {X : Annals Γ} {Y : Annals Δ} {Z Z' : Annals Ω}
    (h : Reaches i j X Y Z) (k : Z.toData.Iso Z'.toData) : Reaches i j X Y Z' := by
  obtain ⟨us,vs,a,b,l,m,r,e,d,p,q,h,c,n,s,v⟩ := h
  exact ⟨us,vs,a,b,l,m,r,e,d,p,q,h,c,n,s,v.map k⟩

/-- Example 15. The two inputs are Mix-free. McKinley's reductions, with any subnet in the
contraction, and G8b have the same results: the proofs isomorphic to the net with six links. -/
theorem same_result : ∃ (X : Annals Γ) (Y : Annals Δ) (Z : Annals Ω),
    View X (port :: zs) first ∧ View Y (port :: ws) second ∧ View Z (zs ++ ws) six ∧
    Atomic.StrongAt X 0 ∧ Atomic.StrongAt Y 0 ∧ Nat.card Z.W = 12 ∧
    (∀ Z' : Annals Ω, Reaches port port X Y Z' ↔ Z'.toData.Iso Z.toData) ∧
    ∀ (f : Compound.Frame Γ Δ Ω port port F) (Z' : Annals Ω),
      Compound.Reduce f X Y Z' ↔ Z'.toData.Iso Z.toData := by
  obtain ⟨X,Y,Z,vX,vY,vZ,a,b,r,c,h⟩ := one_result
  obtain ⟨pZ,eZ,-⟩ := posZ.target
  refine ⟨X,Y,Z,vX,vY,vZ,a,b,c,fun Z' => ⟨fun k => ?_,fun i => Reaches.iso r (iso_symm i)⟩,h⟩
  obtain ⟨t,it,v⟩ := reached_six vX vY k
  exact v.iso (view_tag pZ.inc eZ vZ six_links.2.1 it)

end PWS.LKStar.McKinley.Example15
