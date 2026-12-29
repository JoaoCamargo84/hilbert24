import ProofsWithoutSyntax.LKStarG11CutRead

/-!
# G8b on Example 15

All results of G8b are isomorphic to the net with six links that McKinley's reductions reach.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Compound.Examples (port)
open Perm (Val Addr ASeq NetAt andVal)
open Compound.Cell

namespace Example15

variable {χ : ℕ → ℕ} {n : ℕ}

/-! ## The kinds of the two ports -/

def kindI : Kind (conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) :=
  .conj (n:=2) (fun j => .disj (.lit (if j = 0 then {1} else ∅)) (.lit (if j = 0 then ∅ else {2})))
    fun j => .lit (if j = 0 then {1} else {2})
def kindF : Kind F := .conj (n:=1) (fun _ => kindI) fun _ => .lit {0}

/-- The kinds of the dual port, one for each witness of the first port. -/
def kindE (j : Fin 2) : Kind (disj (conj (lit 0 false) (lit 0 false)) (lit 1 false)) :=
  .disj (.conj (n:=1) (fun _ => .lit (if j = 0 then {1} else {3})) fun _ => .lit (if j = 0 then {3} else {2}))
    (.lit (if j = 0 then {1} else {2}))
def kindG (j : Fin 2) : Kind (disj (disj (conj (lit 0 false) (lit 0 false)) (lit 1 false)) (lit 0 false)) :=
  .disj (kindE j) (.lit {0})

lemma obeys_zero {T : Kinds} {𝒮 : Set Kinds} : Obeys (run forest 0) T 𝒮 := fun h => h.elim

lemma obeys_inner (n : ℕ) : Obeys (run forest n) ⟨_,kindI⟩ (Set.range fun j => ⟨_,kindE j⟩) := by
  cases n with
  | zero => exact obeys_zero
  | succ n =>
    refine run_and rfl (Set.range_nonempty _) (by rintro _ ⟨j,rfl⟩; rfl) fun al => ?_
    cases al with
    | mk f g j =>
      refine ⟨_,_,run_dual n (Dual.dis (A:=lit 0 true) (B:=lit 0 true)
          (.lit (s:=true) (D:=if j = 0 then {1} else {3}) ?_) (.lit (s:=true) (D:=if j = 0 then {3} else {2}) ?_)),
        run_dual n (.lit (s:=true) (D:=if j = 0 then {1} else {2}) ?_),?_⟩
      · split <;> simp
      · split <;> simp
      · split <;> simp
      · rintro _ rfl _ rfl
        exact ⟨_,⟨j,rfl⟩,fun χ u v h => sees_par.mp h⟩

theorem obeys_outer (n : ℕ) : Obeys (run forest n) ⟨F,kindF⟩ (Set.range fun j => ⟨_,kindG j⟩) := by
  cases n with
  | zero => exact obeys_zero
  | succ n =>
    refine run_and rfl (Set.range_nonempty _) (by rintro _ ⟨j,rfl⟩; rfl) fun al => ?_
    cases al with
    | mk f g j =>
      refine ⟨_,_,obeys_inner n,run_dual n (.lit (s:=true) (D:={0}) (by simp)),?_⟩
      rintro _ ⟨i,rfl⟩ _ rfl
      exact ⟨_,⟨i,rfl⟩,fun χ u v h => sees_par.mp h⟩

/-! ## The inputs have these kinds -/

lemma on_one {a i : ℕ} {s : Bool} {C : Set ℕ} (h : χ i ∈ C) :
    Sees χ ⟨lit a s,.lit C⟩ (hit (atom a s i)) := .hit fun j m => by
  obtain rfl := Multiset.mem_singleton.mp m; exact h

lemma sees_and {A B : Formula} {n : ℕ} {f : Fin n → Kind A} {g : Fin n → Kind B} (j : Fin n) {a b : Val ℕ}
    (h : Sees χ ⟨A,f j⟩ (hit a)) (k : Sees χ ⟨B,g j⟩ (hit b)) : Sees χ ⟨conj A B,.conj f g⟩ (hit (andVal a b)) :=
  (Alt.mk f g j).sees h k

lemma sees_cutX {i j c k l : ℕ} (hi : χ i = 2) (hj : χ j = 1) (hc : χ c = 0) (hk : χ k = 2) (hl : χ l = 1) :
    Sees χ ⟨F,kindF⟩ (hit (cutX i j c k l)) := by
  refine sees_and (a:=inner i j k l) 0 ?_ (on_one (by simp [hc]))
  have a : Sees χ ⟨_,kindI⟩ (hit (w₁ i k)) := sees_and (n:=2) 1
    ((sees_par (x:=gap _)).mpr ⟨.gap _,on_one (by simp [hi])⟩) (on_one (by simp [hk]))
  have b : Sees χ ⟨_,kindI⟩ (hit (w₂ j l)) := sees_and (n:=2) 0
    ((sees_par (y:=gap _)).mpr ⟨on_one (by simp [hj]),.gap _⟩) (on_one (by simp [hl]))
  cases a with | hit a => cases b with | hit b =>
  exact .hit fun w m => (Multiset.mem_add.mp m).elim (a w) (b w)

lemma sees_three {i j k : ℕ} (hi : χ i = 2) (hj : χ j = 1) (hk : χ k = 0) :
    Sees χ ⟨_,kindP⟩ (hit (three i j k)) := .hit fun x m => by
  rcases Multiset.mem_add.mp m with m|m
  · obtain rfl := Multiset.mem_singleton.mp m; simp [hi]
  · rcases Multiset.mem_add.mp m with m|m <;> obtain rfl := Multiset.mem_singleton.mp m <;> simp [hj,hk]

lemma sees_twin {k l : ℕ} (hk : χ k = 1) (hl : χ l = 2) : Sees χ ⟨_,kindT⟩ (hit (twin k l)) :=
  sees_and (n:=1) 0 (on_one (by simp [hk])) (on_one (by simp [hl]))

lemma sees_cutY (j : Fin 2) {o n m z : ℕ} (ho : χ o = if j = 0 then 1 else 3)
    (hn : χ n = if j = 0 then 3 else 2) (hm : χ m = if j = 0 then 1 else 2) (hz : χ z = 0) :
    Sees χ ⟨_,kindG j⟩ (hit (cutY o n m z)) ∧ Sees χ ⟨_,kindD⟩ (hit (dee o n m z)) := by
  constructor
  · refine (sees_par (x:=hit _) (y:=hit _)).mpr ⟨(sees_par (x:=hit _) (y:=hit _)).mpr
      ⟨sees_and (n:=1) 0 (on_one ?_) (on_one ?_),on_one ?_⟩,on_one (by simp [hz])⟩
    · rw [ho]; split <;> simp
    · rw [hn]; split <;> simp
    · rw [hm]; split <;> simp
  · refine sees_and (n:=2) j ((sees_par (x:=hit _) (y:=hit _)).mpr ⟨on_one ?_,on_one ?_⟩)
      (sees_and (n:=1) 0 (on_one ?_) (on_one (by simp [hz])))
    · rw [ho]; split <;> simp
    · rw [hn]; split <;> simp
    · rw [hm]; split <;> simp

lemma paint₅ {a b c d e : ℕ} (h : [a,b,c,d,e].Nodup) (A B C D E : ℕ) :
    ∃ χ : ℕ → ℕ, χ a = A ∧ χ b = B ∧ χ c = C ∧ χ d = D ∧ χ e = E := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  refine ⟨fun x => if x = a then A else if x = b then B else if x = c then C else if x = d then D else E,?_⟩
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇⟩,⟨h₈,h₉⟩,h₀,-⟩ := h
  simp [Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄,Ne.symm h₅,Ne.symm h₆,Ne.symm h₇,Ne.symm h₈,Ne.symm h₉,Ne.symm h₀]

/-! ## One calculation -/

lemma tightX (i j c k l : ℕ) : Tight (hit (cutX i j c k l)) := by
  refine tight_tensor (v:=inner i j k l) (w:=atom 0 true c) ?_ (tight_atom _ _ _)
  refine ⟨fun w h => ?_,fun h => nomatch h.2⟩
  rcases Multiset.mem_add.mp h with h|h <;> cases Multiset.mem_singleton.mp h
  · exact ⟨tight_atom 0 true i,tight_atom 1 true k⟩
  · exact ⟨tight_atom 0 true j,tight_atom 1 true l⟩

lemma tightY (o n m z : ℕ) : Tight (hit (cutY o n m z)) :=
  ⟨⟨tight_tensor (tight_atom 0 false o) (tight_atom 0 false n),tight_atom 1 false m⟩,tight_atom 0 false z⟩

lemma tightD (o n m z : ℕ) : Tight (hit (dee o n m z)) :=
  tight_tensor (v:=both (atom 0 true o) (atom 0 true n)) (w:=andVal (atom 1 true m) (atom 0 true z))
    ⟨tight_atom 0 true o,tight_atom 0 true n⟩ (tight_tensor (tight_atom _ _ _) (tight_atom _ _ _))

/-- The rows of the two contexts, in either order of the roots of the first. -/
theorem calculated {i j c k l o n m z : ℕ} {a : Bool} {p q : Rows}
    (h : Calculate forest (hit (cutX i j c k l)) (if a then [hit (three i j c),hit (twin l k)] else
      [hit (twin l k),hit (three i j c)]) (hit (cutY o n m z)) [hit (dee o n m z)] p q)
    (s : Sound (hit (cutX i j c k l) :: if a then [hit (three i j c),hit (twin l k)] else
      [hit (twin l k),hit (three i j c)])) (t : Sound [hit (cutY o n m z),hit (dee o n m z)]) :
    ∃ P T D, p = (if a then [P,T] else [T,P]) ∧ q = [D] ∧
      ∃ a e c b f d, [a,e,c,b,f,d].Nodup ∧ [P,T,D] = (shaped a e c b f d).map Cell.hit := by
  obtain ⟨cp,cq,so⟩ := (Compound.run_correct _).1 h rfl s t
  have B := outer_bound h (B:=conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) (n:=0) rfl
    ⟨⟨rfl,rfl⟩,rfl⟩ rfl (tightX ..) (tightY ..) le_rfl
  have B' := inner_bound h (B:=conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) (a:=0) rfl
    ⟨⟨rfl,rfl⟩,rfl⟩ rfl (tightX ..) (tightY ..) le_rfl (by
      intro c hc; right
      cases a <;> simp at hc <;> rcases hc with rfl|rfl <;> first | exact rfl | exact ⟨rfl,rfl⟩) s t
  have dX : [i,j,c,k,l].Nodup := by
    have := s.nd
    rw [ends_cons] at this
    have e : (hit (cutX i j c k l) : Slot).draw.support = _ := (toks_and _ _).trans
      (congrArg₂ (· + ·) (toks_inner i j k l) (Smaller.toks_atom 0 true c))
    rw [e] at this
    have w := (Multiset.nodup_add.mp this).1
    have w : ([(i,true),(k,true),(j,true),(l,true),(c,true)] : List (ℕ × Bool)).Nodup := w
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,Prod.mk.injEq,and_true] at w ⊢
    clear * - w; tauto
  have dY : [o,n,m,z].Nodup := by
    have := t.nd
    rw [ends_cons] at this
    have e : (hit (cutY o n m z) : Slot).draw.support = _ := (toks_or (v:=tee o n m) (w:=atom 0 false z)).trans
      (congrArg₂ (· + ·) (toks_tee o n m) (Smaller.toks_atom 0 false z))
    rw [e] at this
    have w := (Multiset.nodup_add.mp this).1
    have w : ([(o,false),(n,false),(m,false),(z,false)] : List (ℕ × Bool)).Nodup := w
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,Prod.mk.injEq,and_true] at w ⊢
    clear * - w; tauto
  obtain ⟨χ₀,hi,hj,hc,hk,hl⟩ := paint₅ dX 2 1 0 2 1
  have dY' (A B C D : ℕ) : ∃ χ : ℕ → ℕ, χ o = A ∧ χ n = B ∧ χ m = C ∧ χ z = D := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at dY
    obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅⟩,h₆,-⟩ := dY
    refine ⟨fun x => if x = o then A else if x = n then B else if x = m then C else D,?_⟩
    simp [Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄,Ne.symm h₅,Ne.symm h₆]
  have kY : ∀ σ ∈ Set.range fun j => (⟨_,kindG j⟩ : Kinds), ∃ χ, Has χ (σ :: [⟨_,kindD⟩])
      [hit (cutY o n m z),hit (dee o n m z)] := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨χ,a₁,a₂,a₃,a₄⟩ := dY' (if j = 0 then 1 else 3) (if j = 0 then 3 else 2) (if j = 0 then 1 else 2) 0
    have r := sees_cutY j a₁ a₂ a₃ a₄
    exact ⟨χ,.cons r.1 (.cons r.2 .nil)⟩
  have tw : Tight (hit (twin l k)) := tight_tensor (tight_atom _ _ _) (tight_atom _ _ _)
  have finish {P T D : Slot} (so : Sound [P,T,D]) {χ} (hP : Sees χ ⟨_,kindP⟩ P) (hT : Sees χ ⟨_,kindT⟩ T)
      (hD : Sees χ ⟨_,kindD⟩ D) (tT : Fit (hit (twin l k)) T) (tD : Fit (hit (dee o n m z)) D) :=
    read_off so hP hT hD (tw.fit tT) ((tightD ..).fit tD)
  have stD : Stable (hit (dee o n m z)) := .inr fun h => nomatch h.1.1
  have offT : Bare (Off 0) (hit (twin l k)) := .inr ⟨⟨one_ne_zero,rfl⟩,⟨one_ne_zero,rfl⟩⟩
  cases B with | cons bD B =>
  cases B
  cases a with
  | true =>
    obtain ⟨χ,k₁,k₂⟩ := obeys_outer _ h (θ:=[⟨_,kindP⟩,⟨_,kindT⟩])
      ⟨χ₀,.cons (sees_cutX hi hj hc hk hl) (.cons (sees_three hi hj hc) (.cons (sees_twin hl hk) .nil))⟩ kY
    cases B' with | cons b₁ B' => cases B' with | cons b₂ B' =>
    cases B'
    cases k₁ with | cons x₁ k₁ => cases k₁ with | cons x₂ k₁ => cases k₂ with | cons x₃ k₂ =>
    exact ⟨_,_,_,rfl,rfl,finish so x₁ x₂ x₃ (b₂.2 offT) (bD.2 stD)⟩
  | false =>
    obtain ⟨χ,k₁,k₂⟩ := obeys_outer _ h (θ:=[⟨_,kindT⟩,⟨_,kindP⟩])
      ⟨χ₀,.cons (sees_cutX hi hj hc hk hl) (.cons (sees_twin hl hk) (.cons (sees_three hi hj hc) .nil))⟩ kY
    cases B' with | cons b₁ B' => cases B' with | cons b₂ B' =>
    cases B'
    cases k₁ with | cons x₁ k₁ => cases k₁ with | cons x₂ k₁ => cases k₂ with | cons x₃ k₂ =>
    exact ⟨_,_,_,rfl,rfl,finish (so.perm (.swap ..)) x₂ x₁ x₃ (b₁.2 offT) (bD.2 stD)⟩

/-! ## All results -/

lemma swapped {α : Type} {a b : α} {l : List α} (h : l.Perm [a,b]) : l = [a,b] ∨ l = [b,a] := by
  rcases l with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · cases h.length_eq
  · cases h.length_eq
  · have m := h.subset (List.mem_cons_self ..)
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl (congrArg _ (List.perm_singleton.mp h.cons_inv))
    · obtain rfl := List.mem_singleton.mp m
      exact .inr (congrArg _ (List.perm_singleton.mp (h.trans (.swap ..)).cons_inv))
  · cases h.length_eq

lemma enumerated {Γ : ASeq} {us vs : List Addr} (e : Enumerates Γ us) (d : Enumerates Γ vs) : us.Perm vs :=
  (List.perm_ext_iff_of_nodup e.1 d.1).mpr fun z => (e.2 z).trans (d.2 z).symm

variable {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}

/-- Every result of G8b is the net with six links, up to the names of the links. -/
theorem results (vX : View X (port :: zs) first) (vY : View Y (port :: ws) second)
    {f : Compound.Frame Γ Δ Ω port port F} (h : Compound.Reduce f X Y Z) :
    ∃ a e c b f d, [a,e,c,b,f,d].Nodup ∧ View Z (zs ++ ws) ((shaped a e c b f d).map Cell.hit) := by
  obtain ⟨pX,eX,-⟩ := posX.target
  obtain ⟨pY,eY,-⟩ := posY.target
  rw [Compound.forest_compatibility (vX.join pX.inc eX first_sound) (vY.join pY.inc eY second_sound)] at h
  obtain ⟨us,vs,x,l,y,m,p,q,e,d,u,s,v,t,k,w⟩ := h
  obtain ⟨g,rfl,ml,-⟩ := heads_match pX.inc eX e vX u first_sound s
  obtain ⟨g',rfl,mm,-⟩ := heads_match pY.inc eY d vY v second_sound t
  obtain rfl : vs = ws := List.perm_singleton.mp (enumerated d eY).cons_inv
  obtain ⟨D,rfl⟩ : ∃ D, m = [D] := by
    have := v.1.length
    rcases m with _|⟨D,_|⟨_,m⟩⟩ <;> simp at this
    exact ⟨D,rfl⟩
  obtain ⟨c,hc,rfl⟩ := mm D (by simp)
  obtain rfl := List.mem_singleton.mp hc
  have hu := swapped (enumerated e eX).cons_inv
  obtain ⟨A,B,rfl⟩ : ∃ A B, l = [A,B] := by
    have := u.1.length
    rcases l with _|⟨A,_|⟨B,_|⟨_,l⟩⟩⟩ <;> rcases hu with rfl|rfl <;> simp at this
    all_goals exact ⟨A,B,rfl⟩
  obtain ⟨A,hA,rfl⟩ := ml A (by simp)
  obtain ⟨B,hB,rfl⟩ := ml B (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA hB
  have ty := u.1
  obtain ⟨look,lk,re⟩ := view_look w
  have go {a b c : Slot} (h : View Z [[0],[1],[2]] [look [0],look [1],look [2]]) (h₀ : look [0] = a)
      (h₁ : look [1] = b) (h₂ : look [2] = c) : View Z (zs ++ ws) [a,b,c] := by
    subst h₀; subst h₁; subst h₂; exact h
  rcases hu with rfl|rfl
  · have ty : [some (lit 0 false),some (conj (lit 1 false) (lit 1 false))] =
        [some (A.rename g).ty,some (B.rename g).ty] := (List.cons.inj ty).2
    simp only [List.cons.injEq,Option.some.injEq,and_true] at ty
    obtain rfl := hA.resolve_right (by rintro rfl; cases ty.1)
    obtain rfl := hB.resolve_left (by rintro rfl; cases ty.2)
    obtain ⟨P,T,D,rfl,rfl,a,e,c,b,f,d,n,r⟩ := calculated (i:=g 0) (j:=g 1) (c:=g 2) (k:=g 3)
      (l:=g 4) (o:=g' 5) (n:=g' 6) (m:=g' 7) (z:=g' 8) (a:=true) k s t
    refine ⟨a,e,c,b,f,d,n,?_⟩
    rw [← r]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq,and_true,ite_true] at lk
    exact go (re _ (by decide) fun z => Iff.rfl) lk.1.symm lk.2.1.symm lk.2.2.symm
  · have ty : [some (conj (lit 1 false) (lit 1 false)),some (lit 0 false)] =
        [some (A.rename g).ty,some (B.rename g).ty] := (List.cons.inj ty).2
    simp only [List.cons.injEq,Option.some.injEq,and_true] at ty
    obtain rfl := hA.resolve_left (by rintro rfl; cases ty.1)
    obtain rfl := hB.resolve_right (by rintro rfl; cases ty.2)
    obtain ⟨P,T,D,rfl,rfl,a,e,c,b,f,d,n,r⟩ := calculated (i:=g 0) (j:=g 1) (c:=g 2) (k:=g 3)
      (l:=g 4) (o:=g' 5) (n:=g' 6) (m:=g' 7) (z:=g' 8) (a:=false) k s t
    refine ⟨a,e,c,b,f,d,n,?_⟩
    rw [← r]
    have lk : [T,P,D] = [look [1],look [0],look [2]] := lk
    simp only [List.cons.injEq,and_true] at lk
    exact go (re _ (by decide) fun z => by simp; tauto) lk.2.1.symm lk.1.symm lk.2.2.symm

/-- Different names give the same proof. -/
theorem shaped_iso {Z Z' : Annals Ω} {a e c b f d a' e' c' b' f' d' : ℕ} (n : [a,e,c,b,f,d].Nodup)
    (n' : [a',e',c',b',f',d'].Nodup) (h : View Z (zs ++ ws) ((shaped a e c b f d).map Cell.hit))
    (h' : View Z' (zs ++ ws) ((shaped a' e' c' b' f' d').map Cell.hit)) : Z.toData.Iso Z'.toData := by
  have i₁ : Function.Injective fun i : Fin 6 => [a,e,c,b,f,d].get i := List.nodup_iff_injective_get.mp n
  have i₂ : Function.Injective fun i : Fin 6 => [a',e',c',b',f',d'].get i := List.nodup_iff_injective_get.mp n'
  obtain ⟨φ,ψ,hφ,hψ,k⟩ := amalgam i₁ i₂
  have j := McKinley.View.tagged h hφ
  have j' := McKinley.View.tagged h' hψ
  have at_ (i : Fin 6) := congrFun k i
  have h₀ : φ a = ψ a' := at_ 0
  have h₁ : φ e = ψ e' := at_ 1
  have h₂ : φ c = ψ c' := at_ 2
  have h₃ : φ b = ψ b' := at_ 3
  have h₄ : φ f = ψ f' := at_ 4
  have h₅ : φ d = ψ d' := at_ 5
  have r (φ : ℕ → ℕ) (a e c b f d : ℕ) : tag φ ((shaped a e c b f d).map Cell.hit) =
      (shaped (φ a) (φ e) (φ c) (φ b) (φ f) (φ d)).map Cell.hit := rfl
  rw [r] at j j'
  rw [h₀,h₁,h₂,h₃,h₄,h₅] at j
  exact j.iso j'

/-- G8b on the inputs of Example 15 gives exactly the net with six links that McKinley's
reductions reach. -/
theorem g8b_six (vX : View X (port :: zs) first) (vY : View Y (port :: ws) second)
    (f : Compound.Frame Γ Δ Ω port port F) :
    Compound.Reduce f X Y Z ↔ View Z (zs ++ ws) six := by
  obtain ⟨pX,eX,-⟩ := posX.target
  obtain ⟨pY,eY,-⟩ := posY.target
  obtain ⟨pZ,eZ,-⟩ := posZ.target
  have n₀ : [11,15,17,12,14,16].Nodup := by decide
  have back {Z : Annals Ω} (h : Compound.Reduce f X Y Z) {Z' : Annals Ω} (v : View Z' (zs ++ ws) six) :
      Z.toData.Iso Z'.toData := by
    obtain ⟨a,e,c,b,f,d,n,w⟩ := results vX vY h
    exact shaped_iso n n₀ w v
  obtain ⟨Z₁,v₁,-⟩ := Compound.realize (l:=six) pZ.inc eZ rfl six_links.2.1
  constructor
  · exact fun h => v₁.map (iso_symm (back h v₁))
  · intro v
    obtain ⟨Z',h,-⟩ := Compound.elimination f pX pY pZ.inc (vX.join pX.inc eX first_sound)
      (vY.join pY.inc eY second_sound)
    exact h.map (iso_refl _) (iso_refl _) (back h v)

end Example15

end PWS.LKStar.McKinley
