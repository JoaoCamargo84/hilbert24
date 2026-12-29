import ProofsWithoutSyntax.LKStarG11CutNeat

/-!
# All runs on Example 15 end at the result of G8b

Every cut-free net that McKinley's reductions reach on Example 15 is the net with six links,
whatever subnets are copied or deleted and in whatever order the cuts are taken.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound
open PWS.LKStar.Compound.Examples (port)
open Perm (Val Addr ASeq NetAt andVal andVal_inj)
open Compound.Cell

namespace Example15

variable {i j c k l o n m z : ℕ} {a : Bool} {χ : ℕ → ℕ} {S : Set ℕ}

/-! ## Neat trees -/

lemma off_some {A : Formula} (h : Off 0 A) : ∃ b, b ≠ 0 ∧ Occ b false A := by
  induction A with
  | lit b s => obtain ⟨h,rfl⟩ := h; exact ⟨b,h,rfl,rfl⟩
  | conj A B i j | disj A B i j => obtain ⟨b,p,q⟩ := i h.1; exact ⟨b,p,.inl q⟩

lemma neat_of {A : Formula} (h : ∀ b, Occ b false A → b = 0) (t : Tree ℕ A) : Neat A t := by
  induction A with
  | lit b s => rintro ⟨n,rfl⟩; exact (n (h b ⟨rfl,rfl⟩)).elim
  | conj A B i j =>
    refine ⟨fun w _ => ⟨i (fun b k => h b (.inl k)) _,j (fun b k => h b (.inr k)) _⟩,fun k => ?_⟩
    obtain ⟨b,p,q⟩ := off_some k
    exact (p (h b q)).elim
  | disj A B i j =>
    cases t with
    | left s => exact i (fun b k => h b (.inl k)) s
    | right s => exact j (fun b k => h b (.inr k)) s
    | both s u => exact ⟨i (fun b k => h b (.inl k)) s,j (fun b k => h b (.inr k)) u⟩

lemma neat_tee : NeatV (tee o n m) := ⟨neat_and.mpr ⟨neat_atom 0 false o,neat_atom 0 false n⟩,neat_atom 1 false m⟩
lemma neat_twin : NeatV (twin l k) := neat_and.mpr ⟨neat_atom 1 false l,neat_atom 1 false k⟩

/-! ## The nets before the contraction -/

def rootsOf (a : Bool) (i j c k l o n m z : ℕ) : Rows :=
  (if a then [hit (three i j c),hit (twin l k)] else [hit (twin l k),hit (three i j c)]) ++ [hit (dee o n m z)]

def kindsOf (a : Bool) : List Kinds :=
  (if a then [⟨_,kindP⟩,⟨_,kindT⟩] else [⟨_,kindT⟩,⟨_,kindP⟩]) ++ [⟨_,kindD⟩]

/-- The cut of the two inputs. -/
def Fresh (a : Bool) (i j c k l o n m z : ℕ) (N : State ℕ) : Prop :=
  (N.cuts = [⟨cutX i j c k l,cutY o n m z⟩] ∨ N.cuts = [⟨cutY o n m z,cutX i j c k l⟩]) ∧
    N.roots = rootsOf a i j c k l o n m z

def Loose (c z : ℕ) (d : Cut ℕ) : Prop := d = ⟨atom 0 true c,atom 0 false z⟩ ∨ d = ⟨atom 0 false z,atom 0 true c⟩

/-- The contracted cut, perhaps with the other one. -/
def Mid (a : Bool) (i j c k l o n m z : ℕ) (N : State ℕ) : Prop := ∃ d cs, N.cuts.Perm (d :: cs) ∧
  (d = ⟨inner i j k l,tee o n m⟩ ∨ d = ⟨tee o n m,inner i j k l⟩) ∧
  ((cs = [] ∧ N.roots = rootsOf a i j z k l o n m z) ∨
    ((∃ e, cs = [e] ∧ Loose c z e) ∧ N.roots = rootsOf a i j c k l o n m z))

lemma fresh_step {N M : State ℕ} (h : Fresh a i j c k l o n m z N) (s : Step N M) :
    Fresh a i j c k l o n m z M ∨ Mid a i j c k l o n m z M := by
  obtain ⟨c,r⟩ := h
  cases s with
  | order p =>
    refine .inl ⟨?_,r⟩
    exact c.imp (fun c => List.perm_singleton.mp (p.symm.trans (.of_eq c)))
      (fun c => List.perm_singleton.mp (p.symm.trans (.of_eq c)))
  | turn =>
    refine .inl ⟨?_,r⟩
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨rfl,rfl⟩ := Cut.mk.inj c₀
    · exact .inr rfl
    · exact .inl rfl
  | logical =>
    right
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨c₁,c₂⟩ := Cut.mk.inj c₀
    · obtain ⟨rfl,rfl⟩ := andVal_inj c₁
      obtain ⟨rfl,rfl⟩ := both_inj c₂
      exact ⟨_,_,.refl _,.inl rfl,.inr ⟨⟨_,rfl,.inl rfl⟩,r⟩⟩
    · cases congrArg Sigma.fst c₁
  | yank =>
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;>
      cases congrArg Sigma.fst (Cut.mk.inj c₀).1
  | contraction p ct s₁ s₂ =>
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;>
      have c := (Cut.mk.inj c₀).1
    · cases congrArg Sigma.fst c
      cases ct
      have e := congrArg (fun s => (Expansion.terms s).card) (eq_of_heq (Sigma.mk.inj c).2)
      have a := Multiset.card_pos.mpr (Expansion.nonempty
        (s₁ : Expansion (Tree ℕ (inner i j k l).1 × Tree ℕ (lit 0 true))))
      have b := Multiset.card_pos.mpr (Expansion.nonempty
        (s₂ : Expansion (Tree ℕ (inner i j k l).1 × Tree ℕ (lit 0 true))))
      have e : (Expansion.terms (s₁ : Expansion (Tree ℕ (inner i j k l).1 × Tree ℕ (lit 0 true))) +
        Expansion.terms (s₂ : Expansion (Tree ℕ (inner i j k l).1 × Tree ℕ (lit 0 true)))).card = 1 := e
      rw [Multiset.card_add] at e
      omega
    · cases congrArg Sigma.fst c
      cases p
  | weak₁ | weak₂ =>
    rcases c with c|c <;> obtain ⟨c₀,rfl⟩ := List.cons.inj c <;> obtain ⟨c₁,c₂⟩ := Cut.mk.inj c₀
    · first | exact (left_both c₂).elim | exact (right_both c₂).elim
    · cases congrArg Sigma.fst c₁

/-! ## Copies of explicit trees -/

variable {ζ : ℕ → ℕ}

lemma copy_w₁ (b : Bool) : subV number (subV (copy b) (w₁ i k)) = w₁ (fresh (i,b)) (fresh (k,b)) := by
  rw [sub_w₁ (i':=(i,b)) (k':=(k,b)) rfl rfl]; exact sub_w₁ rfl rfl
lemma copy_w₂ (b : Bool) : subV number (subV (copy b) (w₂ j l)) = w₂ (fresh (j,b)) (fresh (l,b)) := by
  rw [sub_w₂ (i':=(j,b)) (k':=(l,b)) rfl rfl]; exact sub_w₂ rfl rfl
lemma copy_tee (b : Bool) : subV number (subV (copy b) (tee o n m)) =
    tee (fresh (o,b)) (fresh (n,b)) (fresh (m,b)) := by
  rw [sub_tee (f:=copy b) (o':=(o,b)) (n':=(n,b)) (m':=(m,b)) rfl rfl rfl]
  exact sub_tee rfl rfl rfl
lemma copy_atom {a : ℕ} {s : Bool} (b : Bool) : subV number (subV (copy b) (atom a s i)) = atom a s (fresh (i,b)) := by
  rw [Example15.sub_atom (f:=copy b) (j:=(i,b)) rfl]; exact Example15.sub_atom rfl

lemma twice_wire {u : ℕ × Bool} {v : Token ℕ} (m : u ∈ (twice S v).terms) : u.1 = v.1 := by
  unfold twice at m
  split at m
  · rcases Multiset.mem_add.mp m with m|m <;> cases Multiset.mem_singleton.mp m <;> rfl
  · cases Multiset.mem_singleton.mp m; rfl

lemma sees_lit {a : ℕ} {s : Bool} {C : Set ℕ} (T : Expansion ℕ)
    (h : ∀ x ∈ T.terms, ∀ b, ζ (fresh (x,b)) ∈ C) :
    Sees ζ ⟨lit a s,.lit C⟩ (hit (subV number (dupV S ⟨lit a s,T⟩))) := by
  refine .hit fun y m₀ => ?_
  obtain ⟨u,m₁,k⟩ := Multiset.mem_bind.mp m₀
  obtain ⟨x,n,m₂⟩ := Multiset.mem_bind.mp m₁
  obtain rfl := Multiset.mem_singleton.mp k
  have : u.1 = x := twice_wire (v:=(x,s)) m₂
  obtain ⟨u₁,u₂⟩ := u
  subst this
  exact h _ n u₂

lemma dup_dee (h : Within S (Perm.Val.toks (dee o n m z))) : subV number (dupV S (dee o n m z)) =
    ⟨_,contract .tensor (dee (fresh (o,false)) (fresh (n,false)) (fresh (m,false)) (fresh (z,false))).2
      (dee (fresh (o,true)) (fresh (n,true)) (fresh (m,true)) (fresh (z,true))).2⟩ := by
  have e (b : Bool) : subV number (subV (copy b) (dee o n m z)) =
      dee (fresh (o,b)) (fresh (n,b)) (fresh (m,b)) (fresh (z,b)) := by
    unfold dee
    rw [subV_and,subV_and,Example15.sub_or,subV_and,subV_and,Example15.sub_or]
    simp only [copy_atom]
  have d : dupV S (dee o n m z) = ⟨_,contract .tensor (subV (copy false) (dee o n m z)).2
      (subV (copy true) (dee o n m z)).2⟩ := by
    refine congrArg (Sigma.mk _) ((join_one _ _).trans ((ite_eq_left ?_).trans ?_))
    · rw [show supp _ _ + supp _ _ = Perm.Val.toks (dee o n m z) from (toks_and _ _).symm]; exact h
    · exact congrArg₂ Expansion.plus (Hughes.terms_ext rfl) (Hughes.terms_ext rfl)
  rw [d]
  exact congrArg (Sigma.mk _) ((sub_plus _ _).trans (congrArg₂ Expansion.plus
    (eq_of_heq (Sigma.mk.inj (e false)).2) (eq_of_heq (Sigma.mk.inj (e true)).2)))

lemma paint (l v : List ℕ) (n : l.Nodup) (e : l.length = v.length) : ∃ χ : ℕ → ℕ, l.map χ = v := by
  induction l generalizing v with
  | nil => cases v <;> [exact ⟨id,rfl⟩; cases e]
  | cons x l ih =>
    cases v with
    | nil => cases e
    | cons y v =>
      obtain ⟨p,q⟩ := List.nodup_cons.mp n
      obtain ⟨χ,rfl⟩ := ih v q (Nat.succ.inj e)
      refine ⟨Function.update χ x y,?_⟩
      rw [List.map_cons,Function.update_self]
      refine congrArg _ (List.map_congr_left fun w m => Function.update_of_ne ?_ _ _)
      rintro rfl; exact p m

/-! ## The contraction -/

/-- The colour of a wire in the copy that meets the witness with the index q. -/
def Side (i j c k l o n m z : ℕ) (q : Fin 2) (χ : ℕ → ℕ) : Prop :=
  χ i = 2 ∧ χ j = 1 ∧ χ c = 0 ∧ χ k = 2 ∧ χ l = 1 ∧ χ z = 0 ∧ χ o = (if q = 0 then 1 else 3) ∧
    χ n = (if q = 0 then 3 else 2) ∧ χ m = if q = 0 then 1 else 2

lemma side_exists (d : [i,j,c,k,l,z,o,n,m].Nodup) (q : Fin 2) : ∃ χ, Side i j c k l o n m z q χ := by
  obtain ⟨χ,h⟩ := paint _ [2,1,0,2,1,0,if q = 0 then 1 else 3,if q = 0 then 3 else 2,if q = 0 then 1 else 2] d rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
  exact ⟨χ,h⟩

/-- The two witnesses of the cut formula. -/
def half₂ (i j k l : ℕ) (q : Fin 2) : Val ℕ := if q = 0 then w₂ j l else w₁ i k

lemma side_cut {q q' : Fin 2} {b : Bool} (h' : Side i j c k l o n m z q' (ζ ∘ fun x => fresh (x,false)))
    (h : Side i j c k l o n m z q (ζ ∘ fun x => fresh (x,b))) :
    ∃ τ σ, Dual τ σ ∧ Sees ζ τ (hit (subV number (subV (copy false) (half₂ i j k l q)))) ∧
      Sees ζ σ (hit (subV number (subV (copy b) (tee o n m)))) := by
  obtain ⟨hi,hj,-,hk,hl,-⟩ := h'
  obtain ⟨-,-,-,-,-,-,ho,hn,hm⟩ := h
  refine ⟨⟨conj (disj (lit 0 true) (lit 0 true)) (lit 1 true),.conj (n:=1) (fun _ => .disj (.lit (if q = 0 then {1} else ∅)) (.lit (if q = 0 then ∅ else {2})))
    fun _ => .lit (if q = 0 then {1} else {2})⟩,⟨_,kindE q⟩,?_,?_,?_⟩
  · refine .con (.dis (.lit (s:=true) ?_) (.lit (s:=true) ?_)) (.lit (s:=true) ?_) <;> split <;> simp
  · unfold half₂
    split
    · rw [copy_w₂]
      exact sees_and (n:=1) 0 ((sees_par (y:=gap _)).mpr ⟨on_one (by simpa using hj),.gap _⟩) (on_one (by simpa using hl))
    · rw [copy_w₁]
      exact sees_and (n:=1) 0 ((sees_par (x:=gap _)).mpr ⟨.gap _,on_one (by simpa using hi)⟩) (on_one (by simpa using hk))
  · rw [copy_tee]
    refine (sees_par (x:=hit _) (y:=hit _)).mpr
      ⟨sees_and (n:=1) 0 (on_one ?_) (on_one ?_),on_one ?_⟩
    · have : ζ (fresh (o,b)) = _ := ho
      rw [this]; split <;> simp
    · have : ζ (fresh (n,b)) = _ := hn
      rw [this]; split <;> simp
    · have : ζ (fresh (m,b)) = _ := hm
      rw [this]; split <;> simp

lemma side_dee {q : Fin 2} {χ : ℕ → ℕ} (h : Side i j c k l o n m z q χ) :
    Sees χ ⟨_,kindD⟩ (hit (dee o n m z)) := by
  obtain ⟨hi,hj,hc,hk,hl,hz,ho,hn,hm⟩ := h
  exact (sees_cutY q ho hn hm hz).2

lemma sees_plus {A B : Formula} {κ : Kind (conj A B)} {s t : Tree ℕ (conj A B)} (h : Sees χ ⟨_,κ⟩ (hit ⟨_,s⟩))
    (k : Sees χ ⟨_,κ⟩ (hit ⟨_,t⟩)) : Sees χ ⟨_,κ⟩ (hit ⟨_,contract .tensor s t⟩) := by
  cases h with | hit h => cases k with | hit k => exact .hit ((on_glue κ s t).mpr ⟨h,k⟩)

/-- The roots after the contraction have the kinds. -/
lemma roots_seen {q q' : Fin 2} {c' : ℕ} (hS : Within S (Perm.Val.toks (dee o n m z))) (hk : k ∉ S) (hl : l ∉ S)
    (h : Side i j c k l o n m z q (ζ ∘ fun x => fresh (x,false)))
    (h' : Side i j c k l o n m z q' (ζ ∘ fun x => fresh (x,true))) (hc : c' = c ∨ c' = z) :
    Has ζ (kindsOf a) ((rootsOf a i j c' k l o n m z).map (cell (some ∘ fun v => subV number (dupV S v)))) := by
  have P : Sees ζ ⟨_,kindP⟩ (hit (subV number (dupV S (three i j c')))) := by
    refine sees_lit _ fun x hx b => ?_
    have gen {q} (h : Side i j c k l o n m z q (ζ ∘ fun x => fresh (x,b))) : ζ (fresh (x,b)) ∈ ({0,1,2} : Set ℕ) := by
      have e : (ζ ∘ fun x => fresh (x,b)) x ∈ ({0,1,2} : Set ℕ) := by
        obtain ⟨hi,hj,hc₀,-,-,hz,-⟩ := h
        rcases Multiset.mem_add.mp hx with hx|hx
        · obtain rfl := Multiset.mem_singleton.mp hx; simp only [hi]; simp
        · rcases Multiset.mem_add.mp hx with hx|hx <;> obtain rfl := Multiset.mem_singleton.mp hx
          · simp only [hj]; simp
          · rcases hc with rfl|rfl
            · simp only [hc₀]; simp
            · simp only [hz]; simp
      exact e
    cases b
    · exact gen h
    · exact gen h'
  have T : Sees ζ ⟨_,kindT⟩ (hit (subV number (dupV S (twin l k)))) := by
    have e : subV number (dupV S (twin l k)) = twin (2*l) (2*k) := by
      rw [twin,Example15.dup_and (by rw [Smaller.toks_atom,Smaller.toks_atom]; simp [Within,hl]),subV_and,
        dup_atom_out hl,dup_atom_out hk]; rfl
    rw [e]
    exact sees_twin h.2.2.2.2.1 h.2.2.2.1
  have D : Sees ζ ⟨_,kindD⟩ (hit (subV number (dupV S (dee o n m z)))) := by
    rw [dup_dee hS]
    refine sees_plus ?_ ?_
    · exact (sees_cutY q (o:=fresh (o,false)) (n:=fresh (n,false)) (m:=fresh (m,false)) (z:=fresh (z,false))
        h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 h.2.2.2.2.2.1).2
    · exact (sees_cutY q' (o:=fresh (o,true)) (n:=fresh (n,true)) (m:=fresh (m,true)) (z:=fresh (z,true))
        h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2 h'.2.2.2.2.2.1).2
  cases a
  · exact .cons T (.cons P (.cons D .nil))
  · exact .cons P (.cons T (.cons D .nil))

lemma pure_neat {A : Formula} (h : ∀ b, Occ b false A → b = 0) {v : Val ℕ} (e : v.1 = A) : NeatV v := by
  subst e; exact neat_of h _

/-- The trees after the contraction are neat. -/
lemma roots_neat {c' : ℕ} (hk : k ∉ S) (hl : l ∉ S) : ∀ v ∈ live ((rootsOf a i j c' k l o n m z).map
    (cell (some ∘ fun v => subV number (dupV S v)))), NeatV v := by
  have P : NeatV (subV number (dupV S (three i j c'))) := pure_neat (A:=lit 0 false) (by rintro b ⟨rfl,-⟩; rfl) rfl
  have T : NeatV (subV number (dupV S (twin l k))) := by
    have e : subV number (dupV S (twin l k)) = twin (2*l) (2*k) := by
      rw [twin,Example15.dup_and (by rw [Smaller.toks_atom,Smaller.toks_atom]; simp [Within,hl]),subV_and,
        dup_atom_out hl,dup_atom_out hk]; rfl
    rw [e]; exact neat_twin
  have D : NeatV (subV number (dupV S (dee o n m z))) := by
    refine pure_neat (A:=(dee o n m z).1) ?_ rfl
    rintro b ((h|h)|h|h) <;> cases h.2
  intro v m
  have m : v ∈ live _ := m
  rw [live_hit_mem] at m
  cases a <;> simp only [rootsOf,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    List.cons_append,List.nil_append,Bool.false_eq_true,ite_true,ite_false] at m
  · rcases m with m|m|m <;> cases m <;> assumption
  · rcases m with m|m|m <;> cases m <;> assumption

lemma loose_dup {d : Cut ℕ} {e : Cut (ℕ × Bool)} (h : Loose c z d) (m : e ∈ d.dup S)
    (hc : ∀ b, ζ (fresh (c,b)) = 0) (hz : ∀ b, ζ (fresh (z,b)) = 0) :
    (∃ τ σ, Dual τ σ ∧ Sees ζ τ (hit (subV number e.left)) ∧ Sees ζ σ (hit (subV number e.right))) ∧
      NeatV (subV number e.left) ∧ NeatV (subV number e.right) := by
  have dual (s : Bool) : Dual ⟨lit 0 s,.lit {0}⟩ ⟨lit 0 (!s),.lit {0}⟩ := .lit (by simp)
  have ne (s : Bool) {v : Val ℕ} (e : v.1 = lit 0 s) : NeatV v := pure_neat (by rintro b ⟨rfl,-⟩; rfl) e
  have at_ (x : ℕ) (s : Bool) (hx : ∀ b, ζ (fresh (x,b)) = 0) (b : Bool) :
      Sees ζ ⟨lit 0 s,.lit {0}⟩ (hit (subV number (subV (copy b) (atom 0 s x)))) := by
    rw [copy_atom]; exact on_one (hx b)
  have at' (x : ℕ) (s : Bool) (hx : ∀ b, ζ (fresh (x,b)) = 0) :
      Sees ζ ⟨lit 0 s,.lit {0}⟩ (hit (subV number (dupV S (atom 0 s x)))) :=
    sees_lit _ fun y m b => by obtain rfl := Multiset.mem_singleton.mp m; exact hx b
  unfold Cut.dup at m
  split_ifs at m with w
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases h with rfl|rfl <;> rcases m with rfl|rfl
    · exact ⟨⟨_,_,dual true,at_ c true hc false,at_ z false hz false⟩,ne true rfl,ne false rfl⟩
    · exact ⟨⟨_,_,dual true,at_ c true hc true,at_ z false hz true⟩,ne true rfl,ne false rfl⟩
    · exact ⟨⟨_,_,dual false,at_ z false hz false,at_ c true hc false⟩,ne false rfl,ne true rfl⟩
    · exact ⟨⟨_,_,dual false,at_ z false hz true,at_ c true hc true⟩,ne false rfl,ne true rfl⟩
  · obtain rfl := List.mem_singleton.mp m
    rcases h with rfl|rfl
    · exact ⟨⟨_,_,dual true,at' c true hc,at' z false hz⟩,ne true rfl,ne false rfl⟩
    · exact ⟨⟨_,_,dual false,at' z false hz,at' c true hc⟩,ne false rfl,ne true rfl⟩

/-! ## Steps before the contraction is over -/

/-- The state after the contraction. -/
def Done (a : Bool) (N : State ℕ) : Prop := ∃ χ, Settled N ∧ Tint χ (kindsOf a) N ∧ Trim N

lemma witnesses {s₁ s₂ : Tree ℕ (conj (disj (lit 0 true) (lit 0 true)) (lit 1 true))}
    (h : contract .tensor s₁ s₂ = (inner i j k l).2) : ∃ q q' : Fin 2,
      (⟨_,s₁⟩ : Val ℕ) = half₂ i j k l q ∧ (⟨_,s₂⟩ : Val ℕ) = half₂ i j k l q' := by
  let T := Tree ℕ (disj (lit 0 true) (lit 0 true)) × Tree ℕ (lit 1 true)
  have h : Expansion.terms (s₁ : Expansion T) + Expansion.terms (s₂ : Expansion T) =
    {((Image.right (lit 0 true) (atom 0 true i)).2,(atom 1 true k).2)} +
      {((Image.left (atom 0 true j) (lit 0 true)).2,(atom 1 true l).2)} := congrArg Expansion.terms h
  have c := congrArg Multiset.card h
  rw [Multiset.card_add] at c
  have a := Multiset.card_pos.mpr (Expansion.nonempty (s₁ : Expansion T))
  have b := Multiset.card_pos.mpr (Expansion.nonempty (s₂ : Expansion T))
  have c : (Expansion.terms (s₁ : Expansion T)).card + (Expansion.terms (s₂ : Expansion T)).card = 2 := c
  obtain ⟨u,hu⟩ := single_of (t:=(s₁ : Expansion T)) (by omega)
  obtain ⟨v,hv⟩ := single_of (t:=(s₂ : Expansion T)) (by omega)
  subst hu; subst hv
  have h : ({u,v} : Multiset T) = {((Image.right (lit 0 true) (atom 0 true i)).2,(atom 1 true k).2),
      ((Image.left (atom 0 true j) (lit 0 true)).2,(atom 1 true l).2)} := h
  have m : u ∈ ({u,v} : Multiset T) := by simp
  rw [h] at m
  replace m := (Multiset.mem_cons.mp m).imp_right Multiset.mem_singleton.mp
  rcases m with rfl|rfl
  · refine ⟨1,0,rfl,?_⟩
    have := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)
    subst this; rfl
  · refine ⟨0,1,rfl,?_⟩
    have := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp (h.trans (Multiset.cons_swap _ _ 0)))
    subst this; rfl

lemma loose_spare {d : Cut ℕ} (h : Loose c z d) : Spare c z d := h

lemma rootsOf_outside {c' : ℕ} : Outside (dee o n m z) (rootsOf a i j c' k l o n m z) := by
  constructor
  · rw [live_hit_mem]; cases a <;> simp [rootsOf]
  · intro v m
    rw [live_hit_mem] at m
    cases a <;> simp only [rootsOf,List.mem_cons,List.not_mem_nil,or_false,
      List.cons_append,List.nil_append,Bool.false_eq_true,ite_true,ite_false] at m <;>
      rcases m with m|m|m <;> cases m <;> first | exact .inr rfl | exact .inl rfl | exact .inl ⟨rfl,rfl⟩

lemma mid_early {N : State ℕ} (h : Mid a i j c k l o n m z N) : Early o n m c z N := by
  obtain ⟨d,cs,p,hd,h⟩ := h
  refine ⟨d,cs,p,?_,h.imp And.left fun h => h.1.imp fun e h => h,?_⟩
  · rcases hd with rfl|rfl
    · exact main_cut ..
    · exact main_turn (main_cut ..)
  · rcases h with ⟨-,h⟩|⟨-,h⟩ <;> rw [h] <;> exact rootsOf_outside

lemma yanked (d : [i,j,c,k,l,z,o,n,m].Nodup) :
    subV (put c true (.one z)) (inner i j k l) = inner i j k l ∧
    subV (put c true (.one z)) (tee o n m) = tee o n m ∧
    (rootsOf a i j c k l o n m z).map (cell (some ∘ subV (put c true (.one z)))) = rootsOf a i j z k l o n m z := by
  have out {x : ℕ} {s : Bool} (h : ¬ (x = c ∧ s = false)) : put c true (.one z) (x,s) = .one x :=
    Smaller.put_out fun e => h ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at d
  have t₁ : subV (put c true (.one z)) (three i j c) = three i j z :=
    sub_three (out (by tauto)) (out (by tauto)) (ite_eq_left rfl)
  have t₂ : subV (put c true (.one z)) (twin l k) = twin l k := sub_twin (out (by tauto)) (out (by tauto))
  have t₃ : subV (put c true (.one z)) (dee o n m z) = dee o n m z := dee_sub
  refine ⟨sub_inner (out (by simp)) (out (by simp)) (out (by simp)) (out (by simp)),
    sub_tee (out (by tauto)) (out (by tauto)) (out (by tauto)),?_⟩
  cases a
  · change [hit _,hit _,hit _] = [hit _,hit _,hit _]
    rw [t₁,t₂,t₃]
  · change [hit _,hit _,hit _] = [hit _,hit _,hit _]
    rw [t₁,t₂,t₃]

lemma inner_not_and {v w : Val ℕ} (h : andVal v w = inner i j k l) : False := by
  obtain ⟨A,s⟩ := v
  obtain ⟨B,t⟩ := w
  cases congrArg Sigma.fst h
  have e := congrArg (fun s => (Expansion.terms s).card) (eq_of_heq (Sigma.mk.inj h).2)
  have e : (1 : ℕ) = 2 := e
  omega

theorem mid_step (dist : [i,j,c,k,l,z,o,n,m].Nodup) {N M : State ℕ} (h : Mid a i j c k l o n m z N)
    (s : Step N M) : Mid a i j c k l o n m z M ∨ Done a M := by
  have ear := mid_early h
  have dist' := dist
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at dist'
  have next := early_step (o:=o) (n:=n) (m:=m) (y:=c) (z:=z) (by tauto) (by tauto) (by tauto) ear s
  obtain ⟨d,cs,p,hd,hr⟩ := h
  have hs : cs = [] ∨ ∃ e, cs = [e] ∧ Loose c z e := hr.imp And.left And.left
  cases s with
  | order q => exact .inl ⟨d,cs,q.symm.trans p,hd,hr⟩
  | @turn x₁ x₂ cs' r =>
    left
    rcases heads p hs with ⟨rfl,rfl⟩|⟨h,rfl⟩
    · refine ⟨_,_,.refl _,?_,hr⟩
      rcases hd with e|e <;> obtain ⟨rfl,rfl⟩ := Cut.mk.inj e
      · exact .inr rfl
      · exact .inl rfl
    · have q := List.perm_singleton.mp (List.Perm.cons_inv (p.symm.trans (.swap ..)))
      subst q
      refine ⟨_,_,.swap ..,hd,?_⟩
      rcases hr with ⟨e,-⟩|⟨-,r⟩
      · cases e
      · exact .inr ⟨⟨_,rfl,by rcases h with e|e <;> obtain ⟨rfl,rfl⟩ := Cut.mk.inj e <;> [exact .inr rfl; exact .inl rfl]⟩,r⟩
  | @logical a' b' c' d' cs' r =>
    exfalso
    rcases heads p hs with ⟨rfl,rfl⟩|⟨h|h,rfl⟩
    · rcases hd with e|e <;> obtain ⟨e₁,e₂⟩ := Cut.mk.inj e
      · exact inner_not_and e₁
      · cases congrArg Sigma.fst e₁
    · cases congrArg Sigma.fst (Cut.mk.inj h).1
    · cases congrArg Sigma.fst (Cut.mk.inj h).1
  | @yank b x T cs' r =>
    left
    rcases heads p hs with ⟨rfl,rfl⟩|⟨h|h,rfl⟩
    · rcases hd with e|e <;> cases congrArg Sigma.fst (Cut.mk.inj e).1
    · obtain ⟨e₁,e₂⟩ := Cut.mk.inj h
      cases congrArg Sigma.fst e₁
      have ex : (Expansion.one x : Expansion ℕ) = Expansion.one c := eq_of_heq (Sigma.mk.inj e₁).2
      obtain rfl : x = c := Multiset.singleton_inj.mp (congrArg Expansion.terms ex)
      have eT : T = (Expansion.one z : Expansion ℕ) := eq_of_heq (Sigma.mk.inj e₂).2
      subst eT
      obtain ⟨y₁,y₂,y₃⟩ := yanked (a:=a) dist
      have q := List.perm_singleton.mp (List.Perm.cons_inv (p.symm.trans (.swap ..)))
      subst q
      obtain rfl : r = rootsOf a i j x k l o n m z := by
        rcases hr with ⟨e,-⟩|⟨-,e⟩
        · cases e
        · exact e
      refine ⟨d,[],?_,hd,.inl ⟨rfl,y₃⟩⟩
      refine .of_eq (congrArg (fun e => [e]) ?_)
      rcases hd with rfl|rfl
      · exact congrArg₂ Cut.mk y₁ y₂
      · exact congrArg₂ Cut.mk y₂ y₁
    · cases congrArg Sigma.fst (Cut.mk.inj h).1
  | @contraction C pos ct s₁ s₂ t S cs' r w away V =>
    right
    rcases heads p hs with ⟨rfl,rfl⟩|⟨h|h,rfl⟩
    · rcases hd with e|e
      swap
      · cases congrArg Sigma.fst (Cut.mk.inj e).1
        cases pos
      obtain ⟨e₁,rfl⟩ := Cut.mk.inj e
      cases congrArg Sigma.fst e₁
      cases ct
      obtain ⟨q,q',h₁,h₂⟩ := witnesses (eq_of_heq (Sigma.mk.inj e₁).2)
      have settled : Settled _ := next.resolve_left (by
        rintro ⟨c₂,cs₂,p₂,-,hs₂,-⟩
        rcases heads p₂ hs₂ with ⟨-,e⟩|⟨h|h,-⟩
        · rcases hs₂ with rfl|⟨d,rfl,h⟩
          · cases e
          · obtain ⟨e,-⟩ := List.cons.inj e
            rw [← e] at h
            rcases h with h|h <;> cases congrArg Sigma.fst (Cut.mk.inj h).1
        · cases congrArg Sigma.fst (Cut.mk.inj h).1
        · cases congrArg Sigma.fst (Cut.mk.inj h).1)
      have ro : r = rootsOf a i j c k l o n m z ∨ r = rootsOf a i j z k l o n m z := by
        rcases hr with ⟨-,h⟩|⟨-,h⟩
        · exact .inr h
        · exact .inl h
      obtain ⟨c',hc,rfl⟩ : ∃ c', (c' = c ∨ c' = z) ∧ r = rootsOf a i j c' k l o n m z :=
        ro.elim (fun h => ⟨c,.inl rfl,h⟩) fun h => ⟨z,.inr rfl,h⟩
      have tt := toks_tee o n m
      have o₁ : o ∈ S := w (o,false) (by rw [tt]; simp)
      have o₀ : n ∈ S := w (n,false) (by rw [tt]; simp)
      have o₂ : m ∈ S := w (m,false) (by rw [tt]; simp)
      have o₃ : z ∈ S := forced V (List.mem_cons_of_mem _ (List.mem_append_right _ rootsOf_outside.1)) o₁ o₂
      have hS : Within S (Perm.Val.toks (dee o n m z)) := by
        rw [toks_dee]
        intro u hu
        simp only [Multiset.mem_add,Multiset.mem_singleton] at hu
        rcases hu with (rfl|rfl)|rfl|rfl <;> assumption
      have nk : k ∉ S ∧ l ∉ S := by
        have e : (inner i j k l).toks = supp _ s₁ + supp _ s₂ := by
          rw [← e₁]
          refine (supp_conj _).trans ((Multiset.add_bind _ _ _).trans ?_)
          exact congrArg₂ (· + ·) (supp_conj _).symm (supp_conj _).symm
        rw [← e,toks_inner] at away
        exact ⟨away (k,true) (by simp),away (l,true) (by simp)⟩
      obtain ⟨χ₀,s₀⟩ := side_exists dist q
      obtain ⟨χ₁,s₁'⟩ := side_exists dist q'
      obtain ⟨ζ,z₀,z₁⟩ := colours χ₀ χ₁
      have g₀ : Side i j c k l o n m z q (ζ ∘ fun x => fresh (x,false)) := by
        have : (ζ ∘ fun x => fresh (x,false)) = χ₀ := z₀
        rwa [this]
      have g₁ : Side i j c k l o n m z q' (ζ ∘ fun x => fresh (x,true)) := by
        have : (ζ ∘ fun x => fresh (x,true)) = χ₁ := z₁
        rwa [this]
      have rr : (State.sub number ⟨[],(rootsOf a i j c' k l o n m z).map (cell (some ∘ dupV S))⟩).roots =
          (rootsOf a i j c' k l o n m z).map (cell (some ∘ fun v => subV number (dupV S v))) := by
        refine List.map_map.trans (List.map_congr_left fun x _ => ?_)
        cases x <;> rfl
      have hcz : (∀ b, ζ (fresh (c,b)) = 0) ∧ ∀ b, ζ (fresh (z,b)) = 0 := by
        constructor <;> intro b <;> cases b
        · exact g₀.2.2.1
        · exact g₁.2.2.1
        · exact g₀.2.2.2.2.2.1
        · exact g₁.2.2.2.2.2.1
      have rest : ∀ e ∈ cs'.flatMap (Cut.dup S),
          (∃ τ σ, Dual τ σ ∧ Sees ζ τ (hit (subV number e.left)) ∧ Sees ζ σ (hit (subV number e.right))) ∧
            NeatV (subV number e.left) ∧ NeatV (subV number e.right) := by
        intro e he
        obtain ⟨d,hd,he₁⟩ := List.mem_flatMap.mp he
        rcases hs with rfl|⟨d',rfl,sp⟩
        · cases hd
        · obtain rfl := List.mem_singleton.mp hd
          exact loose_dup sp he₁ hcz.1 hcz.2
      have half (q : Fin 2) (b : Bool) : NeatV (subV number (subV (copy b) (half₂ i j k l q))) := by
        refine pure_neat (A:=conj (disj (lit 0 true) (lit 0 true)) (lit 1 true)) ?_ (by unfold half₂; split <;> rfl)
        rintro b ((h|h)|h) <;> cases h.2
      have te (b : Bool) : NeatV (subV number (subV (copy b) (tee o n m))) := by rw [copy_tee]; exact neat_tee
      refine ⟨ζ,settled,⟨?_,?_⟩,?_,?_⟩
      · refine List.forall_mem_cons.mpr ⟨?_,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
        · have := side_cut g₀ g₀; rw [← h₁] at this; exact this
        · have := side_cut g₀ g₁; rw [← h₂] at this; exact this
        · intro d hd
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
          exact (rest e he).1
      · exact rr ▸ roots_seen hS nk.1 nk.2 g₀ g₁ hc
      · refine List.forall_mem_cons.mpr ⟨⟨?_,te _⟩,List.forall_mem_cons.mpr ⟨⟨?_,te _⟩,?_⟩⟩
        · have := half q false; rw [← h₁] at this; exact this
        · have := half q' false; rw [← h₂] at this; exact this
        · intro d hd
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
          exact (rest e he).2
      · exact rr ▸ roots_neat nk.1 nk.2
    · obtain ⟨e₁,-⟩ := Cut.mk.inj h
      cases congrArg Sigma.fst e₁
      have e := eq_of_heq (Sigma.mk.inj e₁).2
      exact (not_contracted pos (by rw [e]; exact fun _ => rfl)).elim
    · cases congrArg Sigma.fst (Cut.mk.inj h).1
      cases pos
  | weak₁ | weak₂ =>
    exfalso
    rcases heads p hs with ⟨rfl,rfl⟩|⟨h|h,rfl⟩
    · rcases hd with e|e <;> obtain ⟨e₁,e₂⟩ := Cut.mk.inj e
      · exact inner_not_and e₁
      · cases congrArg Sigma.fst e₁
    · cases congrArg Sigma.fst (Cut.mk.inj h).1
    · cases congrArg Sigma.fst (Cut.mk.inj h).1

/-- What holds at the end of every run. -/
theorem run_done (dist : [i,j,c,k,l,z,o,n,m].Nodup) {N : State ℕ} {r : Rows} (g : N.Good)
    (h : Fresh a i j c k l o n m z N) (s : Steps N ⟨[],r⟩) : Done a ⟨[],r⟩ ∧ (⟨[],r⟩ : State ℕ).Good := by
  have key : ∀ {M}, Steps N M → (Fresh a i j c k l o n m z M ∨ Mid a i j c k l o n m z M ∨ Done a M) ∧ M.Good := by
    intro M s
    induction s with
    | refl => exact ⟨.inl h,g⟩
    | tail _ s ih =>
      obtain ⟨h,g⟩ := ih
      refine ⟨?_,s.good g⟩
      rcases h with h|h|⟨χ,x,y,t⟩
      · exact (fresh_step h s).imp id .inl
      · exact .inr (mid_step dist h s)
      · exact .inr (.inr ⟨χ,settled_step x s,tint_step x y s,trim_step g x t s⟩)
  obtain ⟨h,g⟩ := key s
  refine ⟨?_,g⟩
  rcases h with ⟨h|h,-⟩|⟨_,_,p,-⟩|h
  · cases h
  · cases h
  · cases List.nil_perm.mp p
  · exact h

/-! ## Presentations of the inputs -/

variable {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω}

lemma rows_first {us : List Addr} {x : Slot} {rs : Rows} (vX : View X (port :: zs) first)
    (e : Enumerates Γ (port :: us)) (u : View X (port :: us) (x :: rs)) (s : Sound (x :: rs)) :
    ∃ (a : Bool) (i j c k l : ℕ), x = hit (cutX i j c k l) ∧ us = (if a then [[0],[1]] else [[1],[0]]) ∧
      rs = if a then [hit (three i j c),hit (twin l k)] else [hit (twin l k),hit (three i j c)] := by
  obtain ⟨pX,eX,-⟩ := posX.target
  obtain ⟨g,rfl,ml,-⟩ := heads_match pX.inc eX e vX u first_sound s
  have hu := swapped (enumerated e eX).cons_inv
  obtain ⟨A,B,rfl⟩ : ∃ A B, rs = [A,B] := by
    have := u.1.length
    rcases rs with _|⟨A,_|⟨B,_|⟨_,l⟩⟩⟩ <;> rcases hu with rfl|rfl <;> simp at this
    all_goals exact ⟨A,B,rfl⟩
  obtain ⟨A,hA,rfl⟩ := ml A (by simp)
  obtain ⟨B,hB,rfl⟩ := ml B (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA hB
  have ty := u.1
  rcases hu with rfl|rfl
  · have ty : [some (lit 0 false),some (conj (lit 1 false) (lit 1 false))] =
        [some (A.rename g).ty,some (B.rename g).ty] := (List.cons.inj ty).2
    simp only [List.cons.injEq,Option.some.injEq,and_true] at ty
    obtain rfl := hA.resolve_right (by rintro rfl; cases ty.1)
    obtain rfl := hB.resolve_left (by rintro rfl; cases ty.2)
    exact ⟨true,g 0,g 1,g 2,g 3,g 4,rfl,rfl,rfl⟩
  · have ty : [some (conj (lit 1 false) (lit 1 false)),some (lit 0 false)] =
        [some (A.rename g).ty,some (B.rename g).ty] := (List.cons.inj ty).2
    simp only [List.cons.injEq,Option.some.injEq,and_true] at ty
    obtain rfl := hA.resolve_left (by rintro rfl; cases ty.1)
    obtain rfl := hB.resolve_right (by rintro rfl; cases ty.2)
    exact ⟨false,g 0,g 1,g 2,g 3,g 4,rfl,rfl,rfl⟩

lemma rows_second {vs : List Addr} {y : Slot} {rs : Rows} (vY : View Y (port :: ws) second)
    (d : Enumerates Δ (port :: vs)) (v : View Y (port :: vs) (y :: rs)) (t : Sound (y :: rs)) :
    ∃ o n m z : ℕ, y = hit (cutY o n m z) ∧ vs = ws ∧ rs = [hit (dee o n m z)] := by
  obtain ⟨pY,eY,-⟩ := posY.target
  obtain ⟨g,rfl,mm,-⟩ := heads_match pY.inc eY d vY v second_sound t
  obtain rfl : vs = ws := List.perm_singleton.mp (enumerated d eY).cons_inv
  obtain ⟨D,rfl⟩ : ∃ D, rs = [D] := by
    have := v.1.length
    rcases rs with _|⟨D,_|⟨_,m⟩⟩ <;> simp at this
    exact ⟨D,rfl⟩
  obtain ⟨c,hc,rfl⟩ := mm D (by simp)
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨g 5,g 6,g 7,g 8,rfl,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
lemma all_apart {rs : Rows} (hr : rs = if a then [hit (three i j c),hit (twin l k)] else
      [hit (twin l k),hit (three i j c)]) (s : Sound (hit (cutX i j c k l) :: rs))
    (t : Sound [hit (cutY o n m z),hit (dee o n m z)])
    (h : Disjoint (ends (hit (cutX i j c k l) :: rs)) (ends [hit (cutY o n m z),hit (dee o n m z)])) :
    [i,j,c,k,l,z,o,n,m].Nodup := by
  have eX : (hit (cutX i j c k l) : Slot).draw.support = _ := (toks_and _ _).trans
    (congrArg₂ (· + ·) (toks_inner i j k l) (Smaller.toks_atom 0 true c))
  have eY : (hit (cutY o n m z) : Slot).draw.support = _ := (toks_or (v:=tee o n m) (w:=atom 0 false z)).trans
    (congrArg₂ (· + ·) (toks_tee o n m) (Smaller.toks_atom 0 false z))
  have nX := s.nd
  have nY := t.nd
  rw [ends_cons,eX] at nX
  rw [ends_cons,eY] at nY
  have w₁ : ([(i,true),(k,true),(j,true),(l,true),(c,true)] : List (ℕ × Bool)).Nodup := (Multiset.nodup_add.mp nX).1
  have w₂ : ([(o,false),(n,false),(m,false),(z,false)] : List (ℕ × Bool)).Nodup := (Multiset.nodup_add.mp nY).1
  have cross {x y : ℕ} (hx : x = i ∨ x = j ∨ x = c ∨ x = k ∨ x = l) (hy : y = z ∨ y = o ∨ y = n ∨ y = m) : x ≠ y := by
    rintro rfl
    refine Multiset.disjoint_left.mp h (?_ : (x,false) ∈ _) ?_
    · have m : (x,false) ∈ (three i j c).toks ∨ (x,false) ∈ (twin l k).toks := by
        rw [toks_three,toks_twin]
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp
      subst hr
      refine Hughes.mem_ends.mpr ?_
      cases a <;> rcases m with m|m <;> first
        | exact ⟨hit (three i j c),by simp,m⟩
        | exact ⟨hit (twin l k),by simp,m⟩
    · refine Hughes.mem_ends.mpr ⟨hit (cutY o n m z),by simp,?_⟩
      rw [eY]
      rcases hy with rfl|rfl|rfl|rfl <;> simp
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,Prod.mk.injEq,and_true] at w₁ w₂ ⊢
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  all_goals first | exact cross (by simp) (by simp) | (clear cross eX eY; omega) | simp

/-- Slim trees over positive literals are tight. -/
lemma tight_slim {A : Formula} (h : ∀ b, ¬ Occ b false A) {t : Tree ℕ A} (k : Slim False A t) : TightTree A t := by
  have low {A : Formula} (h : ∀ b, ¬ Occ b false A) : ¬ Low A := by
    induction A with
    | lit b s => rintro (rfl : s = false); exact h b ⟨rfl,rfl⟩
    | conj A B i j | disj A B i j => exact fun l => i (fun b k => h b (.inl k)) l.1
  induction A with
  | lit b s =>
    cases s
    · exact (h b ⟨rfl,rfl⟩).elim
    · exact (k rfl).le
  | conj A B i j =>
    exact ⟨fun w m => ⟨i (fun b k => h b (.inl k)) (k.1 w m).1,j (fun b k => h b (.inr k)) (k.1 w m).2⟩,
      fun l => (low h l).elim⟩
  | disj A B i j =>
    cases t with
    | left s => exact i (fun b k => h b (.inl k)) k
    | right s => exact j (fun b k => h b (.inr k)) k
    | both s u => exact ⟨i (fun b k => h b (.inl k)) k.1,j (fun b k => h b (.inr k)) k.2⟩

lemma tight_neat {t : Tree ℕ (conj (lit 1 false) (lit 1 false))} (h : Neat _ t) : TightTree _ t :=
  ⟨fun w m => ⟨((h.1 w m).1 ⟨one_ne_zero,rfl⟩).le,((h.1 w m).2 ⟨one_ne_zero,rfl⟩).le⟩,
    fun _ => (h.2 ⟨⟨one_ne_zero,rfl⟩,⟨one_ne_zero,rfl⟩⟩).le⟩

/-- Every run of McKinley's reductions on Example 15 ends at the net with six links, for all
presentations, all subnets and all orders of the cuts. -/
theorem run_six (vX : View X (port :: zs) first) (vY : View Y (port :: ws) second)
    (h : Reaches port port X Y Z) : View Z (zs ++ ws) six := by
  obtain ⟨pZ,eZ,-⟩ := posZ.target
  obtain ⟨us,vs,x,y,rs,qs,r,e,d,p,q,h,k,n',s,v⟩ := h
  obtain ⟨a,i,j,c,k',l,hx,hus,hrs⟩ := rows_first vX e p h
  obtain ⟨o,n,m,z,hy,rfl,hqs⟩ := rows_second vY d q k
  cases Cell.hit.inj hx
  cases Cell.hit.inj hy
  subst hqs
  have good := McKinley.start_good (a:=cutX i j c k' l) (b:=cutY o n m z) rfl h k n'
  obtain ⟨⟨χ,se,ti,tr⟩,g⟩ := run_done (a:=a) (all_apart hrs h k n') good
    ⟨.inl rfl,by rw [hrs]; cases a <;> rfl⟩ s
  have so : Sound r := g.sound
  have tT {T : Slot} (m : T ∈ r) (y : Sees χ ⟨_,kindT⟩ T) : Tight T := by
    cases y with
    | gap => trivial
    | hit => exact tight_neat (tr.2 _ (live_hit_mem.mpr m))
  have tD {D : Slot} (m : D ∈ r) (y : Sees χ ⟨_,kindD⟩ D) : Tight D := by
    cases y with
    | gap => trivial
    | hit => exact tight_slim (by rintro b ((h|h)|h|h) <;> cases h.2) (se.2 _ (live_hit_mem.mpr m))
  obtain ⟨look,lk,re⟩ := view_look v
  have n₀ : [11,15,17,12,14,16].Nodup := by decide
  obtain ⟨Z₁,v₁,-⟩ := Compound.realize (l:=six) pZ.inc eZ rfl six_links.2.1
  have go {P T D : Slot} (w : View Z [[0],[1],[2]] [look [0],look [1],look [2]]) (h₀ : look [0] = P)
      (h₁ : look [1] = T) (h₂ : look [2] = D) (so : Sound [P,T,D]) (hP : Sees χ ⟨_,kindP⟩ P)
      (hT : Sees χ ⟨_,kindT⟩ T) (hD : Sees χ ⟨_,kindD⟩ D) (tT : Tight T) (tD : Tight D) :
      View Z (zs ++ ws) six := by
    subst h₀; subst h₁; subst h₂
    obtain ⟨a,e,c,b,f,d,nd,q⟩ := read_off so hP hT hD tT tD
    rw [q] at w
    exact v₁.map (iso_symm (shaped_iso nd n₀ w v₁))
  have hh := ti.2
  cases a with
  | true =>
    subst hus
    cases hh with | cons x₁ hh => cases hh with | cons x₂ hh => cases hh with | cons x₃ hh =>
    cases hh
    have lk : _ = [look [0],look [1],look [2]] := lk
    simp only [List.cons.injEq,and_true] at lk
    exact go (re _ (by decide) fun z => Iff.rfl) lk.1.symm lk.2.1.symm lk.2.2.symm so x₁ x₂ x₃
      (tT (by simp) x₂) (tD (by simp) x₃)
  | false =>
    subst hus
    cases hh with | cons x₁ hh => cases hh with | cons x₂ hh => cases hh with | cons x₃ hh =>
    cases hh
    have lk : _ = [look [1],look [0],look [2]] := lk
    simp only [List.cons.injEq,and_true] at lk
    exact go (re _ (by decide) fun z => by simp; tauto) lk.2.1.symm lk.1.symm lk.2.2.symm (so.perm (.swap ..))
      x₂ x₁ x₃ (tT (by simp) x₁) (tD (by simp) x₃)

/-- McKinley's reductions and G8b have the same results on Example 15. There is one up to
isomorphism, whatever subnets are copied. -/
theorem steps_agree (vX : View X (port :: zs) first) (vY : View Y (port :: ws) second)
    (f : Compound.Frame Γ Δ Ω port port F) :
    (Reaches port port X Y Z ↔ View Z (zs ++ ws) six) ∧ (Reaches port port X Y Z ↔ Compound.Reduce f X Y Z) := by
  obtain ⟨pX,eX,-⟩ := posX.target
  obtain ⟨pY,eY,-⟩ := posY.target
  have a : Reaches port port X Y Z ↔ View Z (zs ++ ws) six :=
    ⟨run_six vX vY,fun v => ⟨zs,ws,_,_,_,_,six,eX,eY,vX,vY,first_sound,second_sound,inputs_apart,six_links.1,v⟩⟩
  exact ⟨a,a.trans (g8b_six vX vY f).symm⟩

end Example15

end PWS.LKStar.McKinley
