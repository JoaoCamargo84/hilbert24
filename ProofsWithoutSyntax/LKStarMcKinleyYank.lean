import ProofsWithoutSyntax.LKStarMcKinleySigned

/-!
# A literal cut whose positive side has one wire

Here McKinley's reductions have exactly one result, and it is the orientation of
G8a that replaces the single positive wire. The negative side may have any number of wires.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.McKinley

open PWS.LKStar.Formula PWS.LKStar.Graph
open PWS.LKStar.Image hiding ends Rows hit blanks
open PWS.LKStar.Compound (Cell Row Rows Sound live ends View FitsAt Layout Picture tag Target G8a Go)
open PWS.LKStar.Gentzen.Graft (Flat dye clones)
open PWS.LKStar.Atomic (Port Allowed Wires compose signOut substitute allocate grow)
open Perm (Val andVal Addr ASeq NetAt)

variable {Γ Δ Ω : ASeq} {X : Annals Γ} {Y : Annals Δ} {Z : Annals Ω} {i j : Addr}
  {zs ws : List Addr} {l m r : Rows} {ι κ μ : Type} {c x : ℕ} {T : Expansion ℕ}

/-! ## The only reduction -/

/-- The positive side with the single wire x. -/
abbrev thin (c x : ℕ) : Val ℕ := ⟨lit c true,(Expansion.one x : Expansion ℕ)⟩
abbrev wide (c : ℕ) (T : Expansion ℕ) : Val ℕ := ⟨lit c false,T⟩

/-- The roots after the step. -/
abbrev yanked (x : ℕ) (T : Expansion ℕ) (r : Rows) : Rows := r.map (cell (some ∘ subV (put x true T)))

lemma only_yank {N M : State ℕ} (h : N = ⟨[⟨thin c x,wide c T⟩],r⟩ ∨ N = ⟨[⟨wide c T,thin c x⟩],r⟩ ∨
    N = ⟨[],yanked x T r⟩) (s : Step N M) : M = ⟨[⟨thin c x,wide c T⟩],r⟩ ∨
      M = ⟨[⟨wide c T,thin c x⟩],r⟩ ∨ M = ⟨[],yanked x T r⟩ := by
  have hd {l : Val ℕ} {z : Val ℕ} {cs : List (Cut ℕ)} {r' : Rows}
      (h : (⟨⟨l,z⟩ :: cs,r'⟩ : State ℕ) = ⟨[⟨thin c x,wide c T⟩],r⟩ ∨
        (⟨⟨l,z⟩ :: cs,r'⟩ : State ℕ) = ⟨[⟨wide c T,thin c x⟩],r⟩ ∨
        (⟨⟨l,z⟩ :: cs,r'⟩ : State ℕ) = ⟨[],yanked x T r⟩) :
      (l = thin c x ∧ z = wide c T ∨ l = wide c T ∧ z = thin c x) ∧ cs = [] ∧ r' = r := by
    rcases h with h|h|h
    · obtain ⟨a,b⟩ := State.mk.inj h
      obtain ⟨a,d⟩ := List.cons.inj a
      obtain ⟨a,e⟩ := Cut.mk.inj a
      exact ⟨.inl ⟨a,e⟩,d,b⟩
    · obtain ⟨a,b⟩ := State.mk.inj h
      obtain ⟨a,d⟩ := List.cons.inj a
      obtain ⟨a,e⟩ := Cut.mk.inj a
      exact ⟨.inr ⟨a,e⟩,d,b⟩
    · cases (State.mk.inj h).1
  cases s with
  | @order cs ds r' p =>
    rcases h with h|h|h <;> obtain ⟨rfl,rfl⟩ := State.mk.inj h
    · rw [List.singleton_perm.mp p]; exact .inl rfl
    · rw [List.singleton_perm.mp p]; exact .inr (.inl rfl)
    · rw [List.nil_perm.mp p]; exact .inr (.inr rfl)
  | turn =>
    obtain ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl,rfl⟩ := hd h
    · exact .inr (.inl rfl)
    · exact .inl rfl
  | logical =>
    obtain ⟨⟨e,-⟩|⟨e,-⟩,-⟩ := hd h <;> cases congrArg Sigma.fst e
  | @yank a y U =>
    obtain ⟨⟨e,f⟩|⟨e,-⟩,rfl,rfl⟩ := hd h
    · cases congrArg Sigma.fst e
      have et : (Expansion.one y : Expansion ℕ) = Expansion.one x := eq_of_heq (Sigma.mk.inj e).2
      obtain rfl : y = x := Multiset.singleton_inj.mp (congrArg Expansion.terms et)
      cases f
      exact .inr (.inr rfl)
    · cases congrArg Sigma.fst e
  | @contraction C p k s₁ s₂ =>
    obtain ⟨⟨e,-⟩|⟨e,-⟩,-⟩ := hd h
    · cases congrArg Sigma.fst e
      cases k
      have := congrArg (fun s : Expansion ℕ => s.terms.card) (eq_of_heq (Sigma.mk.inj e).2)
      have a := Multiset.card_pos.mpr (Expansion.nonempty (s₁ : Expansion ℕ))
      have b := Multiset.card_pos.mpr (Expansion.nonempty (s₂ : Expansion ℕ))
      simp only [contract,Expansion.plus,Expansion.one,Multiset.card_add,
        Multiset.card_singleton] at this
      omega
    · cases congrArg Sigma.fst e
      cases p
  | weak₁ | weak₂ =>
    obtain ⟨⟨e,-⟩|⟨e,-⟩,-⟩ := hd h <;> cases congrArg Sigma.fst e

/-- All reductions of this cut end in the same net. -/
theorem yank_result (s : Steps ⟨[⟨thin c x,wide c T⟩],l⟩ ⟨[],r⟩) : r = yanked x T l := by
  have key : ∀ M, Steps ⟨[⟨thin c x,wide c T⟩],l⟩ M → M = ⟨[⟨thin c x,wide c T⟩],l⟩ ∨
      M = ⟨[⟨wide c T,thin c x⟩],l⟩ ∨ M = ⟨[],yanked x T l⟩ := by
    intro M s
    induction s with
    | refl => exact .inl rfl
    | tail _ s ih => exact only_yank ih s
  rcases key _ s with h|h|h
  · cases (State.mk.inj h).1
  · cases (State.mk.inj h).1
  · exact (State.mk.inj h).2

theorem yank_turned (s : Steps ⟨[⟨wide c T,thin c x⟩],l⟩ ⟨[],r⟩) : r = yanked x T l := by
  have key : ∀ M, Steps ⟨[⟨wide c T,thin c x⟩],l⟩ M → M = ⟨[⟨thin c x,wide c T⟩],l⟩ ∨
      M = ⟨[⟨wide c T,thin c x⟩],l⟩ ∨ M = ⟨[],yanked x T l⟩ := by
    intro M s
    induction s with
    | refl => exact .inr (.inl rfl)
    | tail _ s ih => exact only_yank ih s
  rcases key _ s with h|h|h
  · cases (State.mk.inj h).1
  · cases (State.mk.inj h).1
  · exact (State.mk.inj h).2

lemma yank_run : Steps ⟨[⟨thin c x,wide c T⟩],l⟩ ⟨[],yanked x T l⟩ := .single .yank

/-! ## The substitution of G8a at the wires of the net -/

lemma expansion_ext {α : Type} {s t : Expansion α} (h : s.terms = t.terms) : s = t :=
  Grid.terms_ext h

lemma grow_sub (F : Token ℕ → Expansion ℕ) (f : ι → Expansion μ) (g : ι → ℕ) (h : μ → ℕ) :
    ∀ (A : Formula) (t : Tree ι A), (∀ i s, (i,s) ∈ supp A t → F (g i,s) = Expansion.map h (f i)) →
      sub F A (Tree.rename g A t) = Tree.rename h A (grow f A t) := by
  intro A
  induction A with
  | lit a s =>
    intro t k
    apply expansion_ext
    change ((Expansion.terms t).map g).bind (fun x => (F (x,s)).terms) =
      ((Expansion.terms t).bind fun i => (f i).terms).map h
    rw [Multiset.bind_map,Multiset.map_bind]
    refine Multiset.bind_congr fun i m => ?_
    rw [k i s (by rw [supp_lit]; exact Multiset.mem_map_of_mem _ m)]
    rfl
  | conj A B ih ik =>
    intro t k
    apply expansion_ext
    change ((Expansion.terms t).map _).map _ = ((Expansion.terms t).map _).map _
    rw [Multiset.map_map,Multiset.map_map]
    refine Multiset.map_congr rfl fun w m => ?_
    have inside {u} (h : u ∈ supp A w.1 + supp B w.2) : u ∈ supp (conj A B) t :=
      Multiset.mem_of_le (Arms.le (A:=conj A B) (P:=(supp A w.1,supp B w.2)) ⟨w,m,.inl rfl⟩) h
    exact Prod.ext (ih w.1 fun i s q => k i s (inside (Multiset.mem_add.mpr (.inl q))))
      (ik w.2 fun i s q => k i s (inside (Multiset.mem_add.mpr (.inr q))))
  | disj A B ih ik =>
    rintro (t|t|⟨t,u⟩) k
    · exact congrArg OrTree.left (ih t fun i s q => k i s (by
        have := toks_left (a:=(⟨A,t⟩ : Val ι)) (B:=B)
        rw [toks_supp,toks_supp] at this
        exact this ▸ q))
    · exact congrArg OrTree.right (ik t fun i s q => k i s (by
        have := toks_right (A:=A) (b:=(⟨B,t⟩ : Val ι))
        rw [toks_supp,toks_supp] at this
        exact this ▸ q))
    · have := toks_both (⟨A,t⟩ : Val ι) ⟨B,u⟩
      rw [toks_supp,toks_supp,toks_supp] at this
      have in₁ {v} (q : v ∈ supp A t) : v ∈ supp (disj A B) (OrTree.both t u) :=
        this ▸ Multiset.mem_add.mpr (.inl q)
      have in₂ {v} (q : v ∈ supp B u) : v ∈ supp (disj A B) (OrTree.both t u) :=
        this ▸ Multiset.mem_add.mpr (.inr q)
      exact congrArg₂ OrTree.both (ih t fun i s q => k i s (in₁ q)) (ik u fun i s q => k i s (in₂ q))

lemma mem_ends {v : Val ι} {l : Row ι} (h : Cell.hit v ∈ l) {u : Token ι} (k : u ∈ v.toks) :
    u ∈ ends l := by
  refine bag_mem.mpr ⟨v,?_,k⟩
  exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

lemma row_sub {F : Token ℕ → Expansion ℕ} {f : ι → Expansion μ} {g : ι → ℕ} {h : μ → ℕ} {l : Row ι}
    (k : ∀ i s, (i,s) ∈ ends l → F (g i,s) = Expansion.map h (f i)) :
    (tag g l).map (cell (some ∘ subV F)) = tag h (l.map (dye f)) := by
  rw [tag,tag,List.map_map,List.map_map]
  refine List.map_congr_left fun y m => ?_
  cases y with
  | gap => rfl
  | hit v =>
    refine congrArg (fun t => Cell.hit (⟨v.1,t⟩ : Val ℕ)) ?_
    exact grow_sub F f g h v.1 v.2 fun i s q => k i s (mem_ends m q)

lemma dye_one (f : ι → μ) (l : Row ι) : l.map (dye fun i => .one (f i)) = tag f l := by
  refine List.map_congr_left fun y _ => ?_
  cases y with
  | gap => rfl
  | hit v => exact congrArg (fun t => Cell.hit (⟨v.1,t⟩ : Val μ)) (Atomic.grow_rename f v.1 v.2)

lemma ends_tag' (f : ι → ℕ) (l : Row ι) : ends (tag f l) = (ends l).map (Prod.map f id) := by simp

/-- The result of the step presents the orientation of G8a that replaces x. -/
theorem yank_view {hX : Γ i = some (lit c true)} {hY : Δ j = some (lit c false)}
    (f : Atomic.Frame (Port.of X (x:=i) (a:=c) (s:=true) hX)
      (Port.of Y (x:=j) (a:=c) (s:=false) hY) Ω)
    (gx : Perm.Incomp Γ) (gy : Perm.Incomp Δ) (o : Perm.Incomp Ω)
    (e : Enumerates Γ (i :: zs)) (d : Enumerates Δ (j :: ws))
    (u : View X (i :: zs) (.hit (thin c x) :: l)) (v : View Y (j :: ws) (.hit (wide c T) :: m))
    (su : Sound (.hit (thin c x) :: l)) (sv : Sound (.hit (wide c T) :: m))
    (dis : Disjoint (ends (.hit (thin c x) :: l)) (ends (.hit (wide c T) :: m))) :
    ∃ ok, View (compose f ok) (zs ++ ws) (yanked x T (l ++ m)) := by
  obtain ⟨ι,_,a,N,l₀,g,ig,dN,fN,el⟩ := signed_view gx e u su
  obtain ⟨κ,_,b,M,m₀,k,ik,dM,fM,em⟩ := signed_view gy d v sv
  let L : Port := ⟨Γ,i,c,true,hX,X,ι,a⟩
  let R : Port := ⟨Δ,j,c,false,hY,Y,κ,b⟩
  have f' : Atomic.Frame L R Ω := ⟨rfl,rfl,f.left,f.right,f.apart,f.cover⟩
  obtain ⟨y,l₁,rfl⟩ : ∃ y l₁, l₀ = y :: l₁ := by
    cases l₀ with
    | nil => cases el
    | cons y l₁ => exact ⟨y,l₁,rfl⟩
  obtain ⟨z,m₁,rfl⟩ : ∃ y l₁, m₀ = y :: l₁ := by
    cases m₀ with
    | nil => cases em
    | cons y l₁ => exact ⟨y,l₁,rfl⟩
  obtain ⟨ey,rfl⟩ := List.cons.inj el
  obtain ⟨ez,rfl⟩ := List.cons.inj em
  -- the two cut trees
  obtain ⟨x₀,rfl,gx₀⟩ : ∃ x₀ : ι, y = .hit ⟨lit c true,(Expansion.one x₀ : Expansion ι)⟩ ∧ g x₀ = x := by
    cases y with
    | gap => cases ey
    | hit w =>
      obtain ⟨A,t⟩ := w
      have q : thin c x = Val.rename g ⟨A,t⟩ := Cell.hit.inj ey
      obtain rfl : lit c true = A := congrArg Sigma.fst q
      have q := eq_of_heq (Sigma.mk.inj q).2
      have q : ({x} : Multiset ℕ) = (Expansion.terms t).map g := congrArg Expansion.terms q
      obtain ⟨x₀,h,rfl⟩ := Multiset.map_eq_singleton.mp q.symm
      exact ⟨x₀,congrArg (fun t => Cell.hit (⟨lit c true,t⟩ : Val ι)) (expansion_ext h),rfl⟩
  obtain ⟨T₀,rfl,kT⟩ : ∃ T₀ : Expansion κ, z = .hit ⟨lit c false,T₀⟩ ∧ T = Expansion.map k T₀ := by
    cases z with
    | gap => cases ez
    | hit w =>
      obtain ⟨A,t⟩ := w
      have q : wide c T = Val.rename k ⟨A,t⟩ := Cell.hit.inj ez
      obtain rfl : lit c false = A := congrArg Sigma.fst q
      exact ⟨t,rfl,eq_of_heq (Sigma.mk.inj q).2⟩
  have Ni : N i = some ⟨lit c true,(Expansion.one x₀ : Expansion ι)⟩ := (List.cons.inj fN.slots).1
  have Mj : M j = some ⟨lit c false,T₀⟩ := (List.cons.inj fM.slots).1
  have tN : Atomic.terms (N L.x) = {x₀} := by
    change Atomic.terms (N i) = _; rw [Ni]; rfl
  have tM : Atomic.terms (M R.x) = T₀.terms := by
    change Atomic.terms (M j) = _; rw [Mj]; rfl
  have used (q : ι) : L.used q ↔ q = x₀ := by
    rw [← (Atomic.terms_spec (L:=L) dN).2 q,tN]; exact Multiset.mem_singleton
  have ok' : Allowed L R := fun _ => by
    obtain ⟨t,h⟩ := Multiset.exists_mem_of_ne_zero T₀.nonempty
    exact ⟨⟨t,((Atomic.terms_spec (L:=R) dM).2 t).mp (tM ▸ h)⟩⟩
  have F := Gentzen.Graft.allocated f' ok' dN dM fN fM
  rw [tN,Gentzen.Graft.clones_one] at F
  -- names of the new wires
  let h : Wires L R → ℕ := Sum.elim (fun q => g q.1) fun q => k q.2
  have nu {q : ι} {q' : κ} : g q ≠ k q' := by
    intro eq
    have r₁ : ∃ s, (g q,s) ∈ ends (tag g (.hit ⟨lit c true,(Expansion.one x₀ : Expansion ι)⟩ :: l₁)) := by
      obtain ⟨y,q₁⟩ := dN.used (q,true)
      obtain ⟨w,w₁,w₂⟩ : ∃ w, N y = some w ∧ (q,true) ∈ w.toks := by
        cases n : N y with
        | none => rw [Perm.toksAt_of_none n] at q₁; exact (Multiset.notMem_zero _ q₁).elim
        | some w => rw [Perm.toksAt_of_some n] at q₁; exact ⟨w,rfl,q₁⟩
      have y₁ : y ∈ i :: zs := (e.2 y).mpr (by rw [dN.type w₁]; simp)
      have : some w ∈ (i :: zs).map N := List.mem_map.mpr ⟨y,y₁,w₁⟩
      rw [fN.slots] at this
      obtain ⟨c',c₁,c₂⟩ := List.mem_map.mp this
      cases c' with
      | gap => cases c₂
      | hit w' =>
        cases c₂
        refine ⟨true,?_⟩
        rw [ends_tag']
        exact Multiset.mem_map.mpr ⟨_,mem_ends c₁ w₂,rfl⟩
    have r₂ : ∀ s, (k q',s) ∈ ends (tag k (.hit ⟨lit c false,T₀⟩ :: m₁)) := by
      intro s
      obtain ⟨y,q₁⟩ := dM.used (q',s)
      obtain ⟨w,w₁,w₂⟩ : ∃ w, M y = some w ∧ (q',s) ∈ w.toks := by
        cases n : M y with
        | none => rw [Perm.toksAt_of_none n] at q₁; exact (Multiset.notMem_zero _ q₁).elim
        | some w => rw [Perm.toksAt_of_some n] at q₁; exact ⟨w,rfl,q₁⟩
      have y₁ : y ∈ j :: ws := (d.2 y).mpr (by rw [dM.type w₁]; simp)
      have : some w ∈ (j :: ws).map M := List.mem_map.mpr ⟨y,y₁,w₁⟩
      rw [fM.slots] at this
      obtain ⟨c',c₁,c₂⟩ := List.mem_map.mp this
      cases c' with
      | gap => cases c₂
      | hit w' =>
        cases c₂
        rw [ends_tag']
        exact Multiset.mem_map.mpr ⟨_,mem_ends c₁ w₂,rfl⟩
    obtain ⟨s,r₁⟩ := r₁
    rw [eq] at r₁
    rw [el,em] at dis
    exact Multiset.disjoint_left.mp dis r₁ (r₂ s)
  have ih : Function.Injective h := by
    rintro (p|⟨p,p'⟩) (q|⟨q,q'⟩) eq
    · exact congrArg Sum.inl (Subtype.ext (ig eq))
    · exact (nu eq).elim
    · exact (nu eq.symm).elim
    · refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) (ik eq))
      exact ((used _).mp p.2).trans ((used _).mp q.2).symm
  have V := (Gentzen.Graft.flat_view (a:=signOut f' ok')
    (Atomic.substitute_decodes f' ok' dN dM) F o ih).1
  have rows : tag h (l₁.map (dye (allocate ok' dN dM).replace) ++ tag (Gentzen.Graft.copy L R x₀) m₁) =
      yanked x T (tag g l₁ ++ tag k m₁) := by
    unfold yanked
    rw [List.map_append]
    refine List.map_append.trans (congrArg₂ _ ?_ ?_)
    · refine (row_sub fun q s hq => ?_).symm
      by_cases e₀ : q = x₀
      · subst e₀
        have sf : s = false := by
          cases s with
          | false => rfl
          | true =>
            have nd := su.nd
            rw [Compound.ends_cons] at nd
            refine (add_apart nd (u:=(x,true)) ?_ ?_).elim
            · change (x,true) ∈ supp (lit c true) (Expansion.one x : Expansion ℕ)
              exact (congrArg ((x,true) ∈ ·) (supp_lit (a:=c) (s:=true)
                (Expansion.one x : Expansion ℕ))).mpr (by simp [Expansion.one])
            · change _ ∈ ends (tag g l₁)
              rw [ends_tag',← gx₀]
              exact Multiset.mem_map.mpr ⟨_,hq,rfl⟩
        subst sf
        have mt : q ∈ Atomic.terms (N L.x) := by rw [tN]; exact Multiset.mem_singleton_self _
        have e₁ : put x true T (g q,false) = T := ite_eq_left (by rw [gx₀]; rfl)
        rw [e₁,kT]
        apply expansion_ext
        simp only [Atomic.Allocation.replace,dite_eq_left mt,Expansion.map,Multiset.map_map,tM]
        rfl
      · have mt : q ∉ Atomic.terms (N L.x) := by rw [tN]; exact fun w => e₀ (Multiset.mem_singleton.mp w)
        have e₁ : put x true T (g q,s) = .one (g q) := ite_eq_right fun w =>
          e₀ (ig ((congrArg Prod.fst w).trans gx₀.symm))
        rw [e₁]
        apply expansion_ext
        simp only [Atomic.Allocation.replace,dite_eq_right mt,Expansion.map,Expansion.one,
          Multiset.map_singleton]
        rfl
    · rw [← dye_one]
      refine (row_sub fun q s _ => ?_).symm
      have e₁ : put x true T (k q,s) = .one (k q) := ite_eq_right fun w =>
        nu ((gx₀.trans (congrArg Prod.fst w).symm))
      rw [e₁]
      apply expansion_ext
      simp only [Gentzen.Graft.copy,dite_eq_left ((used x₀).mpr rfl),Expansion.map,Expansion.one,
        Multiset.map_singleton]
      rfl
  rw [rows] at V
  have s₁ : Atomic.Same L (Port.of X (x:=i) (a:=c) (s:=true) hX) := ⟨rfl,rfl,iso_refl _⟩
  have s₂ : Atomic.Same R (Port.of Y (x:=j) (a:=c) (s:=false) hY) := ⟨rfl,rfl,iso_refl _⟩
  have ok := (Atomic.allowed_congr s₁ s₂).mp ok'
  exact ⟨ok,V.map (Atomic.compose_congr s₁ s₂ f' ok' f ok)⟩

/-! ## Presentations -/

lemma port_width {s : Bool} {hX : Γ i = some (lit c s)} {t : Expansion ℕ} (gx : Perm.Incomp Γ)
    (e : Enumerates Γ (i :: zs)) (u : View X (i :: zs) (.hit ⟨lit c s,t⟩ :: l))
    (su : Sound (.hit ⟨lit c s,t⟩ :: l)) :
    t.terms.card = (Port.of X (x:=i) (a:=c) (s:=s) hX).mult := by
  obtain ⟨ι,_,a,N,l₀,g,ig,dN,fN,el⟩ := signed_view gx e u su
  let L : Port := ⟨Γ,i,c,s,hX,X,ι,a⟩
  have : L.mult = (Port.of X (x:=i) (a:=c) (s:=s) hX).mult := by
    rw [Port.mult_eq,Port.mult_eq]; rfl
  rw [← this]
  obtain ⟨y,l₁,rfl⟩ : ∃ y l₁, l₀ = y :: l₁ := by
    cases l₀ with
    | nil => cases el
    | cons y l₁ => exact ⟨y,l₁,rfl⟩
  obtain ⟨ey,-⟩ := List.cons.inj el
  cases y with
  | gap => cases ey
  | hit w =>
    obtain ⟨A,t₀⟩ := w
    have q : (⟨lit c s,t⟩ : Val ℕ) = Val.rename g ⟨A,t₀⟩ := Cell.hit.inj ey
    obtain rfl : lit c s = A := congrArg Sigma.fst q
    have q : t.terms = (Expansion.terms t₀).map g :=
      congrArg Expansion.terms (eq_of_heq (Sigma.mk.inj q).2)
    have Ni : N i = some ⟨lit c s,t₀⟩ := (List.cons.inj fN.slots).1
    have tN : Atomic.terms (N L.x) = Expansion.terms t₀ := by
      change Atomic.terms (N i) = _; rw [Ni]; rfl
    obtain ⟨nd,sp⟩ := Atomic.terms_spec (L:=L) dN
    rw [q,Multiset.card_map,← tN]
    exact (Nat.subtype_card (⟨_,nd⟩ : Finset ι) sp).symm

lemma enumerate_at (a : Target Γ) (h : Γ i ≠ none) : ∃ zs, Enumerates Γ (i :: zs) := by
  obtain ⟨zs,e⟩ := enumerate a.fin
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ((e.2 i).mpr h)
  have pm : (p ++ i :: q).Perm (i :: (p ++ q)) := List.perm_middle
  exact ⟨p ++ q,pm.nodup_iff.mp e.1,fun z => pm.mem_iff.symm.trans (e.2 z)⟩

/-- A proof with a used literal root has a presentation with that tree first. The wires may
be chosen even or odd. -/
lemma present {s : Bool} {hX : Γ i = some (lit c s)} (a : Target Γ) (jX : JoinOK X)
    (used : Nonempty (Port.of X (x:=i) (a:=c) (s:=s) hX).Hit) (b : ℕ) :
    ∃ (zs : List Addr) (t : Expansion ℕ) (l : Rows), Enumerates Γ (i :: zs) ∧
      View X (i :: zs) (.hit ⟨lit c s,t⟩ :: l) ∧ Sound (.hit ⟨lit c s,t⟩ :: l) ∧
      ∀ u ∈ ends (.hit ⟨lit c s,t⟩ :: l), ∃ n, u.1 = 2 * n + b := by
  let L := Port.of X (x:=i) (a:=c) (s:=s) hX
  obtain ⟨zs,e⟩ := enumerate_at a (i:=i) (by rw [hX]; simp)
  obtain ⟨N,d⟩ := L.d.decode jX
  obtain ⟨l₀,F⟩ := Gentzen.Graft.flat_exists d e
  let f : L.ι → ℕ := fun q => 2 * Gentzen.Graft.serial q + b
  have inj : Function.Injective f := fun p q h => Gentzen.Graft.serial_inj (by
    change 2 * _ + b = 2 * _ + b at h; omega)
  obtain ⟨V,so⟩ := Gentzen.Graft.flat_view d F a.inc inj
  cases l₀ with
  | nil => cases F.slots
  | cons y l₁ =>
    have ty : some (lit c s) = some y.ty := hX.symm.trans (List.cons.inj F.types).1
    have ty : lit c s = y.ty := Option.some.inj ty
    have Ni : N i = y.val := (List.cons.inj F.slots).1
    obtain ⟨q⟩ := used
    have hq := ((Atomic.terms_spec (L:=L) d).2 q.1).mpr q.2
    cases y with
    | gap =>
      have : Atomic.terms (N L.x) = 0 := by change Atomic.terms (N i) = 0; rw [Ni]; rfl
      rw [this] at hq
      exact (Multiset.notMem_zero _ hq).elim
    | hit w =>
      obtain ⟨A,t⟩ := w
      cases ty
      refine ⟨zs,Expansion.map f t,tag f l₁,e,V,so,fun u m => ?_⟩
      have m : u ∈ ends (tag f (.hit ⟨lit c s,t⟩ :: l₁)) := m
      rw [ends_tag'] at m
      obtain ⟨v,-,rfl⟩ := Multiset.mem_map.mp m
      exact ⟨_,rfl⟩

lemma view_swap {p q : Rows} (v : View Z (zs ++ ws) (p ++ q)) (n : zs.length = p.length) :
    View Z (ws ++ zs) (q ++ p) := by
  obtain ⟨t,N,d,k⟩ := v
  unfold FitsAt at t
  rw [List.map_append,Compound.ctx_app,List.map_append] at t
  obtain ⟨a,b⟩ := List.append_inj t (by simp [Compound.ctx,n])
  have s := d.slots
  rw [List.map_append,List.map_append] at s
  obtain ⟨c,e⟩ := List.append_inj s (by simp [n])
  refine ⟨by simp [FitsAt,a,b],N,⟨by simp [c,e],fun z m => d.off z ?_⟩,k⟩
  simpa [and_comm] using m

/-! ## McKinley's step and G8a -/

lemma head_lit {s : Bool} {v : Val ℕ} (hX : Γ i = some (lit c s))
    (p : View X (i :: zs) (.hit v :: l)) : ∃ t : Expansion ℕ, v = ⟨lit c s,t⟩ := by
  have h : some (lit c s) = some v.1 := hX.symm.trans (List.cons.inj p.1).1
  obtain ⟨A,t⟩ := v
  cases h
  exact ⟨t,rfl⟩

lemma apart_of_parity {l m : Rows} (h : ∀ u ∈ ends l, ∃ n, u.1 = 2 * n + 0)
    (k : ∀ u ∈ ends m, ∃ n, u.1 = 2 * n + 1) : Disjoint (ends l) (ends m) := by
  refine Multiset.disjoint_left.mpr fun a b => ?_
  obtain ⟨n,p⟩ := h _ a
  obtain ⟨n',q⟩ := k _ b
  omega

/-- The positive port lies in X and has one wire. The reducts are exactly the orientation of
G8a that substitutes the wires of Y for it. -/
theorem reaches_iff (f : Compound.Frame Γ Δ Ω i j (lit c true)) (a : Target Γ) (b : Target Δ)
    (o : Perm.Incomp Ω) (jX : JoinOK X) (jY : JoinOK Y)
    (one : (Port.of X (a:=c) (s:=true) f.first).mult = 1)
    (used : Nonempty (Port.of Y (a:=c) (s:=false) f.second).Hit) :
    Reaches i j X Y Z ↔ Go (f.atom X Y) Z := by
  constructor
  · rintro ⟨zs,ws,p,q,l,m,r,e,d,u,v,su,sv,dis,st,w⟩
    obtain ⟨t,rfl⟩ := head_lit f.first u
    obtain ⟨T,rfl⟩ := head_lit (s:=false) f.second v
    have k := port_width (hX:=f.first) a.inc e u su
    rw [one] at k
    obtain ⟨x,rfl⟩ := Grid.one_of_card k
    obtain ⟨ok,z⟩ := yank_view (f.atom X Y) a.inc b.inc o e d u v su sv dis
    obtain rfl := yank_result st
    exact ⟨ok,z.iso w⟩
  · rintro ⟨ok,iso⟩
    have h : Nonempty (Port.of X (a:=c) (s:=true) f.first).Hit := by
      by_contra no
      have : (Port.of X (a:=c) (s:=true) f.first).mult = 0 := by
        have : IsEmpty (Port.of X (a:=c) (s:=true) f.first).Hit := not_nonempty_iff.mp no
        exact Nat.card_of_isEmpty
      omega
    obtain ⟨zs,t,l,e,u,su,pu⟩ := present a jX h 0
    obtain ⟨ws,T,m,d,v,sv,pv⟩ := present b jY used 1
    have k := port_width (hX:=f.first) a.inc e u su
    rw [one] at k
    obtain ⟨x,rfl⟩ := Grid.one_of_card k
    have dis := apart_of_parity pu pv
    obtain ⟨_,z⟩ := yank_view (f.atom X Y) a.inc b.inc o e d u v su sv dis
    exact ⟨zs,ws,_,_,l,m,_,e,d,u,v,su,sv,dis,yank_run,z.map iso⟩

/-- The positive port lies in Y and has one wire. The reducts are exactly the other
orientation. -/
theorem reaches_iff' (f : Compound.Frame Γ Δ Ω i j (lit c false)) (a : Target Γ) (b : Target Δ)
    (o : Perm.Incomp Ω) (jX : JoinOK X) (jY : JoinOK Y)
    (one : (Port.of Y (a:=c) (s:=true) f.second).mult = 1)
    (used : Nonempty (Port.of X (a:=c) (s:=false) f.first).Hit) :
    Reaches i j X Y Z ↔ Go (f.atom X Y).swap Z := by
  constructor
  · rintro ⟨zs,ws,p,q,l,m,r,e,d,u,v,su,sv,dis,st,w⟩
    obtain ⟨T,rfl⟩ := head_lit f.first u
    obtain ⟨t,rfl⟩ := head_lit (s:=true) f.second v
    have k := port_width (hX:=f.second) b.inc d v sv
    rw [one] at k
    obtain ⟨x,rfl⟩ := Grid.one_of_card k
    obtain ⟨ok,z⟩ := yank_view (f.atom X Y).swap b.inc a.inc o d e v u sv su dis.symm
    obtain rfl := yank_turned st
    unfold yanked at z
    rw [List.map_append] at z
    have z := view_swap z (by simpa using Nat.succ.inj v.1.length)
    rw [← List.map_append] at z
    exact ⟨ok,z.iso w⟩
  · rintro ⟨ok,iso⟩
    have h : Nonempty (Port.of Y (a:=c) (s:=true) f.second).Hit := by
      by_contra no
      have : (Port.of Y (a:=c) (s:=true) f.second).mult = 0 := by
        have : IsEmpty (Port.of Y (a:=c) (s:=true) f.second).Hit := not_nonempty_iff.mp no
        exact Nat.card_of_isEmpty
      omega
    obtain ⟨zs,T,l,e,u,su,pu⟩ := present a jX used 0
    obtain ⟨ws,t,m,d,v,sv,pv⟩ := present b jY h 1
    have k := port_width (hX:=f.second) b.inc d v sv
    rw [one] at k
    obtain ⟨x,rfl⟩ := Grid.one_of_card k
    have dis := apart_of_parity pu pv
    obtain ⟨_,z⟩ := yank_view (f.atom X Y).swap b.inc a.inc o d e v u sv su dis.symm
    unfold yanked at z
    rw [List.map_append] at z
    have z := view_swap z (by simpa using Nat.succ.inj v.1.length)
    rw [← List.map_append] at z
    exact ⟨zs,ws,_,_,l,m,_,e,d,u,v,su,sv,dis,.head .turn yank_run,z.map iso⟩

/-- So there is exactly one reduct up to isomorphism, and it is a result of G8b. -/
theorem single_reduct (f : Compound.Frame Γ Δ Ω i j (lit c true)) (a : Target Γ) (b : Target Δ)
    (o : Perm.Incomp Ω) (jX : JoinOK X) (jY : JoinOK Y)
    (one : (Port.of X (a:=c) (s:=true) f.first).mult = 1)
    (used : Nonempty (Port.of Y (a:=c) (s:=false) f.second).Hit) :
    ∃ Z, Reaches i j X Y Z ∧ Compound.Reduce f X Y Z ∧
      ∀ Z', Reaches i j X Y Z' → Z.toData.Iso Z'.toData := by
  have ok : Allowed (Port.of X (a:=c) (s:=true) f.first) (Port.of Y (a:=c) (s:=!true) f.second) :=
    fun _ => used
  have g : Go (f.atom X Y) (compose (f.atom X Y) ok) := ⟨ok,iso_refl _⟩
  refine ⟨_,(reaches_iff f a b o jX jY one used).mpr g,.inl g,fun Z' h => ?_⟩
  obtain ⟨_,k⟩ := (reaches_iff f a b o jX jY one used).mp h
  exact k

end PWS.LKStar.McKinley
