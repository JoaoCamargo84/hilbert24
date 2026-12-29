import ProofsWithoutSyntax.LKStarOutsidePairs

/-!
# The order of repairs matters

The conjunction rebuilt last has all edges between its two sides. A conjunction that was
rebuilt earlier has two copies in the later context, and there are no edges between them.
So two orders of repairs can end at different proofs that both pass the test of G6. For the
same reason a repair of a root that passes can change the proof.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Mend

open PWS.LKStar.Formula Hughes Hughes.Linking
open Image (Annals JoinOK)
open Perm (Addr ASeq)

variable {Γ Δ Θ : ASeq} {A B C D : Formula} {c z w : Addr} {X Y Z V : Linking Γ}

/-! ## Couples of one linking among those of another -/

/-- The couples of X, with their ends and all their edges, are among those of Y. -/
def Sub (X : Linking Γ) (Y : Linking Δ) : Prop :=
  ∃ e : X.ι → Y.ι, Function.Injective e ∧
    (∀ u v, X.C.Adj u v ↔ Y.C.Adj (e u.1,u.2) (e v.1,v.2)) ∧
      ∀ u, Y.loc (e u.1,u.2) = X.loc u

lemma Sub.refl (X : Linking Γ) : Sub X X :=
  ⟨id,Function.injective_id,fun _ _ => Iff.rfl,fun _ => rfl⟩

lemma Sub.trans {X : Linking Γ} {Y : Linking Δ} {Z : Linking Θ} (h : Sub X Y) (k : Sub Y Z) :
    Sub X Z := by
  obtain ⟨e,i,a,b⟩ := h
  obtain ⟨f,j,p,q⟩ := k
  exact ⟨f ∘ e,j.comp i,fun u v => (a u v).trans (p _ _),fun u => (q _).trans (b u)⟩

lemma Sub.of_iso {X : Linking Γ} {Y : Linking Δ} (h : X.Iso Y) : Sub X Y :=
  ⟨h.choose,h.choose.injective,h.choose_spec.1,h.choose_spec.2⟩

lemma sub_keep (K : Set X.ι) : Sub (X.keep K) X :=
  ⟨Subtype.val,Subtype.val_injective,fun _ _ => Iff.rfl,fun _ => rfl⟩

/-- A failing root stays failing. -/
lemma Sub.tight (h : Sub X Y) (t : TightAt Y z) : TightAt X z := by
  obtain ⟨e,_,a,b⟩ := h
  intro x y w q c d i r
  refine (a x y).mpr (t (x:=(e x.1,x.2)) (y:=(e y.1,y.2)) (w:=(e w.1,w.2)) ?_ ((a _ _).mp c)
    ((a _ _).mp d) ?_ ?_)
  · rw [b]; exact q
  · rw [b,b,b]; exact i
  · rw [b,b]; exact r

lemma sub_lifts {e : X.ι → Y.ι}
    (a : ∀ u v, X.C.Adj u v ↔ Y.C.Adj (e u.1,u.2) (e v.1,v.2))
    (b : ∀ u, Y.loc (e u.1,u.2) = X.loc u) (l : X.Lifts Set.univ) : Y.Lifts (Set.range e) := by
  rintro ⟨_,s⟩ ⟨i,rfl⟩ y r
  rw [b (i,s)] at r
  obtain ⟨v,_,p,q⟩ := l (u:=(i,s)) trivial r
  exact ⟨(e v.1,v.2),⟨_,rfl⟩,(a (i,s) v).mp p,by rw [b v]; exact q⟩

/-- Couples that lift by themselves are never garbage. -/
lemma Sub.core (h : Sub X Y) (l : X.Lifts Set.univ) : Sub X Y.core := by
  obtain ⟨e,i,a,b⟩ := h
  exact ⟨fun j => ⟨e j,(sub_lifts a b l).sub_hub ⟨j,rfl⟩⟩,
    fun _ _ q => i (congrArg Subtype.val q),a,b⟩

lemma Sub.carry {S : Set Loc} {φ : Loc → Loc} {h : Carry Γ Δ S φ} {K : Set X.ι} {J : Set Y.ι}
    {k : ∀ u, u.1 ∈ K → X.loc u ∈ S} {k' : ∀ u, u.1 ∈ J → Y.loc u ∈ S} {e : X.ι → Y.ι}
    (i : Function.Injective e) (a : ∀ u v, X.C.Adj u v ↔ Y.C.Adj (e u.1,u.2) (e v.1,v.2))
    (b : ∀ u, Y.loc (e u.1,u.2) = X.loc u) (s : ∀ i, i ∈ K → e i ∈ J) :
    Sub (X.carry K h k) (Y.carry J h k') :=
  ⟨fun j => ⟨e j.val,s _ j.property⟩,fun _ _ q => Subtype.ext (i (congrArg Subtype.val q)),
    fun u v => a (u.1.val,u.2) (v.1.val,v.2),fun u => congrArg φ (b (u.1.val,u.2))⟩

/-- Couples that do not move. -/
lemma Sub.still {S : Set Loc} {φ : Loc → Loc} {h : Carry Δ Θ S φ} {V : Linking Γ} {Y : Linking Δ}
    {J : Set Y.ι} {k : ∀ u, u.1 ∈ J → Y.loc u ∈ S} (g : Sub V Y)
    (m : ∀ j : Y.ι, (∀ s, ∃ u, Y.loc (j,s) = V.loc u) → j ∈ J)
    (f : ∀ u, φ (V.loc u) = V.loc u) : Sub V (Y.carry J h k) := by
  obtain ⟨e,i,a,b⟩ := g
  refine ⟨fun j => ⟨e j,m _ fun s => ⟨(j,s),b (j,s)⟩⟩,fun _ _ q => i (congrArg Subtype.val q),a,
    fun u => ?_⟩
  exact (congrArg φ (b u)).trans (f u)

lemma Sub.project (h : Sub X Y) (m : Γ c = some (conj A B)) (b : Bool) :
    Sub (X.project m b) (Y.project m b) := by
  obtain ⟨e,i,a,l⟩ := h
  refine Sub.carry i a l fun j n s => ?_
  rw [l (j,s)]
  exact n s

lemma Sub.conjoin {X X' : Linking Δ} {Y Y' : Linking Θ} (h : Sub X X') (k : Sub Y Y')
    (f : Plant Δ Γ c z false A B) (g : Plant Θ Γ w z true A B) :
    Sub (X.conjoin Y f g) (X'.conjoin Y' f g) := by
  obtain ⟨e,i,a,b⟩ := h
  obtain ⟨e',i',a',b'⟩ := k
  refine ⟨Sum.map e e',i.sumMap i',?_,?_⟩
  · rintro ⟨u|u,s⟩ ⟨v|v,t⟩
    · exact a (u,s) (v,t)
    · refine and_congr ?_ ?_
      · change (X.loc (u,s)).1 = _ ↔ (X'.loc (e u,s)).1 = _
        rw [b (u,s)]
      · change (Y.loc (v,t)).1 = _ ↔ (Y'.loc (e' v,t)).1 = _
        rw [b' (v,t)]
    · refine and_congr ?_ ?_
      · change (X.loc (v,t)).1 = _ ↔ (X'.loc (e v,t)).1 = _
        rw [b (v,t)]
      · change (Y.loc (u,s)).1 = _ ↔ (Y'.loc (e' u,s)).1 = _
        rw [b' (u,s)]
    · exact a' (u,s) (v,t)
  · rintro ⟨u|u,s⟩
    · exact congrArg (plant c z false) (b (u,s))
    · exact congrArg (plant w z true) (b' (u,s))

lemma Sub.invert (h : Γ c = some A) (r : Room Γ c) (s : Sub X Y) :
    Sub (invert A c h r X) (invert A c h r Y) := by
  induction A generalizing Γ c with
  | lit => exact s
  | disj A B i j =>
    have whole {Γ Δ : ASeq} {X Y : Linking Γ} {φ} {g : Carry Γ Δ Set.univ φ} (s : Sub X Y) :
        Sub (X.carry Set.univ g fun _ _ => trivial) (Y.carry Set.univ g fun _ _ => trivial) := by
      obtain ⟨e,i,a,b⟩ := s
      exact Sub.carry i a b fun _ _ => trivial
    exact whole (j _ _ (i _ _ (whole s)))
  | conj A B i j => exact Sub.conjoin (i _ _ (s.project h false)) (j _ _ (s.project h true)) _ _

/-! ## Couples away from the root -/

/-- No end lies at the root c. -/
def Away (X : Linking Γ) (c : Addr) : Prop := ∀ u, (X.loc u).1 ≠ c

lemma Sub.away {X : Linking Γ} {Y : Linking Δ} (h : Sub X Y) (k : Away Y c) : Away X c := by
  obtain ⟨e,_,_,b⟩ := h
  intro u
  rw [← b]; exact k _

lemma project_away (V : Linking Γ) (o : Away V c) (h : Γ c = some (conj A B)) (b : Bool) :
    Sub V (V.project h b) := by
  refine Sub.still (Sub.refl V) (fun j _ s n => o (j,s) n.1) fun u => ?_
  exact strip_off (o u)

/-- A copy of them is in the rebuilt proof. -/
lemma invert_away (h : Γ c = some A) (r : Room Γ c) (V : Linking Γ) (o : Away V c) :
    Sub V (invert A c h r V) := by
  induction A generalizing Γ c with
  | lit => exact Sub.refl V
  | disj A B i j =>
    have off (u) := r.fresh.off (V.leaf u).live
    let V₀ := V.carry Set.univ (opening h r) (fun _ _ => trivial)
    have s : Sub V V₀ := Sub.still (Sub.refl V) (fun _ _ => trivial) fun u => unpar_off (o u)
    have loc₀ (u : Token V₀.ι) : V₀.loc u = V.loc (u.1.val,u.2) := unpar_off (o _)
    have a := i (c:=0 :: c) split_low (room_child r) V₀ fun u => by rw [loc₀]; exact (off _).1
    have b := j (c:=1 :: c) split_high (room_child r) V₀ fun u => by rw [loc₀]; exact (off _).2
    exact Sub.still (s.trans (b.trans (a.invert _ _))) (fun _ _ => trivial)
      fun u => par_off (off u)
  | conj A B i j =>
    have s := project_away V o h false
    have k := i (c:=c) (update_self_eq A) (r.update A) (V.project h false) (by
      intro u e
      refine o (u.1.val,u.2) ?_
      by_contra n
      have : (V.project h false).loc u = V.loc (u.1.val,u.2) := by
        change strip c (V.loc (u.1.val,u.2)) = _
        exact strip_off n
      rw [this] at e
      exact n e)
    obtain ⟨e,x,a,b⟩ := s.trans k
    refine ⟨Sum.inl ∘ e,Sum.inl_injective.comp x,a,fun u => ?_⟩
    refine (congrArg (plant c c false) (b u)).trans (plant_off (o u))

/-- No end is moved to another root. -/
lemma invert_keeps (h : Γ c = some A) (r : Room Γ c) (V : Linking Γ) (n : z ≠ c)
    (o : Away V z) : Away (invert A c h r V) z := by
  induction A generalizing Γ c with
  | lit => exact o
  | disj A B i j =>
    intro u
    let V₀ := V.carry Set.univ (opening h r) (fun _ _ => trivial)
    let V₁ := Mend.invert A (0 :: c) split_low (room_child r) V₀
    let V₂ := Mend.invert B (1 :: c) split_high (room_child r) V₁
    change (par c (V₂.loc (u.1.val,u.2))).1 ≠ z
    generalize hv : ((u.1.val,u.2) : Token V₂.ι) = v
    by_cases e₀ : (V₂.loc v).1 = 0 :: c
    · unfold par; rw [ite_eq_left e₀]; exact n.symm
    by_cases e₁ : (V₂.loc v).1 = 1 :: c
    · unfold par; rw [ite_eq_right e₀,ite_eq_left e₁]; exact n.symm
    rw [par_off ⟨e₀,e₁⟩]
    by_cases n₀ : z = 0 :: c
    · rw [n₀]; exact e₀
    by_cases n₁ : z = 1 :: c
    · rw [n₁]; exact e₁
    refine j (c:=1 :: c) split_high (room_child r) V₁ n₁
      (i (c:=0 :: c) split_low (room_child r) V₀ n₀ fun x => ?_) v
    change (unpar c (V.loc (x.1.val,x.2))).1 ≠ z
    by_cases e : (V.loc (x.1.val,x.2)).1 = c
    · obtain ⟨b,p,q,_⟩ := (V.leaf (x.1.val,x.2)).at_disj h e
      rw [q,unpar_at]
      cases b
      · exact fun k => n₀ k.symm
      · exact fun k => n₁ k.symm
    · rw [unpar_off e]; exact o _
  | conj A B i j =>
    have side (b : Bool) : Away (V.project h b) z := by
      intro u
      change (strip c (V.loc (u.1.val,u.2))).1 ≠ z
      unfold strip
      split
      · exact n.symm
      · exact o _
    have out {Δ : ASeq} {Y : Linking Δ} {b : Bool} (k : Away Y z) (u) :
        (plant c c b (Y.loc u)).1 ≠ z := by
      unfold plant
      split
      · exact n.symm
      · exact k u
    rintro ⟨u|u,s⟩
    · exact out (i (c:=c) (update_self_eq A) (r.update A) _ n (side false)) (u,s)
    · exact out (j (c:=c) (update_self_eq B) (r.update B) _ n (side true)) (u,s)

/-! ## Full conjunctions -/

/-- All edges between the two sides of the root c. -/
def Full (X : Linking Γ) (c : Addr) : Prop := ∀ u v p q, X.loc u = (c,false :: p) →
  X.loc v = (c,true :: q) → X.C.Adj u v

lemma Full.iso (h : X.Iso Y) (f : Full X c) : Full Y c := by
  obtain ⟨e,_,a,b⟩ := Sub.of_iso h.symm
  intro u v p q k l
  exact (a u v).mpr (f _ _ p q ((b u).trans k) ((b v).trans l))

lemma Full.core (f : Full X c) : Full X.core c := fun u v p q k l =>
  f (u.1.val,u.2) (v.1.val,v.2) p q k l

/-- A conjunction is full directly after it is rebuilt. -/
theorem invert_full (h : Γ c = some (conj A B)) (r : Room Γ c) :
    Full (invert (conj A B) c h r X) c := by
  have at_ {Δ : ASeq} {Y : Linking Δ} {b d : Bool} {p : Path} {u}
      (k : plant c c b (Y.loc u) = (c,d :: p)) : (Y.loc u).1 = c ∧ b = d := by
    by_cases e : (Y.loc u).1 = c
    · rw [show Y.loc u = (c,(Y.loc u).2) from Prod.ext e rfl,plant_at] at k
      exact ⟨e,(List.cons.inj (congrArg Prod.snd k)).1⟩
    · rw [plant_off e] at k
      exact (e (congrArg Prod.fst k)).elim
  rintro ⟨u|u,s⟩ ⟨v|v,t⟩ p q k l
  · cases (at_ (u:=(v,t)) l).2
  · exact ⟨(at_ (u:=(u,s)) k).1,(at_ (u:=(v,t)) l).1⟩
  · cases (at_ (u:=(u,s)) k).2
  · cases (at_ (u:=(u,s)) k).2

/-- Rebuilding a conjunction changes every proof in which it is not full, also if the
root passes the test. -/
theorem rebuild_changes (h : Γ c = some (conj A B)) (r : Room Γ c) (n : ¬ Full X c) :
    ¬ (invert (conj A B) c h r X).core.Iso X :=
  fun i => n ((invert_full h r).core.iso i)

/-- If couples away from z lift and use both sides of w, then after z is rebuilt the root w is
not full. -/
theorem two_copies (h : Γ z = some (conj A B)) (r : Room Γ z) (l : V.Lifts Set.univ)
    (o : Away V z) (s : Sub V Y) {u v : Token V.ι} {p q : Path} (a : V.loc u = (w,false :: p))
    (b : V.loc v = (w,true :: q)) : ¬ Full (invert (conj A B) z h r Y).core w := by
  have still (d : Bool) : Away (V.project h d) z := by
    intro u e
    have : (V.project h d).loc u = V.loc (u.1.val,u.2) := by
      change strip z (V.loc (u.1.val,u.2)) = _
      exact strip_off (o _)
    rw [this] at e
    exact o _ e
  obtain ⟨e,_,p₁,q₁⟩ := ((project_away V o h false).trans (invert_away (update_self_eq A)
    (r.update A) _ (still false))).trans ((s.project h false).invert (update_self_eq A) (r.update A))
  obtain ⟨f,_,p₂,q₂⟩ := ((project_away V o h true).trans (invert_away (update_self_eq B)
    (r.update B) _ (still true))).trans ((s.project h true).invert (update_self_eq B) (r.update B))
  let I := invert (conj A B) z h r Y
  have b₁ (x : Token V.ι) : I.loc (.inl (e x.1),x.2) = V.loc x :=
    (congrArg (plant z z false) (q₁ x)).trans (plant_off (o x))
  have b₂ (x : Token V.ι) : I.loc (.inr (f x.1),x.2) = V.loc x :=
    (congrArg (plant z z true) (q₂ x)).trans (plant_off (o x))
  have m₁ (x : V.ι) : (.inl (e x) : I.ι) ∈ I.hub :=
    (sub_lifts (Y:=I) (e:=fun x => .inl (e x)) p₁ b₁ l).sub_hub ⟨x,rfl⟩
  have m₂ (x : V.ι) : (.inr (f x) : I.ι) ∈ I.hub :=
    (sub_lifts (Y:=I) (e:=fun x => .inr (f x)) p₂ b₂ l).sub_hub ⟨x,rfl⟩
  intro k
  have t := k (⟨_,m₁ u.1⟩,u.2) (⟨_,m₂ v.1⟩,v.2) p q ((b₁ u).trans a) ((b₂ v).trans b)
  have t : (invert B z (update_self_eq B) (r.update B) (Y.project h true)).loc (f v.1,v.2) ∈
      {l : Loc | l.1 = z} := t.2
  rw [q₂ v] at t
  exact o v t

/-- Couples that lift and meet a conjunction use both of its sides. -/
lemma both_sides (h : Γ w = some (conj A B)) (l : V.Lifts Set.univ) {u : Token V.ι}
    (e : (V.loc u).1 = w) : ∃ x y p q, V.loc x = (w,false :: p) ∧ V.loc y = (w,true :: q) := by
  obtain ⟨F,k,t⟩ := V.leaf u
  rw [e,h] at k
  cases k
  obtain ⟨b,p,q,g⟩ := spot_conj.mp t
  have q : V.loc u = (w,b :: p) := Prod.ext e q
  obtain ⟨p',a,t'⟩ := spot_exists (cond (!b) B A)
  have at_ (d : Bool) (x : Path) : (raw Γ).Adj (w,d :: x) (w,(!b) :: p') ↔
      Cross (conj A B) (d :: x) ((!b) :: p') :=
    (raw_at (l:=(w,d :: x)) (m:=(w,(!b) :: p')) h).trans (and_iff_right rfl)
  have r : (raw Γ).Adj (V.loc u) (w,(!b) :: p') := by
    rw [q,at_]; cases b <;> exact ⟨⟨_,g⟩,_,t'⟩
  obtain ⟨v,_,adj,no⟩ := l (u:=u) trivial r
  have o := V.hom adj
  rw [q] at o
  have e' : (V.loc v).1 = w := o.1.symm
  obtain ⟨F,k,t''⟩ := V.leaf v
  rw [e',h] at k
  cases k
  obtain ⟨d,p₂,q₂,g₂⟩ := spot_conj.mp t''
  have q₂ : V.loc v = (w,d :: p₂) := Prod.ext e' q₂
  rw [q₂,at_] at no
  have : d = !b := by
    cases b <;> cases d <;> first | rfl | exact (no ⟨⟨_,g₂⟩,_,t'⟩).elim
  subst this
  cases b
  · exact ⟨u,v,p,p₂,q,q₂⟩
  · exact ⟨v,u,p₂,p,q₂,q⟩

/-! ## Two orders -/

/-- X and Y each have one failing root, and the other one does not use it. If every link
over Γ has an end at z or at w, the two orders of repairs of X and Y side by side give
different proofs. -/
theorem orders_differ (a : Perm.Incomp Γ) (hz : Γ z = some (conj A B))
    (hw : Γ w = some (conj C D)) (n : z ≠ w) (lx : X.Lifts Set.univ) (ly : Y.Lifts Set.univ)
    (ny : Nonempty Y.ι) (ox : Away X w) (oy : Away Y z)
    (tx : ¬ TightAt X z) (ty : ¬ TightAt Y w)
    (pin : ∀ (W : Linking Γ) (k : W.ι), ∃ s, (W.loc (k,s)).1 = z ∨ (W.loc (k,s)).1 = w)
    {P : Annals Γ} (i : (ofAnnals P).Iso (X.mix Y)) :
    ∃ P₁ P₂ Q₁ Q₂, Repair P z P₁ ∧ Repair P₁ w P₂ ∧ Repair P w Q₁ ∧ Repair Q₁ z Q₂ ∧
      ¬ P₂.toData.Iso Q₂.toData ∧ ¬ Full (ofAnnals Q₂) w := by
  have sx : Sub X (ofAnnals P) := Sub.trans (Y:=X.mix Y)
    ⟨Sum.inl,Sum.inl_injective,fun _ _ => Iff.rfl,fun _ => rfl⟩ (Sub.of_iso i.symm)
  have sy : Sub Y (ofAnnals P) := Sub.trans (Y:=X.mix Y)
    ⟨Sum.inr,Sum.inr_injective,fun _ _ => Iff.rfl,fun _ => rfl⟩ (Sub.of_iso i.symm)
  have rz : Room Γ z := room_of_incomp a (by rw [hz]; simp)
  have rw_ : Room Γ w := room_of_incomp a (by rw [hw]; simp)
  have fz : ¬ Passes P z := fun k => tx (sx.tight ((passes_iff P hz).mp k))
  have fw : ¬ Passes P w := fun k => ty (sy.tight ((passes_iff P hw).mp k))
  obtain ⟨P₁,p₁⟩ := repair_exists a fz
  obtain ⟨Q₁,q₁⟩ := repair_exists a fw
  have key {R R₁ : Annals Γ} {c : Addr} {S : Linking Γ} (l : S.Lifts Set.univ) (o : Away S c)
      (s : Sub S (ofAnnals R)) (r : Repair R c R₁) : Sub S (ofAnnals R₁) := by
    obtain ⟨F,h,r,_,i⟩ := r
    exact (((invert_away h r S o).trans (s.invert h r)).core l).trans (Sub.of_iso i.symm)
  have fw' : ¬ Passes P₁ w := fun k =>
    ty ((key ly oy sy p₁).tight ((passes_iff P₁ hw).mp k))
  have fz' : ¬ Passes Q₁ z := fun k =>
    tx ((key lx ox sx q₁).tight ((passes_iff Q₁ hz).mp k))
  obtain ⟨P₂,p₂⟩ := repair_exists a fw'
  obtain ⟨Q₂,q₂⟩ := repair_exists a fz'
  have full : Full (ofAnnals P₂) w := by
    obtain ⟨F,h,r,_,i⟩ := p₂
    cases Option.some.inj (h.symm.trans hw)
    exact (invert_full h r).core.iso i.symm
  suffices no : ¬ Full (ofAnnals Q₂) w from
    ⟨P₁,P₂,Q₁,Q₂,p₁,p₂,q₁,q₂,fun same => no (full.iso (ofAnnals_iso.mpr same)),no⟩
  obtain ⟨F,h,r,_,i₂⟩ := q₂
  cases Option.some.inj (h.symm.trans hz)
  -- What remains of Y after its own repair.
  have lax : Y.Lax := by
    obtain ⟨j⟩ := ny
    exact ⟨j,ly.sub_hub (Set.mem_univ j)⟩
  let U := invert (conj C D) w hw rw_ Y
  have lu : U.Lax := invert_lax hw rw_ lax
  have away : Away U.core z := (sub_keep U.hub).away (invert_keeps hw rw_ Y n oy)
  have sub : Sub U.core (ofAnnals Q₁) := by
    obtain ⟨F,h',r',_,i⟩ := q₁
    cases Option.some.inj (h'.symm.trans hw)
    exact (((sub_keep U.hub).trans (sy.invert hw rw_)).core U.core_lifts).trans
      (Sub.of_iso i.symm)
  obtain ⟨j,m⟩ := lu
  obtain ⟨s,e⟩ := pin U.core ⟨j,m⟩
  obtain ⟨u,v,p,q,hu,hv⟩ := both_sides hw U.core_lifts (e.resolve_left (away _))
  exact fun f => two_copies h r U.core_lifts away sub hu hv (f.iso i₂)

end PWS.LKStar.Mend
