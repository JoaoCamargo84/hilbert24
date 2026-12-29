import ProofsWithoutSyntax.LKStarUnitImagePiece

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Formula Graph

variable {ι : Type} {A B : Formula} {name : ι → Option ℕ}
  {G : SimpleGraph (Token ι)} {P Q : Token ι → Path → Prop}
  {g k : Graph ι} {u v : Token ι} {s : Path} {b : Bool}

open PWS.LKStar.Image

/-- The local information supplied by the vertex map of an Annals proof. -/
structure Table (name : ι → Option ℕ) (G : SimpleGraph (Token ι)) (P : Token ι → Path → Prop)
    (X : LGraph ℕ) (f : X.V → Path) : Prop where
  single : ∀ ⦃x s t⦄, P x s → P x t → s = t
  typed : ∀ ⦃x s⦄, P x s → ∃ a, f a = s ∧ X.label a = unitLabel name x ∧ hasEnd (name x.1) x.2
  hom : ∀ ⦃x y a b⦄, P x (f a) → P y (f b) → G.Adj x y → X.G.Adj a b

abbrev Rows (name : ι → Option ℕ) (G : SimpleGraph (Token ι)) (P : Token ι → Path → Prop)
    (A : Formula) := Table name G P (FG A) (fmPath A)

namespace Table
variable {X Y : LGraph ℕ} {f : X.V → Path} {j : Y.V → Path}

lemma keep (h : Table name G P X f) (S : Set (Token ι)) : Table name G (keepOn P S) X f :=
  ⟨fun _ _ _ m n => h.single m.2 n.2,fun _ _ m => h.typed m.2,
    fun _ _ _ _ m n => h.hom m.2 n.2⟩

variable (h : Table name G P (connect b X Y) (splitPath f j))

include h
lemma left : Table name G (down P false) X f := by
  constructor
  · intro u s t m n
    exact (List.cons.inj (h.single m n)).2
  · intro u s m
    obtain ⟨a|a,e,d⟩ := h.typed m
    · exact ⟨a,(List.cons.inj e).2,d⟩
    · cases e
  · intro u v a b m n e
    exact inl_adj.mp (h.hom (a := .inl a) (b := .inl b) m n e)

lemma right : Table name G (down P true) Y j := by
  constructor
  · intro u s t m n
    exact (List.cons.inj (h.single m n)).2
  · intro u s m
    obtain ⟨a|a,e,d⟩ := h.typed m
    · cases e
    · exact ⟨a,(List.cons.inj e).2,d⟩
  · intro u v a b m n e
    exact inr_adj.mp (h.hom (a := .inr a) (b := .inr b) m n e)

lemma no_nil (x : Token ι) : ¬ P x [] := by
  intro m
  obtain ⟨a|a,e,_⟩ := h.typed m <;> cases e

lemma step (ne : (hit P).Nonempty) :
    (hit (down P false)).Nonempty ∨ (hit (down P true)).Nonempty := by
  obtain ⟨u,s,m⟩ := ne
  rcases s with _|⟨(_|_),s⟩
  · exact (h.no_nil u m).elim
  · exact .inl ⟨u,s,m⟩
  · exact .inr ⟨u,s,m⟩

lemma sep (x) (m : x ∈ hit (down P false)) : x ∉ hit (down P true) := by
  obtain ⟨s,a⟩ := m
  rintro ⟨t,e⟩
  cases h.single a e

lemma across (x) (m : x ∈ hit (down P false)) (y) (n : y ∈ hit (down P true))
    (e : G.Adj x y) : b = true := by
  obtain ⟨s,a⟩ := m
  obtain ⟨t,c⟩ := n
  obtain ⟨l,q,_⟩ := h.left.typed a
  obtain ⟨r,k,_⟩ := h.right.typed c
  subst s t
  exact cross_adj.mp (h.hom (a := .inl l) (b := .inr r) a c e)

end Table

def Recovers (G : SimpleGraph (Token ι)) (P : Token ι → Path → Prop) (A : Formula) :=
  ∃ t : Tree ι A, Represents G P (extract A t)

lemma recover_none (h : ¬ (hit P).Nonempty) : Represents G P Graph.empty := by
  refine ⟨?_,piece_empty _⟩
  funext u s
  have m : ¬ P u s := fun t => h ⟨u,s,t⟩
  simp [recs,Graph.empty,m]

lemma recover_contract {S : Set (Token ι)} (c : Contractible A)
    (d : ClosedIn G (hit P) S)
    (left : Recovers G (keepOn P S) A) (right : Recovers G (keepOn P Sᶜ) A) :
    Recovers G P A := by
  obtain ⟨a,r⟩ := left
  obtain ⟨b,q⟩ := right
  have j := r.join q (extract_closed A a) (extract_closed A b)
    (by simp only [hit_keep,Set.mem_compl_iff]; tauto) (by
      simp only [hit_keep,Set.mem_compl_iff]
      rintro u ⟨us,hu⟩ v ⟨vs,hv⟩ e
      exact vs (d hu hv e us))
  have eq : combine (keepOn P S) (keepOn P Sᶜ) = P := by
    funext u s
    simp only [combine,keepOn,Set.mem_compl_iff]
    apply propext
    tauto
  rw [eq] at j
  refine ⟨contract c a b,?_⟩
  change Represents G P (graph ⟨A,contract c a b⟩)
  rwa [graph_ctr]

def OnePart (G : SimpleGraph (Token ι)) (P : Token ι → Path → Prop) :=
  ∀ x ∈ hit P, ∀ y ∈ hit P, Together G (hit P) x y

/-- Recursively extract the components at a contractible formula. Restriction
to a whole component keeps every test deeper in the formula valid. -/
lemma by_components [Finite ι] (c : Contractible A)
    (step : ∀ Q, Rows name G Q A → Check G A Q → (hit Q).Nonempty → OnePart G Q →
      Recovers G Q A)
    (h : Rows name G P A) (t : Check G A P) (ne : (hit P).Nonempty) : Recovers G P A := by
  classical
  suffices ∀ n, ∀ P, (hit P).ncard = n → Rows name G P A → Check G A P →
      (hit P).Nonempty → Recovers G P A from this _ _ rfl h t ne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q eq j test active
    by_cases one : OnePart G Q
    · exact step Q j test active one
    unfold OnePart at one
    push Not at one
    obtain ⟨x,m,y,k,r⟩ := one
    let S := {w | Together G (hit Q) x w}
    have d : ClosedIn G (hit Q) S :=
      fun u v a b e (w : Together G (hit Q) x u) =>
        w.trans (fun _ z => z a b e)
    have sx : x ∈ S := Together.refl _ _ _
    have sy : y ∉ S := r
    have go (D : Set (Token ι)) (closed : ClosedIn G (hit Q) D)
        {u v} (a : u ∈ hit Q) (b : v ∈ hit Q) (du : u ∈ D) (dv : v ∉ D) :
        Recovers G (keepOn Q D) A := by
      have lt : hit (keepOn Q D) ⊂ hit Q :=
        ⟨fun _ k => (hit_keep.mp k).2,fun inc => dv (hit_keep.mp (inc b)).1⟩
      exact ih _ ((Set.ncard_lt_ncard lt).trans_eq eq) _ rfl (j.keep D)
        (test.keep closed) ⟨u,hit_keep.mpr ⟨du,a⟩⟩
    exact recover_contract c d (go S d m k sx sy)
      (go Sᶜ d.compl k m sy (fun g => g sx))

lemma recover_atom {a : ℕ} (h : Rows name G P (lit a b))
    (ne : (hit P).Nonempty) (one : OnePart G P) : Recovers G P (lit a b) := by
  have empty (x y) (m : x ∈ hit P) (n : y ∈ hit P) : ¬ G.Adj x y := by
    obtain ⟨s,d⟩ := m
    obtain ⟨t,e⟩ := n
    obtain ⟨u,rfl,_⟩ := h.typed d
    obtain ⟨v,rfl,_⟩ := h.typed e
    intro r
    have eq : u = v := by cases b <;> exact Subsingleton.elim (α := Unit) _ _
    subst v
    exact (FG (lit a b)).G.irrefl (h.hom d e r)
  obtain ⟨⟨i,s⟩,path,m⟩ := ne
  have only (x) (mx : x ∈ hit P) : x = (i,s) :=
    one (i,s) ⟨path,m⟩ x mx {(i,s)}
      (fun u v a b e => (empty u v a b e).elim) rfl
  obtain ⟨w,rfl,eq,_⟩ := h.typed m
  have sb : s = b := by
    cases b <;> cases s <;> first | rfl | (cases e : name i <;> simp [unitLabel,e] at eq <;> cases eq)
  subst s
  refine ⟨(Expansion.one i : Expansion ι),?_⟩
  change Represents G P (graph (atom a b i))
  rw [graph_atom]
  constructor
  · funext u t
    simp only [recs,point,Multiset.mem_singleton,Prod.mk.injEq]
    apply propext
    constructor
    · rintro ⟨rfl,rfl⟩
      exact m
    · intro e
      have a := only u ⟨t,e⟩
      subst u
      exact ⟨rfl,h.single e m⟩
  · constructor
    · simp [point,support]
    · simp only [support,point,Multiset.map_singleton,Multiset.mem_singleton]
      rintro u v rfl rfl
      simp [Linked]

lemma recover_truth (h : Rows name G P top) (t : UnitsOK G top P)
    (ne : (hit P).Nonempty) : Recovers G P top := by
  obtain ⟨⟨i,s⟩,path,m⟩ := ne
  obtain ⟨w,rfl,eq,live⟩ := h.typed m
  have sb : s = false := by
    change Atom.one = unitLabel name (i,s) at eq
    cases s <;> cases e : name i <;> simp [unitLabel,e,hasEnd] at eq live ⊢
  subst s
  have only (x) (mx : x ∈ hit P) : x = (i,false) := by
    rw [UnitsOK] at t
    exact t mx ⟨_,m⟩
  refine ⟨i,?_⟩
  change Represents G P (point i false)
  constructor
  · funext u t
    simp only [recs,point,Multiset.mem_singleton,Prod.mk.injEq]
    apply propext
    constructor
    · rintro ⟨rfl,rfl⟩
      exact m
    · intro e
      have a := only u ⟨t,e⟩
      subst u
      exact ⟨rfl,h.single e m⟩
  · constructor
    · simp [point,support]
    · simp only [support,point,Multiset.map_singleton,Multiset.mem_singleton]
      rintro u v rfl rfl
      simp [Linked]

lemma recover_tensor {X Y : LGraph ℕ} {f : X.V → Path} {j : Y.V → Path}
    (h : Table name G P (connect true X Y) (splitPath f j)) (test : Join G P)
    (ne : (hit P).Nonempty) (one : OnePart G P) :
    (hit (down P false)).Nonempty ∧ (hit (down P true)).Nonempty ∧
    ∀ x ∈ hit (down P false), ∀ y ∈ hit (down P true), G.Adj x y ↔ true = true := by
  have both : (hit (down P false)).Nonempty ∧ (hit (down P true)).Nonempty := by
    rcases h.step ne with ⟨x,m⟩|⟨x,m⟩
    · obtain ⟨y,n,_⟩ := test.crosses false x m
      exact ⟨⟨x,m⟩,y,n⟩
    · obtain ⟨y,n,_⟩ := test.crosses true x m
      exact ⟨⟨y,n⟩,x,m⟩
  exact ⟨both.1,both.2,fun x m y n =>
    iff_of_true (test.full x m y n (one x (hit_down m) y (hit_down n))) rfl⟩

/-- Recover a typed expansion tree from a finite labelled graph at one hit root. -/
theorem recover [Finite ι] (h : Rows name G P A) (t : Check G A P) (ne : (hit P).Nonempty) :
    Recovers G P A := by
  induction A generalizing P with
  | top => exact recover_truth h t.2 ne
  | bot =>
    obtain ⟨x,m⟩ := ne
    exact (t.2 x m).elim
  | lit a b => exact by_components .atom (fun _ h _ => recover_atom h) h t ne
  | conj A B ih ik =>
    apply by_components .tensor _ h t ne
    intro Q j w active one
    rw [Check,shape,Test,UnitsOK] at w
    obtain ⟨x,hx⟩ := active
    have uq := w.2 x hx
    have e : keepOn Q (block G (hit Q) x) = Q := by
      funext u s
      exact propext ⟨And.right,fun m => ⟨one _ hx u ⟨s,m⟩,m⟩⟩
    rw [e] at uq
    change Table name G Q (connect true (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at j
    obtain ⟨na,nb,all⟩ := recover_tensor j w.1.1 ⟨x,hx⟩ one
    obtain ⟨a,r⟩ := ih j.left ⟨w.1.2.1,uq.1⟩ na
    obtain ⟨b,q⟩ := ik j.right ⟨w.1.2.2,uq.2⟩ nb
    refine ⟨(Expansion.one (a,b) : Expansion (Tree ι A × Tree ι B)),?_⟩
    change Represents G Q (graph (Perm.andVal ⟨A,a⟩ ⟨B,b⟩))
    rw [graph_and]
    exact r.fork q (extract_closed A a) (extract_closed B b) j.no_nil j.sep all
  | disj A B ih ik =>
    rw [Check,shape,Test,UnitsOK] at t
    change Table name G P (connect false (FG A) (FG B)) (splitPath (fmPath A) (fmPath B)) at h
    have across : ∀ u ∈ hit (down P false), ∀ v ∈ hit (down P true), G.Adj u v ↔ false = true :=
      fun u m v n => ⟨h.across u m v n,fun e => (Bool.false_ne_true e).elim⟩
    by_cases m : (hit (down P false)).Nonempty
    · obtain ⟨a,r⟩ := ih h.left ⟨t.1.1,t.2.1⟩ m
      by_cases n : (hit (down P true)).Nonempty
      · obtain ⟨b,q⟩ := ik h.right ⟨t.1.2,t.2.2⟩ n
        exact ⟨OrTree.both a b,r.fork q (extract_closed A a) (extract_closed B b)
          h.no_nil h.sep across⟩
      exact ⟨OrTree.left a,r.fork (recover_none n) (extract_closed A a) closed_empty
        h.no_nil h.sep across⟩
    · obtain ⟨b,q⟩ := ik h.right ⟨t.1.2,t.2.2⟩ ((h.step ne).resolve_left m)
      exact ⟨OrTree.right b,(recover_none m).fork q closed_empty (extract_closed B b)
        h.no_nil h.sep across⟩

theorem test_iff_recovers [Finite ι] (h : Rows name G P A) (ne : (hit P).Nonempty) :
    Check G A P ↔ Recovers G P A := by
  refine ⟨fun t => recover h t ne,?_⟩
  rintro ⟨t,d⟩
  rw [← d.eq]
  exact check_extract d.piece

end PWS.LKStar.Units.Image
