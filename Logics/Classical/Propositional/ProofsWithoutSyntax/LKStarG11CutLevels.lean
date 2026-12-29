import ProofsWithoutSyntax.LKStarHughesListed

/-!
# Computing all runs level by level

`runs` follows every order of the steps separately. Here all states after the same number of
steps are computed together, and a state is dropped if a given order of its links makes it
equal to another one. This reaches cuts with long runs.
-/

noncomputable section

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals)

namespace Eval

variable {α : Type}

/-! ## Orders of the links -/

/-- Insert a before the entry number p. -/
def put (a : α) (l : List α) : ℕ → List α :=
  List.rec (fun _ => [a]) (fun b l r p => cond (Nat.beq p 0) (a :: b :: l) (b :: r (Nat.pred p))) l

lemma put_perm (a : α) (l : List α) (p : ℕ) : (put a l p).Perm (a :: l) := by
  induction l generalizing p with
  | nil => exact .refl _
  | cons b l ih =>
    change (cond (Nat.beq p 0) (a :: b :: l) (b :: put a l (Nat.pred p))).Perm _
    cases Nat.beq p 0
    · exact ((ih _).cons b).trans (.swap a b l)
    · exact .refl _

/-- Every list of places gives an order. -/
def arrange (l : List α) : List ℕ → List α :=
  List.rec (fun _ => []) (fun a _ r ps => put a (r (List.tail ps)) (List.headD ps 0)) l

lemma arrange_perm (l : List α) (ps : List ℕ) : (arrange l ps).Perm l := by
  induction l generalizing ps with
  | nil => exact .refl _
  | cons a l ih => exact (put_perm a _ _).trans ((ih _).cons a)

/-- The given order of the links of R makes it equal to C. -/
def slotted (R C : Tab) (ps : List ℕ) : Bool :=
  cond (Nat.beq (size R) (size C)) (agree (arrange (rows R 0) ps) C) false

lemma fits_same {R C : Tab} {ps : List ℕ} (h : slotted R C ps = true) : Same R.table C.table := by
  refine twin_iff.mp ?_
  unfold slotted at h
  obtain ⟨a,b⟩ := cond_true_iff.mp h
  unfold twin
  exact cond_true_iff.mpr ⟨a,(someOf_eq _ _).mpr ⟨_,perms_mem (arrange_perm _ ps),b⟩⟩

/-! ## States -/

abbrev Node := List ℕ × Tab

def mem (c : ℕ) (K : List ℕ) : Bool := someOf (Nat.beq c) K

lemma mem_iff {c : ℕ} {K : List ℕ} : mem c K = true ↔ c ∈ K :=
  (someOf_eq _ _).trans ⟨fun ⟨_,m,e⟩ => beq_iff.mp e ▸ m,fun m => ⟨c,m,beq_iff.mpr rfl⟩⟩

/-- The same pending cuts, and equal tables in the given order. -/
def merges (p q : Node) (ps : List ℕ) : Bool :=
  cond (cond (every (fun c => mem c q.1) p.1) (every (fun c => mem c p.1) q.1) false)
    (slotted p.2 q.2 ps) false

variable {F : ℕ → Formula} {g : Tab → Tab} {S t : State}

lemma On.merge {p q : Node} {ps : List ℕ} (h : On F p.1 p.2 S) (m : merges p q ps = true) :
    On F q.1 q.2 S := by
  obtain ⟨a,b⟩ := cond_true_iff.mp m
  obtain ⟨a,c⟩ := cond_true_iff.mp a
  have a (d) (m : d ∈ p.1) : d ∈ q.1 := mem_iff.mp ((every_eq _ _).mp a d m)
  have c (d) (m : d ∈ q.1) : d ∈ p.1 := mem_iff.mp ((every_eq _ _).mp c d m)
  exact ⟨fun z => (h.cuts z).trans ⟨fun ⟨d,m,e⟩ => ⟨d,a d m,e⟩,fun ⟨d,m,e⟩ => ⟨d,c d m,e⟩⟩,
    fun d m => h.roots d (c d m),h.forms,h.ok,h.table.like (fits_same b)⟩

/-- The entries of L that are kept. They are marked by the empty order. -/
def kept (L : List Node) : List (List ℕ) → List Node :=
  List.rec (fun _ => []) (fun p _ r cs => cond (List.isEmpty (List.headD cs []))
    (p :: r (List.tail cs)) (r (List.tail cs))) L

/-- Every other entry is equal to one of M. -/
def shaded (M : List Node) (L : List Node) : List (List ℕ) → Bool :=
  List.rec (fun _ => true) (fun p _ r cs => cond (cond (List.isEmpty (List.headD cs [])) true
    (someOf (fun q => merges p q (List.headD cs [])) M)) (r (List.tail cs)) false) L

lemma kept_sub {L : List Node} {cs : List (List ℕ)} : ∀ p ∈ kept L cs, p ∈ L := by
  induction L generalizing cs with
  | nil => exact fun _ m => (List.not_mem_nil m).elim
  | cons q L ih =>
    intro p m
    change p ∈ cond (List.isEmpty (List.headD cs [])) (q :: kept L (List.tail cs))
      (kept L (List.tail cs)) at m
    cases h : List.isEmpty (List.headD cs []) <;> rw [h] at m
    · exact List.mem_cons_of_mem _ (ih p m)
    · rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih p m)

lemma shaded_spec {M L : List Node} {cs : List (List ℕ)} (sub : ∀ p ∈ kept L cs, p ∈ M)
    (h : shaded M L cs = true) : ∀ p ∈ L, On F p.1 p.2 S → ∃ q ∈ M, On F q.1 q.2 S := by
  induction L generalizing cs with
  | nil => exact fun _ m => (List.not_mem_nil m).elim
  | cons q L ih =>
    obtain ⟨a,b⟩ := cond_true_iff.mp h
    have e : kept (q :: L) cs = cond (List.isEmpty (List.headD cs [])) (q :: kept L (List.tail cs))
      (kept L (List.tail cs)) := rfl
    rw [e] at sub
    intro p m o
    cases k : List.isEmpty (List.headD cs []) <;> rw [k] at a sub
    · rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨r,n,f⟩ := (someOf_eq _ _).mp a
        exact ⟨r,n,o.merge f⟩
      · exact ih sub b p m o
    · rcases List.mem_cons.mp m with rfl|m
      · exact ⟨p,sub p (List.mem_cons_self ..),o⟩
      · exact ih (fun r n => sub r (List.mem_cons_of_mem _ n)) b p m o

/-! ## Levels -/

def pending (p : Node) : Bool := List.rec false (fun _ _ _ => true) p.1

/-- All states one step after those of L. -/
def stepped (F : ℕ → Formula) (g : Tab → Tab) (L : List Node) : List Node :=
  spread L fun p => next F p.1 (g p.2)

/-- The states after as many steps as there are lists of orders. -/
def march (F : ℕ → Formula) (g : Tab → Tab) (css : List (List (List ℕ))) :
    List Node → Option (List Tab) :=
  List.rec (fun L => cond (every (fun p => cond (pending p) false true) L)
      (some (each (fun p => hub F p.2) L)) none)
    (fun cs _ r L => cond (cond (every pending L)
      (shaded (kept (stepped F g L) cs) (stepped F g L) cs) false) (r (kept (stepped F g L) cs)) none) css

lemma pending_iff {p : Node} : pending p = true ↔ p.1 ≠ [] := by
  obtain ⟨K,T⟩ := p
  cases K <;> simp [pending]

variable {W : List Tab} {Rel : State → State → Prop} {css : List (List (List ℕ))} {L : List Node}

theorem walk_complete
    (step : ∀ {S S' K T}, On F K T S → Rel S S' → ∃ p ∈ next F K (g T), On F p.1 p.2 S')
    (h : march F g css L = some W) (r : Relation.ReflTransGen Rel S t) (e : t.cuts = ∅)
    (o : ∃ p ∈ L, On F p.1 p.2 S) : ∃ R ∈ W, t.X.core.Shows R.table := by
  induction css generalizing L S with
  | nil =>
    change cond _ _ _ = _ at h
    cases a : every (fun p => cond (pending p) false true) L <;> rw [a] at h
    · cases h
    · cases h
      obtain ⟨p,m,o⟩ := o
      have k : p.1 = [] := by
        by_contra n
        have := (every_eq _ _).mp a p m
        rw [pending_iff.mpr n] at this
        cases this
      rcases r.cases_head with rfl|⟨u,s,_⟩
      · refine ⟨hub F p.2,?_,shows_hub o.table o.forms⟩
        rw [each_eq]
        exact List.mem_map_of_mem m
      · obtain ⟨q,n,_⟩ := step o s
        rw [k] at n
        cases n
  | cons cs css ih =>
    change cond (cond _ _ _) _ _ = _ at h
    cases a : cond (every pending L) (shaded (kept (stepped F g L) cs) (stepped F g L) cs) false <;>
      rw [a] at h
    · cases h
    · obtain ⟨a,b⟩ := cond_true_iff.mp a
      obtain ⟨p,m,o⟩ := o
      rcases r.cases_head with rfl|⟨u,s,r⟩
      · exact (pending_iff.mp ((every_eq _ _).mp a p m) (o.nil e)).elim
      · obtain ⟨q,n,o⟩ := step o s
        refine ih h r (shaded_spec (fun _ h => h) b q ?_ o)
        unfold stepped
        rw [spread_eq]
        exact List.mem_flatMap.mpr ⟨p,m,n⟩

theorem walk_sound
    (back : ∀ {S K T p}, On F K T S → p ∈ next F K (g T) →
      ∃ S', Relation.ReflTransGen Rel S S' ∧ On F p.1 p.2 S')
    (h : march F g css L = some W)
    (o : ∀ p ∈ L, ∃ S', Relation.ReflTransGen Rel S S' ∧ On F p.1 p.2 S') {R : Tab} (m : R ∈ W) :
    ∃ t T', Relation.ReflTransGen Rel S t ∧ On F [] T' t ∧ R = hub F T' := by
  induction css generalizing L with
  | nil =>
    change cond _ _ _ = _ at h
    cases a : every (fun p => cond (pending p) false true) L <;> rw [a] at h
    · cases h
    · cases h
      rw [each_eq] at m
      obtain ⟨p,n,rfl⟩ := List.mem_map.mp m
      clear m
      obtain ⟨t,r,o⟩ := o p n
      have k : p.1 = [] := by
        by_contra c
        have := (every_eq _ _).mp a p n
        rw [pending_iff.mpr c] at this
        cases this
      exact ⟨t,p.2,r,k ▸ o,rfl⟩
  | cons cs css ih =>
    change cond (cond _ _ _) _ _ = _ at h
    cases a : cond (every pending L) (shaded (kept (stepped F g L) cs) (stepped F g L) cs) false <;>
      rw [a] at h
    · cases h
    · refine ih h fun q n => ?_
      have n := kept_sub q n
      unfold stepped at n
      rw [spread_eq] at n
      obtain ⟨p,m,n⟩ := List.mem_flatMap.mp n
      obtain ⟨S',r,o⟩ := o p m
      obtain ⟨S'',r',o⟩ := back o n
      exact ⟨S'',r.trans r',o⟩

/-- The end of a run without collection gives a result. -/
lemma late_end {Ω : ASeq} {T : Tab} (o : On F [] T t) (r : Relation.ReflTransGen Reduce S t)
    (ok : S.Ok) (lax : S.X.Lax) (e : S.rest = Ω) :
    ∃ Z : Annals Ω, Late S Z ∧ (ofAnnals Z).Shows (hub F T).table := by
  obtain ⟨_,rest,l⟩ := Run.sound
    (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r) ok lax
  obtain rfl : t.Γ = Ω := (State.rest_empty o.none).symm.trans (rest.trans e)
  have k := (ofAnnals_result t.X l).symm
  exact ⟨t.X.result l,⟨t,r,o.none,k⟩,(shows_hub o.table o.forms).iso k⟩

/-! ## Two proofs with a cut -/

def tour (A : Formula) (x y : PT) (K : Ctx) (g : (ℕ → Formula) → Tab → Tab)
    (css : List (List (List ℕ))) : Option (List Tab) :=
  march (scheme A K) (g (scheme A K)) css [([128],join 128 1 2 (table x) (table y))]

namespace Scene

variable {G H : Ctx} {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {x y : PT}
  {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ} {l : List (ℕ × ℕ)}

theorem early_tour (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table)
    (w : tour A x y (remain 1 2 G H) hub css = some W) :
    (∀ Z, EliminateEarly f P Q Z → ∃ R ∈ W, (ofAnnals Z).Shows R.table) ∧
      ∀ R ∈ W, ∃ Z, EliminateEarly f P Q Z ∧ (ofAnnals Z).Shows R.table := by
  obtain ⟨_,_,a,b,_,c,d⟩ := s.parts
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,_⟩ := s
  have clear := flat_clear (n:=7) a b
  have o := start_on f clear p q (cuts_spec c) (forms_spec d)
  refine ⟨fun Z z => ?_,fun R m => ?_⟩
  · obtain ⟨t,r,m,i⟩ := ((eliminateEarly_iff clear).mp z).rounds
    obtain ⟨R,n,k⟩ := walk_complete (fun h ⟨_,j,r⟩ => (h.hub j).step r) w r m
      ⟨_,List.mem_singleton_self _,o⟩
    exact ⟨R,n,k.iso i⟩
  · obtain ⟨t,T',r,o,rfl⟩ := walk_sound (Rel:=Eager) (fun {S K T p} h m => by
      obtain ⟨Y,i,r⟩ := Hub.collects S
      obtain ⟨S',q,o⟩ := (h.hub i).back m
      exact ⟨S',r.tail (.inr ⟨i.lifts.mp S.X.core_lifts,q⟩),o⟩) w
      (fun p m => ⟨_,.refl,by rw [List.mem_singleton.mp m]; exact o⟩) m
    have k : Hub (spell (scheme A (remain 1 2 G H))) ∅ (hub _ T').table t :=
      ⟨o.none,fun _ m => by simp at m,o.forms,shows_hub o.table o.forms⟩
    obtain ⟨Z,z,k⟩ := k.result r (start_ok clear) (start_lax clear P Q) (start_rest clear)
    exact ⟨Z,(eliminateEarly_iff clear).mpr z,k⟩

theorem late_tour (s : Scene G H f) (p : (ofAnnals P).Shows (table x).table)
    (q : (ofAnnals Q).Shows (table y).table)
    (w : tour A x y (remain 1 2 G H) (fun _ T => T) css = some W) :
    (∀ Z, EliminateLate f P Q Z → ∃ R ∈ W, (ofAnnals Z).Shows R.table) ∧
      ∀ R ∈ W, ∃ Z, EliminateLate f P Q Z ∧ (ofAnnals Z).Shows R.table := by
  obtain ⟨_,_,a,b,_,c,d⟩ := s.parts
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,_⟩ := s
  have clear := flat_clear (n:=7) a b
  have o := start_on f clear p q (cuts_spec c) (forms_spec d)
  refine ⟨fun Z z => ?_,fun R m => ?_⟩
  · obtain ⟨t,r,m,i⟩ := (eliminateLate_iff clear).mp z
    obtain ⟨R,n,k⟩ := walk_complete (fun h r => h.step r) w r m ⟨_,List.mem_singleton_self _,o⟩
    exact ⟨R,n,k.iso i⟩
  · obtain ⟨t,T',r,o,rfl⟩ := walk_sound (Rel:=Reduce) (fun h m => by
      obtain ⟨S',q,o⟩ := h.back m
      exact ⟨S',.single q,o⟩) w
      (fun p m => ⟨_,.refl,by rw [List.mem_singleton.mp m]; exact o⟩) m
    obtain ⟨Z,z,k⟩ := late_end o r (start_ok clear) (start_lax clear P Q) (start_rest clear)
    exact ⟨Z,(eliminateLate_iff clear).mpr z,k⟩

end Scene

/-- The results along given orders, up to isomorphism. -/
def index (g : (ℕ → Formula) → Tab → Tab) (k : Trial) (css : List (List (List ℕ))) :
    Option (List (ℕ × ℕ)) :=
  Option.rec none (fun s => Option.rec none (survey (remain 1 2 s.1 s.2))
    (tour k.A k.x k.y (remain 1 2 s.1 s.2) g css)) (setting k)

lemma index_spec {l : List (ℕ × ℕ)} {g : (ℕ → Formula) → Tab → Tab} {k : Trial} (h : index g k css = some l) :
    ∃ s W, setting k = some s ∧ tour k.A k.x k.y (remain 1 2 s.1 s.2) g css = some W ∧
      survey (remain 1 2 s.1 s.2) W = some l := by
  unfold index at h
  cases a : setting k with
  | none => rw [a] at h; cases h
  | some s =>
    rw [a] at h
    cases b : tour k.A k.x k.y (remain 1 2 s.1 s.2) g css with
    | none =>
      have h : Option.rec none (survey (remain 1 2 s.1 s.2))
        (tour k.A k.x k.y (remain 1 2 s.1 s.2) g css) = some l := h
      rw [b] at h; cases h
    | some W =>
      have h : Option.rec none (survey (remain 1 2 s.1 s.2))
        (tour k.A k.x k.y (remain 1 2 s.1 s.2) g css) = some l := h
      rw [b] at h; exact ⟨s,W,rfl,b,h⟩

/-- The result of G8b for a cut with a known table. -/
def unique (k : Trial) : Option (List (ℕ × ℕ)) :=
  Option.rec none (fun s => Option.rec none (fun C => survey (remain 1 2 s.1 s.2) [C])
    (target k.A s.1 s.2 (remain 1 2 s.1 s.2) (table k.x) (table k.y)
      (join 128 1 2 (table k.x) (table k.y)))) (setting k)

end Eval

namespace Trial

open Eval

variable {k : Trial} {l : List (ℕ × ℕ)} {css : List (List (List ℕ))}

theorem early_index (h : index hub k css = some l) : ∃ c : k.Cut, Lists (Early c) l := by
  obtain ⟨s,W,i,w,h⟩ := index_spec h
  obtain ⟨c,s,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) i
  obtain ⟨all,back⟩ := s.early_tour (strong_shows c.left bx) (strong_shows c.right by_) w
  refine ⟨c,?_⟩
  unfold Early
  have inc := s.incomp
  revert all back
  generalize c.frame = f at s ⊢
  obtain ⟨_,_,e,_,_⟩ := s
  revert f inc
  rw [e]
  intro inc f all back
  exact survey_spec inc h (fun i => (eliminateEarly_congr (Image.iso_refl _)
    (Image.iso_refl _) i).mp) (fun Z z => (all Z z).imp fun R r => ⟨r.1,.inr r.2⟩)
      fun R m => .inr (back R m)

theorem late_index (h : index (fun _ T => T) k css = some l) :
    ∃ c : k.Cut, Lists (Late c) l := by
  obtain ⟨s,W,i,w,h⟩ := index_spec h
  obtain ⟨c,s,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) i
  obtain ⟨all,back⟩ := s.late_tour (strong_shows c.left bx) (strong_shows c.right by_) w
  refine ⟨c,?_⟩
  unfold Late
  have inc := s.incomp
  revert all back
  generalize c.frame = f at s ⊢
  obtain ⟨_,_,e,_,_⟩ := s
  revert f inc
  rw [e]
  intro inc f all back
  exact survey_spec inc h (fun i => (eliminateLate_congr (Image.iso_refl _)
    (Image.iso_refl _) i).mp) (fun Z z => (all Z z).imp fun R r => ⟨r.1,.inr r.2⟩)
      fun R m => .inr (back R m)

theorem large_index (h : unique k = some l) : ∃ c : k.Cut, Lists (Large c) l := by
  unfold unique at h
  cases i : setting k with
  | none => rw [i] at h; cases h
  | some s =>
    rw [i] at h
    obtain ⟨c,s,bx,by_⟩ := setting_spec (G:=s.1) (H:=s.2) i
    exact ⟨c,s.large_lists (strong_shows c.left bx) (strong_shows c.right by_)
      (strong_free c.left bx) (strong_free c.right by_) h⟩

/-- Two procedures whose results never have the same number of links. -/
lemma lists_disjoint {Ω : ASeq} {Rel Rel' : Annals Ω → Prop} {l m : List (ℕ × ℕ)}
    (h : Lists Rel l) (h' : Lists Rel' m) (d : ∀ a ∈ l, ∀ b ∈ m, a.1 ≠ b.1) (Z : Annals Ω)
    (z : Rel Z) (z' : Rel' Z) : False := by
  obtain ⟨a,ma,ca,_⟩ := h.entry z
  obtain ⟨b,mb,cb,_⟩ := h'.entry z'
  exact d a ma b mb (ca.symm.trans cb)

end Trial

end PWS.LKStar.Hughes
