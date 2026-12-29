import ProofsWithoutSyntax.LKStarAgreementBetween
import ProofsWithoutSyntax.LKStarAgreementFlat
import ProofsWithoutSyntax.LKStarAgreementRead
import ProofsWithoutSyntax.LKStarHughesVerdict
import ProofsWithoutSyntax.LKStarHughesDelay
import ProofsWithoutSyntax.LKStarMcKinleySmaller
import ProofsWithoutSyntax.LKStarMcKinleyExample15
import ProofsWithoutSyntax.LKStarMcKinleyReach
import ProofsWithoutSyntax.LKStarCompoundLinked

/-!
# Hughes's procedure on Examples A, B and C of G8b

Garbage may be collected at any time. In Example A every result misses the same root as in
G8b, in Example B every result needs a Mix, and in Example C no result is a result of G8b.
-/

noncomputable section

namespace PWS.LKStar.Mend.Controls

open PWS.LKStar.Formula Hughes
open Hughes.Linking hiding port
open Hughes.Eval hiding port
open Image (Annals Covers JoinOK HasConj)
open Atomic (StrongAt WeakFree FullFree)
open Compound (Frame Reduce Rows Slot)
open Compound.Examples hiding P Q
open Compound.Examples (P Q)
open Perm (Addr ASeq)

variable {Γ Δ Ω : ASeq} {A : Formula} {i j : Addr} {X : Annals Γ} {Y : Annals Δ}

/-! ## Addresses -/

lemma dec_port : dec 512 = port := by rw [show 512 = code port by decide,dec_code]
lemma dec₀ : dec 1 = [0] := by rw [show 1 = code [0] by decide,dec_code]
lemma dec₁ : dec 2 = [1] := by rw [show 2 = code [1] by decide,dec_code]
lemma dec₂ : dec 4 = [2] := by rw [show 4 = code [2] by decide,dec_code]
lemma dec₃ : dec 8 = [3] := by rw [show 8 = code [3] by decide,dec_code]
lemma dec₄ : dec 16 = [4] := by rw [show 16 = code [4] by decide,dec_code]
lemma dec₇ : dec 128 = [7] := by rw [show 128 = code [7] by decide,dec_code]

lemma clear_board {zs : List Addr} {S : Seq} (h : [7] ∉ zs) (s : ∀ z ∈ zs, z.length = 1) :
    Clear (board zs S) (dec 128) := by
  intro z n e
  rw [dec₇] at e
  have m : z ∈ zs := by
    clear h s
    induction zs generalizing S with
    | nil => cases S <;> exact (n rfl).elim
    | cons w zs ih =>
      cases S with
      | nil => exact (n rfl).elim
      | cons A S =>
        by_cases q : z = w
        · exact q ▸ List.mem_cons_self ..
        · refine List.mem_cons_of_mem _ (ih (S:=S) ?_)
          simpa only [board,q,ite_false] using n
  exact h (e.eq_of_length (s z m).symm ▸ m)

/-- All results with early and with late collection, for inputs given by tables. -/
lemma cut_tables {F : ℕ → Formula} {U V : Tab} (f : Frame Γ Δ Ω i j A) (hi : dec 512 = i)
    (hj : dec 512 = j) (h : Clear Ω (dec 128)) (p : (ofAnnals X).Shows U.table)
    (q : (ofAnnals Y).Shows V.table) (cuts : Cuts F A 128) (forms : Forms Ω (spell F)) :
    ((∀ Z, EliminateEarly f X Y Z → ∃ R ∈ runs F (hub F) 8 [128] (join 128 512 512 U V),
      R = [] ∨ (ofAnnals Z).Shows R.table) ∧
      ∀ R ∈ runs F (hub F) 8 [128] (join 128 512 512 U V), R = [] ∨
        ∃ Z, EliminateEarly f X Y Z ∧ (ofAnnals Z).Shows R.table) ∧
    (∀ Z, EliminateLate f X Y Z → ∃ R ∈ runs F (fun T => T) 8 [128] (join 128 512 512 U V),
      R = [] ∨ (ofAnnals Z).Shows R.table) ∧
      ∀ R ∈ runs F (fun T => T) 8 [128] (join 128 512 512 U V), R = [] ∨
        ∃ Z, EliminateLate f X Y Z ∧ (ofAnnals Z).Shows R.table := by
  subst hi hj
  exact ⟨all_early f h p q cuts forms 8,all_late f h p q cuts forms 8⟩

lemma tensor_free {V : Type} [Finite V] (G : SimpleGraph V) :
    ∀ {A : Formula} (R : V → Path → Prop), ¬ Image.HasTensor A → Image.localJoins G A R = 0
  | .lit .., _, _ => rfl
  | .conj .., _, h => (h trivial).elim
  | .disj A B, R, h => by
    change Image.localJoins G A _ + Image.localJoins G B _ = 0
    rw [tensor_free G _ fun k => h (.inl k),tensor_free G _ fun k => h (.inr k)]

/-- Without a conjunction in the target no edges are asked for. -/
lemma joins_free {Z : Annals Ω} (h : ¬ HasConj Ω) : Image.joins Z = 0 := by
  unfold Image.joins
  refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
  cases k : Ω z with
  | none => rfl
  | some A => exact tensor_free _ _ fun t => h ⟨z,A,k,t⟩

/-! ## Example A -/

/-- In Example A no proof of the conclusion uses the root ¬q. -/
theorem example_A (f : Frame leftA rightA resultA port port (conj P Q)) {X : Annals leftA}
    {Y : Annals rightA} : (∃ Z, Eliminate f X Y Z) ∧ ∀ Z, Eliminate f X Y Z →
      (¬ ∃ v, (Z.h v).z = [1]) ∧ ¬ Covers Z := by
  have fin : Set.Finite {z | resultA z ≠ none} := by
    refine Set.Finite.subset (Finset.finite_toSet {[0],[1],[2]}) fun z n => ?_
    simp only [resultA,board,Set.mem_ofPred_eq] at n
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff]
    by_contra h
    push Not at h
    simp [h.1,h.2.1,h.2.2] at n
  exact ⟨eliminate_total f fin X Y,fun Z _ => ⟨unhit_q Z,no_coverage Z⟩⟩

/-! ## Example B -/

def leftTabB : Tab := [(⟨512,[false],32⟩,⟨1,[],0⟩),(⟨4,[],0⟩,⟨8,[],0⟩),(⟨2,[],0⟩,⟨512,[true],1⟩)]
def rightTabB : Tab := [(⟨512,[true],0⟩,⟨512,[false],0⟩)]
def rootsB : Ctx := [(1,P.dual),(4,Q),(8,Q.dual),(2,P)]

lemma drawnB : Drawn [512,1,4,8,2] (focusB :: contextB) leftTabB id ∧
    Drawn [512] [internal] rightTabB id := by decide

/-- In Example B every result has two links or more. The target has no conjunction, so every
result needs a Mix, also if weakening is allowed. -/
theorem example_B : ∃ (X : Annals leftB) (Y : Annals rightB)
    (f : Frame leftB rightB resultB port port (conj P P.dual)),
    Compound.View X (port :: [[0],[2],[3],[1]]) (focusB :: contextB) ∧
    Compound.View Y (port :: []) [internal] ∧ JoinOK X ∧ JoinOK Y ∧ WeakFree X ∧ WeakFree Y ∧ (∃ Z, Eliminate f X Y Z) ∧ ∀ Z, Eliminate f X Y Z →
      JoinOK Z ∧ ¬ StrongAt Z 0 ∧ ¬ WeakFree Z ∧ ¬ FullFree Z := by
  have pX : Positions (port :: [[0],[2],[3],[1]]) (focusB :: contextB) :=
    ⟨by decide,by decide,rfl⟩
  have pY : Positions (port :: []) (internal :: ([] : Rows)) := ⟨by decide,by decide,rfl⟩
  obtain ⟨tX,eX,fX⟩ := pX.target
  obtain ⟨tY,eY,fY⟩ := pY.target
  obtain ⟨X,vX,jX⟩ := Compound.realize tX.inc eX fX soundB
  obtain ⟨Y,vY,jY⟩ := Compound.realize tY.inc eY fY internal_sound
  have pZ : Positions ([[0],[2],[3],[1]] ++ []) (contextB ++ ([] : Rows)) :=
    ⟨by decide,by decide,rfl⟩
  obtain ⟨tZ,eZ,fZ⟩ := pZ.target
  have f : Frame leftB rightB resultB port port (conj P P.dual) :=
    case_frame eX eY eZ fX fY fZ rfl rfl
  have sX : (ofAnnals X).Shows leftTabB.table := by
    refine drawnB.1.shows ?_
    simpa only [List.map_cons,List.map_nil,dec_port,dec₀,dec₁,dec₂,dec₃] using vX
  have sY : (ofAnnals Y).Shows rightTabB.table := by
    refine drawnB.2.shows ?_
    simpa only [List.map_cons,List.map_nil,dec_port] using vY
  have fin := tZ.fin
  have cY : Nat.card Y.W = 2 := by
    rw [Hughes.Examples.links_half,sY.card]
    rfl
  refine ⟨X,Y,f,vX,vY,jX,jY,(Compound.images tX jX).weakFree.mpr (.inl ⟨port,conj P P.dual,rfl,trivial⟩),
    (Compound.images tY jY).weakFree.mpr (.inr cY),eliminate_total f fin X Y,fun Z z => ?_⟩
  have j : JoinOK Z := hughes_context z
    (fun z _ => jX z) fun z _ => jY z
  have im := Compound.images tZ j
  obtain ⟨Z₀,z₀,sub⟩ := contains_early z
  have forms : Forms resultB (spell (scheme (conj P P.dual) rootsB)) := by
    have := board_forms (G:=rootsB) (F:=scheme (conj P P.dual) rootsB) (by decide)
    simpa only [rootsB,List.map_cons,List.map_nil,dec₀,dec₁,dec₂,dec₃] using this
  obtain ⟨R,m,r⟩ := (cut_tables f dec_port dec_port (clear_board (by decide) (by decide)) sX sY
    (cuts_spec (by decide)) forms).1.1 Z₀ z₀
  have big : ∀ R ∈ runs (scheme (conj P P.dual) rootsB) (hub (scheme (conj P P.dual) rootsB)) 8
      [128] (join 128 512 512 leftTabB rightTabB), 2 ≤ R.length := by decide +kernel
  have two := big R m
  have r := r.resolve_left (by rintro rfl; cases two)
  have c := r.card
  rw [Fintype.card_fin] at c
  have le := sub.card
  have card : Nat.card Z.W ≠ 2 := by
    rw [Hughes.Examples.links_half]; omega
  have n : ¬ (HasConj resultB ∨ Nat.card Z.W = 2) := not_or.mpr ⟨only_literals,card⟩
  refine ⟨j,fun k => card ?_,fun k => n (im.weakFree.mp k),fun k => n (im.fullFree.mp k)⟩
  have e := ((im.count 0).mp k).2
  have o : Image.joins Z = 0 := joins_free only_literals
  exact e.trans (congrArg (fun n => 2 * (1 + n + 0)) o)

/-! ## Example C -/

def leftTabC : Tab := [(⟨512,[false],4⟩,⟨1,[false],32⟩),(⟨512,[true],1⟩,⟨2,[],0⟩),
  (⟨512,[false],64⟩,⟨1,[true],2⟩),(⟨512,[true],16⟩,⟨4,[],0⟩)]
def rightTabC : Tab := [(⟨8,[],0⟩,⟨512,[false],0⟩),(⟨16,[],0⟩,⟨512,[true],0⟩)]
def rootsC : Ctx := [(1,conj P.dual P.dual),(2,Q.dual),(4,Q.dual),(8,P),(16,Q)]

lemma drawnC : Drawn [512,1,2,4] (bothPQ :: ctxC) leftTabC id ∧
    Drawn [512,8,16] (full :: supply) rightTabC id := by decide

lemma one_end {x : Slot} {a : ℕ} {s : Bool} (e : x.ty = lit a s) (t : McKinley.Tight x)
    {q r : Token ℕ × Path} (m : q ∈ x.draw.vertices) (n : r ∈ x.draw.vertices) : q = r := by
  cases x with
  | gap => exact (Multiset.notMem_zero _ m).elim
  | hit v =>
    obtain ⟨B,T⟩ := v
    obtain rfl : B = lit a s := e
    obtain ⟨k,rfl⟩ := McKinley.Grid.one_of_card (McKinley.one_le t)
    have only {q} (m : q ∈ (Compound.Cell.hit (⟨lit a s,Expansion.one k⟩ : Perm.Val ℕ) :
        Slot).draw.vertices) : q = ((k,s),[]) := by
      have : (Compound.Cell.hit (⟨lit a s,Expansion.one k⟩ : Perm.Val ℕ) : Slot).draw =
        Graph.point k s := Graph.collect_one k _
      rw [this] at m
      exact Multiset.mem_singleton.mp m
    rw [only m,only n]

/-- In Example C a result of G8b has at most one end at the root [1]. -/
lemma one_at {X : Annals leftC} {Y : Annals rightC} {Z : Annals resultC}
    (vX : Compound.View X (port :: [[0],[1],[2]]) (bothPQ :: ctxC))
    (vY : Compound.View Y (port :: [[3],[4]]) (full :: supply))
    (jX : JoinOK X) (jY : JoinOK Y) {f : Frame leftC rightC resultC port port (conj P Q)}
    (r : Reduce f X Y Z) {u v : Token (ofAnnals Z).ι} (hu : ((ofAnnals Z).loc u).1 = [1])
    (hv : ((ofAnnals Z).loc v).1 = [1]) : u = v := by
  have pX : Positions (port :: [[0],[1],[2]]) (bothPQ :: ctxC) := ⟨by decide,by decide,rfl⟩
  have pY : Positions (port :: [[3],[4]]) (full :: supply) := ⟨by decide,by decide,rfl⟩
  obtain ⟨tX,eX,-⟩ := pX.target
  obtain ⟨tY,eY,-⟩ := pY.target
  rw [Compound.forest_compatibility jX jY] at r
  obtain ⟨us,vs,x,l,y,m,p,q,e,d,vx,s,vy,t,k,w⟩ := r
  obtain ⟨g,rfl,ml,-⟩ := McKinley.heads_match tX.inc eX e vX vx linked_sound s
  obtain ⟨g',rfl,mm,-⟩ := McKinley.heads_match tY.inc eY d vY vy full_sound t
  have R := McKinley.flat_bound k (B:=P) (C:=Q) rfl rfl rfl rfl ?_
    (show McKinley.Tight (Compound.Cell.rename g' full) from
      ⟨McKinley.Example15.tight_atom 0 true (g' 0),McKinley.Example15.tight_atom 1 true (g' 1)⟩)
  · obtain ⟨-,cq,-⟩ := (Compound.run_correct _).1 k rfl s t
    have en := f.enumerates e d
    obtain ⟨h,rd⟩ := view_reads w
    obtain ⟨x₁,m₁,n₁⟩ := (rd.loc u [1] _).mp (Prod.ext hu rfl)
    obtain ⟨x₂,m₂,n₂⟩ := (rd.loc v [1] _).mp (Prod.ext hv rfl)
    obtain rfl := zip_unique en.1 m₁ m₂
    have ty : x₁.ty = Q.dual := (Option.some.inj (fits_zip w.1 m₁)).symm
    refine rd.inj (congrArg Prod.fst (one_end (a:=1) (s:=true) ty ?_ n₁ n₂))
    rcases List.mem_append.mp (List.of_mem_zip m₁).2 with o|o
    · obtain ⟨c,mc,fit⟩ := McKinley.Example15.pair_of R o
      obtain ⟨c',mc',rfl⟩ := ml c mc
      have ty' : c'.ty = Q.dual := by
        have := fit.ty
        rw [ty] at this
        rw [this]; cases c' <;> rfl
      refine McKinley.Tight.fit ?_ fit
      simp only [ctxC,List.mem_cons,List.not_mem_nil,or_false] at mc'
      rcases mc' with rfl|rfl|rfl
      · cases ty'
      · exact McKinley.Example15.tight_atom 1 true (g 1)
      · exact McKinley.Example15.tight_atom 1 true (g 3)
    · have o : Q.dual ∈ Compound.ctx m := by
        rw [← cq,← ty]; exact List.mem_map_of_mem o
      obtain ⟨c,mc,ty'⟩ := List.mem_map.mp o
      obtain ⟨c',mc',rfl⟩ := mm c mc
      simp only [supply,List.mem_cons,List.not_mem_nil,or_false] at mc'
      rcases mc' with rfl|rfl <;> cases ty'
  · have o : McKinley.Broad bothPQ := by
      intro w m
      rcases Multiset.mem_add.mp m with m|m <;> cases Multiset.mem_singleton.mp m
      · exact ⟨McKinley.Example15.tight_atom 0 false 0,McKinley.Example15.tight_atom 1 false 1⟩
      · exact ⟨McKinley.Example15.tight_atom 0 false 2,McKinley.Example15.tight_atom 1 false 3⟩
    exact o.fit ((McKinley.Fit.refl _).rename g)

lemma formsC : Forms resultC (spell (scheme (conj P Q) rootsC)) := by
  have := board_forms (G:=rootsC) (F:=scheme (conj P Q) rootsC) (by decide)
  simpa only [rootsC,List.map_cons,List.map_nil,dec₀,dec₁,dec₂,dec₃,dec₄] using this

/-! ## The number of results in Example C -/

/-- The ends at the root with the code r. -/
def stock (r : ℕ) (R : Tab) : ℕ :=
  (Finset.univ.filter fun u : Fin R.length × Bool => (pick R[u.1] u.2).root = r).card

lemma stock_iso {Y Z : Annals Ω} {R C : Tab} (h : (ofAnnals Y).Shows R.table)
    (k : (ofAnnals Z).Shows C.table) (i : Y.toData.Iso Z.toData) (r : ℕ) :
    R.length = C.length ∧ stock r R = stock r C := by
  have h' := h.iso (ofAnnals_iso.mpr i)
  refine ⟨by simpa using h'.card.symm.trans k.card,?_⟩
  obtain ⟨e,_,a⟩ := h'
  obtain ⟨f,_,b⟩ := k
  let φ : Token (Fin R.length) ≃ Token (Fin C.length) :=
    (e.trans f.symm).prodCongr (Equiv.refl Bool)
  refine Finset.card_equiv φ fun u => ?_
  have l : R.table.loc u = C.table.loc (φ u) := by
    rw [← a,← b]
    exact congrArg (ofAnnals Z).loc (Prod.ext (f.apply_symm_apply _).symm rfl)
  have l' : dec (pick R[u.1] u.2).root = dec (pick C[(φ u).1] (φ u).2).root := congrArg Prod.fst l
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [dec_inj.mp l']

/-- The relation has exactly n results up to isomorphism. -/
def Exactly (n : ℕ) (Rel : Annals Ω → Prop) : Prop :=
  ∃ Zs : List (Annals Ω), Zs.length = n ∧ Zs.Pairwise (fun Y Z => ¬ Y.toData.Iso Z.toData) ∧
    ∀ Z, Rel Z ↔ ∃ W ∈ Zs, Z.toData.Iso W.toData

lemma exactly {Rel : Annals Ω → Prop} {L : List Tab} (r : ℕ) (ne : ∀ R ∈ L, R ≠ [])
    (apart : L.Pairwise fun R C => R.length ≠ C.length ∨ stock r R ≠ stock r C)
    (congr : ∀ {Y Z}, Y.toData.Iso Z.toData → Rel Y → Rel Z)
    (all : ∀ Z, Rel Z → ∃ R ∈ L, R = [] ∨ (ofAnnals Z).Shows R.table)
    (back : ∀ R ∈ L, R = [] ∨ ∃ Z, Rel Z ∧ (ofAnnals Z).Shows R.table) :
    Exactly L.length Rel := by
  have ex (R : {R // R ∈ L}) := (back R.1 R.2).resolve_left (ne R.1 R.2)
  choose z rel shows_ using ex
  refine ⟨L.attach.map z,by simp,?_,fun Z => ⟨fun k => ?_,?_⟩⟩
  · rw [List.pairwise_map]
    rw [← List.attach_map_subtype_val L,List.pairwise_map] at apart
    refine apart.imp fun {R C} h i => ?_
    obtain ⟨a,b⟩ := stock_iso (shows_ R) (shows_ C) i r
    exact h.elim (· a) (· b)
  · obtain ⟨R,m,s⟩ := all Z k
    refine ⟨z ⟨R,m⟩,List.mem_map_of_mem (List.mem_attach _ _),?_⟩
    exact ofAnnals_iso.mp (shows_iso (s.resolve_left (ne R m)) (shows_ ⟨R,m⟩))
  · rintro ⟨W,m,i⟩
    obtain ⟨R,-,rfl⟩ := List.mem_map.mp m
    exact congr (ofAnnals_iso.mp (ofAnnals_iso.mpr i).symm) (rel R)

deriving instance DecidableEq for End

/-- The tables of the runs without early collection. -/
abbrev tablesC : List Tab := runs (scheme (conj P Q) rootsC) (fun T => T) 8 [128]
  (join 128 512 512 leftTabC rightTabC)

/-- In this example no garbage arises before the last step. -/
lemma same_tables : runs (scheme (conj P Q) rootsC) (hub (scheme (conj P Q) rootsC)) 8 [128]
  (join 128 512 512 leftTabC rightTabC) = tablesC := by decide +kernel

lemma apart_tables : tablesC.length = 8 ∧ (∀ R ∈ tablesC, R ≠ []) ∧
    tablesC.Pairwise fun R C => R.length ≠ C.length ∨ stock 1 R ≠ stock 1 C := by
  decide +kernel

/-- In Example C there are eight results with early and eight with late collection, and they
are the same. -/
theorem eight_results {X : Annals leftC} {Y : Annals rightC}
    (f : Frame leftC rightC resultC port port (conj P Q))
    (sX : (ofAnnals X).Shows leftTabC.table) (sY : (ofAnnals Y).Shows rightTabC.table) :
    Exactly 8 (EliminateEarly f X Y) ∧ Exactly 8 (EliminateLate f X Y) ∧
      ∀ Z, EliminateEarly f X Y Z ↔ EliminateLate f X Y Z := by
  have h : Clear resultC (dec 128) := clear_board (by decide) (by decide)
  have cuts : Cuts (scheme (conj P Q) rootsC) (conj P Q) 128 := cuts_spec (by decide)
  obtain ⟨len,ne,apart⟩ := apart_tables
  have both : ((∀ Z, EliminateEarly f X Y Z → ∃ R ∈ tablesC, R = [] ∨ (ofAnnals Z).Shows R.table) ∧
      ∀ R ∈ tablesC, R = [] ∨ ∃ Z, EliminateEarly f X Y Z ∧ (ofAnnals Z).Shows R.table) ∧
      (∀ Z, EliminateLate f X Y Z → ∃ R ∈ tablesC, R = [] ∨ (ofAnnals Z).Shows R.table) ∧
      ∀ R ∈ tablesC, R = [] ∨ ∃ Z, EliminateLate f X Y Z ∧ (ofAnnals Z).Shows R.table := by
    have := cut_tables f dec_port dec_port h sX sY cuts formsC
    rwa [same_tables] at this
  obtain ⟨⟨e,e'⟩,l,l'⟩ := both
  have ce {Y₁ Z : Annals resultC} (i : Y₁.toData.Iso Z.toData) (k : EliminateEarly f X Y Y₁) :=
    (eliminateEarly_congr (Image.iso_refl _) (Image.iso_refl _) i).mp k
  have cl {Y₁ Z : Annals resultC} (i : Y₁.toData.Iso Z.toData) (k : EliminateLate f X Y Y₁) :=
    (eliminateLate_congr (Image.iso_refl _) (Image.iso_refl _) i).mp k
  refine ⟨len ▸ exactly 1 ne apart ce e e',len ▸ exactly 1 ne apart cl l l',fun Z => ⟨fun z => ?_,
    fun z => ?_⟩⟩
  · obtain ⟨R,m,s⟩ := e Z z
    obtain ⟨W,w,t⟩ := (l' R m).resolve_left (ne R m)
    exact cl (ofAnnals_iso.mp (shows_iso t (s.resolve_left (ne R m)))) w
  · obtain ⟨R,m,s⟩ := l Z z
    obtain ⟨W,w,t⟩ := (e' R m).resolve_left (ne R m)
    exact ce (ofAnnals_iso.mp (shows_iso t (s.resolve_left (ne R m)))) w

/-- In Example C no result of Hughes's procedure is a result of G8b, whenever garbage is
collected. There are eight results with early collection and the same eight with late collection.
Every result of G8b has one end at the root [1], and every result of Hughes's
procedure has two or more. -/
theorem example_C : ∃ (X : Annals leftC) (Y : Annals rightC)
    (f : Frame leftC rightC resultC port port (conj P Q)),
    Compound.View X (port :: [[0],[1],[2]]) (bothPQ :: ctxC) ∧
    Compound.View Y (port :: [[3],[4]]) (full :: supply) ∧ JoinOK X ∧ JoinOK Y ∧
    Exactly 8 (EliminateEarly f X Y) ∧ Exactly 8 (EliminateLate f X Y) ∧
    (∀ Z, EliminateEarly f X Y Z ↔ EliminateLate f X Y Z) ∧ (∃ Z, Reduce f X Y Z) ∧
      ∀ Z, Eliminate f X Y Z → ¬ Reduce f X Y Z := by
  have pX : Positions (port :: [[0],[1],[2]]) (bothPQ :: ctxC) := ⟨by decide,by decide,rfl⟩
  have pY : Positions (port :: [[3],[4]]) (full :: supply) := ⟨by decide,by decide,rfl⟩
  have pZ : Positions ([[0],[1],[2]] ++ [[3],[4]]) (ctxC ++ supply) :=
    ⟨by decide,by decide,rfl⟩
  obtain ⟨tX,eX,fX⟩ := pX.target
  obtain ⟨tY,eY,fY⟩ := pY.target
  obtain ⟨tZ,eZ,fZ⟩ := pZ.target
  obtain ⟨X,vX,jX⟩ := Compound.realize tX.inc eX fX linked_sound
  obtain ⟨Y,vY,jY⟩ := Compound.realize tY.inc eY fY full_sound
  have f : Frame leftC rightC resultC port port (conj P Q) :=
    case_frame eX eY eZ fX fY fZ rfl rfl
  have sX : (ofAnnals X).Shows leftTabC.table := by
    refine drawnC.1.shows ?_
    simpa only [List.map_cons,List.map_nil,dec_port,dec₀,dec₁,dec₂] using vX
  have sY : (ofAnnals Y).Shows rightTabC.table := by
    refine drawnC.2.shows ?_
    simpa only [List.map_cons,List.map_nil,dec_port,dec₃,dec₄] using vY
  obtain ⟨n₁,n₂,n₃⟩ := eight_results f sX sY
  refine ⟨X,Y,f,vX,vY,jX,jY,n₁,n₂,n₃,
    Compound.reduce_total f tX tY tZ.inc jX jY,fun Z z r => ?_⟩
  obtain ⟨Z₀,z₀,sub⟩ := contains_early z
  obtain ⟨R,m,k⟩ := (cut_tables f dec_port dec_port (clear_board (by decide) (by decide)) sX sY
    (cuts_spec (by decide)) formsC).1.1 Z₀ z₀
  have big : ∀ R ∈ runs (scheme (conj P Q) rootsC) (hub (scheme (conj P Q) rootsC)) 8
      [128] (join 128 512 512 leftTabC rightTabC), R ≠ [] ∧ ∃ a b : Fin R.length, a ≠ b ∧
        R[a].2.root = 2 ∧ R[b].2.root = 2 := by decide +kernel
  obtain ⟨ne,a,b,n,ha,hb⟩ := big R m
  obtain ⟨e,_,l⟩ := k.resolve_left ne
  obtain ⟨g,inj,_,loc⟩ := sub
  have at_ (a : Fin R.length) (h : R[a].2.root = 2) :
      ((ofAnnals Z).loc (g (e a),true)).1 = [1] := by
    refine (congrArg Prod.fst (loc (e a,true))).trans ((congrArg Prod.fst (l (a,true))).trans ?_)
    change dec R[a].2.root = [1]
    rw [h,dec₁]
  have := one_at vX vY jX jY r (at_ a ha) (at_ b hb)
  exact n (e.injective (inj (congrArg Prod.fst this)))

end PWS.LKStar.Mend.Controls
