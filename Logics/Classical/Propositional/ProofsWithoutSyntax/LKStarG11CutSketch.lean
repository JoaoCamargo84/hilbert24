import ProofsWithoutSyntax.LKStarHughesThread
import ProofsWithoutSyntax.LKStarHughesListed
import ProofsWithoutSyntax.LKStarHughesRigid

/-!
# Tables of proofs that are given by rows of witnesses

The examples of G8b and G8i are rows of witnesses, not derivations. A draft lists the ends
and the edges of a witness. With the drafts of all rows the kernel reads off the table of
the proof, and Hughes's procedure can then be evaluated.
-/

noncomputable section

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula Graph Compound
open Image (Annals left right both graph graph_and graph_atom)
open Perm (Addr ASeq Val)
open Compound.Cell

variable {ι : Type}

/-- The ends of a witness with their paths, and its edges. -/
abbrev Draft := List (Token ℕ × Path) × List (Token ℕ × Token ℕ)

namespace Draft

def leaf (i : ℕ) (s : Bool) : Draft := ([((i,s),[])],[])

def glue (d e : Draft) : Draft := (d.1 ++ e.1,d.2 ++ e.2)

def pair (t : Bool) (d e : Draft) : Draft :=
  (d.1.map (fun x => (x.1,false :: x.2)) ++ e.1.map (fun x => (x.1,true :: x.2)),
    d.2 ++ e.2 ++ if t then (d.1.map Prod.fst).product (e.1.map Prod.fst) else [])

end Draft

def Sketched (g : Graph ℕ) (d : Draft) : Prop := g.vertices = ↑d.1 ∧ g.edges = ↑d.2

lemma drawn_empty : Sketched empty ([],[]) := ⟨rfl,rfl⟩

lemma drawn_fork {g h : Graph ℕ} {d e : Draft} (a : Sketched g d) (b : Sketched h e) (t : Bool) :
    Sketched (fork t g h) (.pair t d e) := by
  obtain ⟨a,a'⟩ := a
  obtain ⟨b,b'⟩ := b
  constructor
  · change Multiset.map _ g.vertices + Multiset.map _ h.vertices = _
    rw [a,b]; rfl
  · change g.edges + h.edges + _ = _
    rw [a,b,a',b']
    cases t
    · exact add_zero _ |>.trans (by simp [Draft.pair])
    · rw [ite_eq_left rfl,Multiset.map_coe,Multiset.map_coe]
      exact congrArg _ (Multiset.coe_product _ _)

lemma drawn_atom (a : ℕ) (s : Bool) (i : ℕ) : Sketched (graph (Image.atom a s i)) (.leaf i s) := by
  rw [graph_atom]; exact ⟨rfl,rfl⟩

lemma drawn_and {v w : Val ℕ} {d e : Draft} (a : Sketched (graph v) d) (b : Sketched (graph w) e) :
    Sketched (graph (Perm.andVal v w)) (.pair true d e) := by
  rw [graph_and]; exact drawn_fork a b true

lemma drawn_both {v w : Val ℕ} {d e : Draft} (a : Sketched (graph v) d) (b : Sketched (graph w) e) :
    Sketched (graph (both v w)) (.pair false d e) := drawn_fork a b false

lemma drawn_left {v : Val ℕ} {d : Draft} (a : Sketched (graph v) d) (B : Formula) :
    Sketched (graph (left v B)) (.pair false d ([],[])) := drawn_fork a drawn_empty false

lemma drawn_right {v : Val ℕ} {d : Draft} (a : Sketched (graph v) d) (A : Formula) :
    Sketched (graph (right A v)) (.pair false ([],[]) d) := drawn_fork drawn_empty a false

lemma drawn_merge {g h : Graph ℕ} {d e : Draft} (a : Sketched g d) (b : Sketched h e) :
    Sketched (g.merge h) (.glue d e) := by
  obtain ⟨a,a'⟩ := a
  obtain ⟨b,b'⟩ := b
  exact ⟨by change g.vertices + h.vertices = _; rw [a,b]; rfl,
    by change g.edges + h.edges = _; rw [a',b']; rfl⟩

lemma drawn_plus_lit {a : ℕ} {s : Bool} {x y : Expansion ℕ} {d e : Draft}
    (h : Sketched (graph ⟨lit a s,x⟩) d) (k : Sketched (graph ⟨lit a s,y⟩) e) :
    Sketched (graph ⟨lit a s,Expansion.plus x y⟩) (.glue d e) := by
  have : graph ⟨lit a s,Expansion.plus x y⟩ = (graph ⟨lit a s,x⟩).merge (graph ⟨lit a s,y⟩) :=
    Graph.collect_add _ _ _
  rw [this]; exact drawn_merge h k

lemma drawn_plus_conj {A B : Formula} {x y : Expansion (Tree ℕ A × Tree ℕ B)} {d e : Draft}
    (h : Sketched (graph ⟨conj A B,x⟩) d) (k : Sketched (graph ⟨conj A B,y⟩) e) :
    Sketched (graph ⟨conj A B,Expansion.plus x y⟩) (.glue d e) := by
  have : graph ⟨conj A B,Expansion.plus x y⟩ =
      (graph ⟨conj A B,x⟩).merge (graph ⟨conj A B,y⟩) := Graph.collect_add _ _ _
  rw [this]; exact drawn_merge h k

/-- The code of a root, its formula and the draft of its witness. -/
abbrev Sheet := List (ℕ × Formula × Draft)

def Drafted : List Addr → Rows → Sheet → Prop
  | [],[],[] => True
  | z :: zs,x :: l,s :: S => Eval.dec s.1 = z ∧ x.ty = s.2.1 ∧ Sketched x.draw s.2.2 ∧ Drafted zs l S
  | _,_,_ => False

lemma Drafted.to {zs : List Addr} {l : Rows} {S : Sheet} (h : Drafted zs l S) :
    (∀ s ∈ S, ∃ x, (Eval.dec s.1,x) ∈ zs.zip l ∧ x.ty = s.2.1 ∧ Sketched x.draw s.2.2) ∧
    ∀ x ∈ l, ∃ s ∈ S, Sketched x.draw s.2.2 := by
  induction zs generalizing l S with
  | nil =>
    cases l <;> cases S <;> first | exact h.elim | exact ⟨by simp,by simp⟩
  | cons z zs ih =>
    cases l with
    | nil => cases S <;> exact h.elim
    | cons x l =>
      cases S with
      | nil => exact h.elim
      | cons s S =>
        obtain ⟨rfl,a,b,h⟩ := h
        obtain ⟨p,q⟩ := ih h
        constructor
        · rintro t (_|⟨_,m⟩)
          · exact ⟨x,List.mem_cons_self ..,a,b⟩
          · obtain ⟨y,n,r⟩ := p t m
            exact ⟨y,List.mem_cons_of_mem _ n,r⟩
        · rintro y (_|⟨_,m⟩)
          · exact ⟨s,List.mem_cons_self ..,b⟩
          · obtain ⟨t,n,r⟩ := q y m
            exact ⟨t,List.mem_cons_of_mem _ n,r⟩

namespace Eval

/-- The end of the token w. -/
def spotted (S : Sheet) (names : List ℕ) (w : Token ℕ) : End :=
  let near := (names.flatMap fun n => [(n,false),(n,true)]).zipIdx.foldr (fun v m =>
    if S.any fun s => s.2.2.2.contains (w,v.1) || s.2.2.2.contains (v.1,w) then m + 2 ^ v.2 else m) 0
  match S.findSome? fun s => (s.2.2.1.find? fun x => x.1 == w).map fun x => (s.1,x.2) with
  | some (c,p) => ⟨c,p,near⟩
  | none => ⟨0,[],near⟩

/-- The table of a sheet. -/
def plot (S : Sheet) (names : List ℕ) : Tab :=
  names.map fun n => (spotted S names (n,false),spotted S names (n,true))

/-- The conditions on the table. -/
structure Plots (S : Sheet) (names : List ℕ) (T : Tab) : Prop where
  size : names.length = T.length
  nodup : names.Nodup
  all : ∀ s ∈ S, ∀ x ∈ s.2.2.1, x.1.1 ∈ names
  loc : ∀ u : Token (Fin T.length), ∃ s ∈ S, s.1 = (pick T[u.1] u.2).root ∧
    ((names.getD u.1 0,u.2),(pick T[u.1] u.2).path) ∈ s.2.2.1 ∧
      ((pick T[u.1] u.2).path,u.2) ∈ signs s.2.1
  adj : ∀ u v : Token (Fin T.length), T.table.adj u v = S.any fun s =>
    decide (((names.getD u.1 0,u.2),(names.getD v.1 0,v.2)) ∈ s.2.2.2) ||
      decide (((names.getD v.1 0,v.2),(names.getD u.1 0,u.2)) ∈ s.2.2.2)

lemma Plots.adj_iff {S : Sheet} {names : List ℕ} {T : Tab} (p : Plots S names T)
    (u v : Token (Fin T.length)) : T.table.adj u v = true ↔ ∃ s ∈ S,
      ((names.getD u.1 0,u.2),(names.getD v.1 0,v.2)) ∈ s.2.2.2 ∨
        ((names.getD v.1 0,v.2),(names.getD u.1 0,u.2)) ∈ s.2.2.2 := by
  rw [p.adj,List.any_eq_true]
  simp only [Bool.or_eq_true,decide_eq_true_iff]

end Eval

open Eval

lemma getD_at {l : List ℕ} {k : ℕ} (h : k < l.length) : l.getD k 0 = l[k] := by simp [h]

theorem Reads.plots {Γ : ASeq} {X : Linking Γ} {zs : List Addr} {l : Rows}
    {h : Token X.ι → Token ℕ} (r : Reads X zs l h) (f : FitsAt Γ zs l) {S : Sheet}
    (d : Drafted zs l S) {names : List ℕ} {T : Tab} (p : Plots S names T) :
    X.Shows T.table := by
  obtain ⟨d₁,d₂⟩ := d.to
  let g (k : Fin T.length) : ℕ := names.getD k 0
  have ginj {k k' : Fin T.length} (e : g k = g k') : k = k' := by
    have a : k.1 < names.length := by rw [p.size]; exact k.isLt
    have b : k'.1 < names.length := by rw [p.size]; exact k'.isLt
    simp only [g,getD_at a,getD_at b] at e
    exact Fin.ext ((List.Nodup.getElem_inj_iff p.nodup).mp e)
  -- every token of the table is a token of X with the same sign
  have ex (u : Token (Fin T.length)) : ∃ w : Token X.ι, h w = (g u.1,u.2) ∧
      X.loc w = T.table.loc u ∧ w.2 = u.2 := by
    obtain ⟨s,m,a,b,c⟩ := p.loc u
    obtain ⟨x,n,t,e⟩ := d₁ s m
    have v : ((g u.1,u.2),(pick T[u.1] u.2).path) ∈ x.draw.vertices := by rw [e.1]; exact b
    obtain ⟨w,q⟩ := r.all _ (mem_ends.mpr ⟨x,(List.of_mem_zip n).2,mem_support.mpr ⟨_,v⟩⟩)
    have at_ : X.loc w = T.table.loc u := by
      refine (r.loc w _ _).mpr ⟨x,?_,by rw [q]; exact v⟩
      rw [← a]; exact n
    refine ⟨w,q,at_,?_⟩
    obtain ⟨k,i⟩ := mem_signs.mp c
    have y : Leaf Γ (X.loc w) (tint u.2 k) := by
      rw [at_]
      refine ⟨s.2.1,?_,i⟩
      change Γ (dec _) = _
      rw [← a,← t]
      exact fits_at f n
    exact tint_inj (leaf_unique (X.leaf w) y)
  choose φ φh φl φs using ex
  have pair (k : Fin T.length) (b : Bool) : φ (k,b) = ((φ (k,false)).1,b) := by
    refine Prod.ext ?_ (φs _)
    exact (r.link (φ (k,b)) (φ (k,false))).mp (by rw [φh,φh])
  have bij : Function.Bijective fun k => (φ (k,false)).1 := by
    constructor
    · intro k k' e
      have := (r.link _ _).mpr e
      rw [φh,φh] at this
      exact ginj this
    · intro i
      obtain ⟨x,m,n⟩ := (r.loc (i,false) _ _).mp rfl
      obtain ⟨s,o,e⟩ := d₂ x (List.of_mem_zip m).2
      rw [e.1] at n
      obtain ⟨k,a,b⟩ := List.getElem_of_mem (p.all s o _ n)
      refine ⟨⟨k,p.size ▸ a⟩,?_⟩
      apply (r.link _ (i,false)).mp
      rw [φh,← b]
      exact getD_at a
  refine ⟨Equiv.ofBijective _ bij,fun u v => ?_,fun u => ?_⟩
  · change X.C.Adj ((φ (u.1,false)).1,u.2) ((φ (v.1,false)).1,v.2) ↔ _
    rw [← pair,← pair,r.adj,φh,φh,p.adj_iff]
    constructor
    · rintro ⟨x,m,l⟩
      obtain ⟨s,o,e⟩ := d₂ x m
      refine ⟨s,o,?_⟩
      unfold Graph.Linked at l
      rw [e.2] at l; exact l
    · rintro ⟨s,o,l⟩
      obtain ⟨x,m,_,e⟩ := d₁ s o
      refine ⟨x,(List.of_mem_zip m).2,?_⟩
      unfold Graph.Linked
      rw [e.2]; exact l
  · change X.loc ((φ (u.1,false)).1,u.2) = _
    rw [← pair]; exact φl u

theorem view_plots {Γ : ASeq} {X : Annals Γ} {zs : List Addr} {l : Rows} (v : View X zs l)
    {S : Sheet} (d : Drafted zs l S) {names : List ℕ} {T : Tab} (p : Plots S names T) :
    (ofAnnals X).Shows T.table := by
  obtain ⟨h,r⟩ := view_reads v
  exact r.plots v.1 d p

end PWS.LKStar.Hughes
