import ProofsWithoutSyntax.LKStarHughesThread
import ProofsWithoutSyntax.LKStarHughesListed
import ProofsWithoutSyntax.LKStarCompoundBoard

/-!
# Tables of drawn proofs

A finite test reads the table of an Annals proof off its trees. The proof may use Mix.
-/

noncomputable section

namespace PWS.LKStar.Hughes.Eval

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Image (Annals)
open Compound (Rows Slot View)
open Linking

variable {Γ : ASeq} {X : Annals Γ} {cs : List ℕ} {l : Rows} {T : Tab} {w : ℕ → ℕ}

instance {G : PWS.LKStar.Graph ℕ} {u v : Token ℕ} : Decidable (G.Linked u v) :=
  inferInstanceAs (Decidable ((u,v) ∈ G.edges ∨ (v,u) ∈ G.edges))

/-- T is the table of the trees l at the roots with the codes cs, and link k of T is the
wire w k. -/
def Drawn (cs : List ℕ) (l : Rows) (T : Tab) (w : ℕ → ℕ) : Prop :=
  (∀ a b : Fin T.length, w a = w b → a = b) ∧
  (∀ (k : Fin T.length) (b : Bool), ∃ r ∈ cs.zip l, r.1 = (pick T[k] b).root ∧
    ((w k,b),(pick T[k] b).path) ∈ r.2.draw.vertices) ∧
  (∀ (k : Fin T.length) (b : Bool) (m : Fin T.length) (c : Bool),
    bit (pick T[k] b).near (pos m c) = true ↔ ∃ x ∈ l, x.draw.Linked (w k,b) (w m,c)) ∧
  (∀ x ∈ l, ∀ q ∈ x.draw.vertices, ∃ k : Fin T.length, w k = q.1.1) ∧
  ∀ x ∈ l, ∀ q ∈ x.draw.vertices, (q.2,q.1.2) ∈ signs x.ty

instance : Decidable (Drawn cs l T w) := inferInstanceAs (Decidable (_ ∧ _))

lemma fits_zip {zs : List Addr} (f : Compound.FitsAt Γ zs l) {z : Addr} {x : Slot}
    (m : (z,x) ∈ zs.zip l) : Γ z = some x.ty := by
  unfold Compound.FitsAt at f
  induction zs generalizing l with
  | nil => cases m
  | cons a zs ih =>
    cases l with
    | nil => cases m
    | cons y l =>
      obtain ⟨p,q⟩ := List.cons.inj f
      rcases List.mem_cons.mp m with m|m
      · cases m; exact p
      · exact ih q m

theorem Drawn.shows (d : Drawn cs l T w) (v : View X (cs.map dec) l) :
    (ofAnnals X).Shows T.table := by
  classical
  obtain ⟨inj,loc,adj,all,sign⟩ := d
  obtain ⟨h,r⟩ := view_reads v
  have at_ (u : Token (ofAnnals X).ι) : ∃ x ∈ l, ((ofAnnals X).loc u).1 ∈ cs.map dec ∧
      (h u,((ofAnnals X).loc u).2) ∈ x.draw.vertices ∧ (h u).2 = u.2 := by
    obtain ⟨x,m,k⟩ := (r.loc u _ _).mp rfl
    have o := List.of_mem_zip m
    refine ⟨x,o.2,o.1,k,?_⟩
    obtain ⟨n,s⟩ := mem_signs.mp (sign x o.2 _ k)
    obtain ⟨F,e,s'⟩ := (ofAnnals X).leaf u
    obtain rfl : F = x.ty := Option.some.inj (e.symm.trans (fits_zip v.1 m))
    exact tint_inj ((spot_unique s s' : _ = tint u.2 ((ofAnnals X).name u.1)))
  have ex (i : (ofAnnals X).ι) : ∃ k : Fin T.length, w k = (h (i,false)).1 := by
    obtain ⟨x,m,_,k,_⟩ := at_ (i,false)
    exact all x m _ k
  choose e he using ex
  have name (u : Token (ofAnnals X).ι) : h u = (w (e u.1),u.2) := by
    refine Prod.ext ?_ (at_ u).choose_spec.2.2.2
    rw [he]
    exact (r.link u (u.1,false)).mpr rfl
  have bij : Function.Bijective e := by
    constructor
    · intro i j q
      have := (r.link (i,false) (j,false)).mp (by rw [name,name]; exact congrArg (fun k : Fin T.length => w k) q)
      exact this
    · intro k
      obtain ⟨x,m,_,q⟩ := loc k false
      obtain ⟨u,g⟩ := r.all (w k,false) (mem_ends.mpr ⟨x.2,(List.of_mem_zip m).2,support_of q⟩)
      refine ⟨u.1,inj _ _ ?_⟩
      rw [name] at g
      exact congrArg Prod.fst g
  let E := Equiv.ofBijective e bij
  have back (k : Fin T.length) (b : Bool) : h (E.symm k,b) = (w k,b) := by
    rw [name]
    exact Prod.ext (congrArg (fun k : Fin T.length => w k) (E.apply_symm_apply k)) rfl
  refine ⟨E.symm,fun u v => ?_,fun u => ?_⟩
  · refine (r.adj _ _).trans ?_
    rw [back,back]
    exact (adj u.1 u.2 v.1 v.2).symm
  · obtain ⟨⟨c,x⟩,m,q,k⟩ := loc u.1 u.2
    refine (r.loc (E.symm u.1,u.2) _ _).mpr ⟨x,?_,by rw [back]; exact k⟩
    rw [List.zip_map_left]
    refine List.mem_map.mpr ⟨(c,x),m,Prod.ext ?_ rfl⟩
    exact congrArg dec q

/-- The formulas at the roots of a board. -/
lemma board_forms {F : ℕ → Formula} {G : Ctx} (h : forms F G = true) :
    Forms (Compound.Examples.board (G.map fun r => dec r.1) (G.map Prod.snd)) (spell F) := by
  unfold forms at h
  rw [every_eq] at h
  intro z A k
  induction G with
  | nil => cases k
  | cons r G ih =>
    change (if z = dec r.1 then some r.2 else _) = some A at k
    split_ifs at k with e
    · subst e
      rw [spell_dec]
      exact (Option.some.inj k).symm.trans (eqv_iff.mp (h r (List.mem_cons_self ..)))
    · exact ih (fun q m => h q (List.mem_cons_of_mem _ m)) k

end PWS.LKStar.Hughes.Eval
