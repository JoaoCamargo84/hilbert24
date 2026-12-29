import ProofsWithoutSyntax.LKStarGentzenDye
import ProofsWithoutSyntax.LKStarGentzenClones
import ProofsWithoutSyntax.LKStarGentzenPaintBanks

/-! Evaluation of any literal traversal in global wire names. An
unmarked endpoint of the chosen sign is unchanged up to renaming.
Every marked wire receives the corresponding fresh copy of Q. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Gentzen

open PWS.LKStar.Formula Graph
open Image hiding hit blanks ends
open Perm (Addr ASeq Val)
open Compound Cell

open Weak.Full (FPT FProves FGood)


namespace Graft

variable {ι κ μ : Type} {x y z : Cell ι} {l m : Row ι} {A B : Formula}
  {p q r s Q : Code} {w t : Mask} {R : Method} {n : ℕ}

variable {α β γ : Roster ι} {f : ι → Expansion μ} {c : ι → κ → μ} {d : Row κ}
  {b : Expansion κ} {σ : Bool}

def Idle (σ : Bool) (f : ι → Expansion μ) (α : Roster ι) :=
  ∀ i, (i,σ) ∈ ends (kept α) → ∃ j, f i = .one j

def Active (f : ι → Expansion μ) (c : ι → κ → μ) (b : Expansion κ) (α : Roster ι) :=
  ∀ i ∈ lots α, f i = b.map (c i)

lemma idle_app : Idle σ f (α ++ β) ↔ Idle σ f α ∧ Idle σ f β := by
  simp [Idle,or_imp,forall_and]

lemma active_app : Active f c b (α ++ β) ↔ Active f c b α ∧ Active f c b β := by
  simp [Active,or_imp,forall_and]

lemma Scan.len (v : Scan p α w) : (rest w).length = (kept α).length := by
  rw [← v.pat,stamp_rest,ctx_len]

lemma Scan.clen {u : Bool} (v : Scan p ((x,false)::α) ((A,u)::w)) :
    (rest w).length = (kept α).length := by
  have a := v.pat
  rw [stamp_cons,List.cons.injEq] at a
  rw [← a.2,stamp_rest,ctx_len]

lemma idle_tensor {a b : Val ι} (h : Idle σ f ((hit (Perm.andVal a b),false)::(α ++ β))) :
    Idle σ f ((hit a,false)::α) ∧ Idle σ f ((hit b,false)::β) := by
  apply idle_app.mp
  unfold Idle at *
  simp only [kept_false,kept_app,ends_cons,ends_app,Cell.draw,graph_and,support_fork] at *
  rw [add_add_add_comm] at h
  exact h

lemma reroute {m' : Row μ} (k : Shuffle) (v : Scan p α w)
    (h : Paint q ((kept α).map (dye f) ++ m')) :
    Paint (.ex (route k w) q) ((kept (k.act α)).map (dye f) ++ m') := by
  have t := Paint.ex (route k w) h
  unfold route at *
  rw [show (rest w).length = ((kept α).map (dye f)).length by rw [List.length_map,v.len],
    Shuffle.front_append,← Shuffle.map,← v.pat,kept_ex] at t
  simpa only [v.pat,v.len,List.length_map] using t

lemma paint_fuse {l m : Row μ} {u v : Multiset ι}
    (a : Paint p (l ++ clones c u d)) (g : Paint q (m ++ clones c v d)) :
    Paint (Code.fuse l.length m.length d.length p q) (l ++ m ++ clones c (u+v) d) := by
  simpa only [Code.fuse,List.length_append,clones_len] using
    (Paint.mix a g).combineEnd (clones_add c d u v)

lemma paint_rebuild {l m : Row μ} {u v : Multiset ι} {a b : Val μ}
    (h : Paint p (hit a :: (l ++ clones c u d))) (g : Paint q (hit b :: (m ++ clones c v d))) :
    Paint (Code.rebuild l.length m.length d.length p q)
      (hit (Perm.andVal a b) :: (l ++ m ++ clones c (u+v) d)) := by
  have e : (List.append l (clones c u d)).length = l.length + d.length :=
    List.length_append.trans (congrArg _ clones_len)
  simpa only [Code.rebuild,e,List.length_append,clones_len,List.length_cons,List.cons_append] using
    Paint.combineEnd (l:=hit (Perm.andVal a b)::l) (m:=m) (Paint.tensor h g) (clones_add c d u v)

theorem traverse (o : Paint Q (hit ⟨lit n (!σ),b⟩::d))
    (h : Send R (lit n σ) (ctx d) Q w p r) (v : Scan p α w)
    (u : Idle σ f α) (g : Active f c b α) :
    Paint r ((kept α).map (dye f) ++ clones c (lots α) d) := by
  induction h generalizing α with
  | ax a =>
    obtain ⟨i,rfl⟩ := scan_ax v
    obtain ⟨j,hj⟩ := u i (by
      simp only [kept_false,ends_cons,atom_support]
      cases σ <;> simp)
    simp only [kept_false,lots_false,lots_nil,clones_zero,show kept ([] : Roster ι) = [] from rfl,
      List.map_cons,List.map_nil,dye,tint_atom,hj]
    exact (Paint.ax a j).fill _
  | plugL a e =>
    cases e
    obtain ⟨i,rfl⟩ := scan_ax v
    have t := g i (by simp [atom_support])
    simp only [kept_true,kept_false,lots_true,lots_false,lots_nil,atom_support,
      Multiset.map_singleton,add_zero,clones_one,show kept ([] : Roster ι) = [] from rfl,
      List.map_cons,List.map_nil,dye,tint_atom,t,List.singleton_append]
    exact o.rename (c i)
  | plugR a e =>
    cases e
    obtain ⟨i,rfl⟩ := scan_ax v
    have t := g i (by simp [atom_support])
    simp only [kept_true,kept_false,lots_true,lots_false,lots_nil,atom_support,
      Multiset.map_singleton,add_zero,clones_one,show kept ([] : Roster ι) = [] from rfl,
      List.map_cons,List.map_nil,dye,tint_atom,t,List.singleton_append]
    exact o.rename (c i)
  | ex k _ ih =>
    have s := ih v.exchange (by simpa only [Idle,kept_perm] using u)
      (by simpa only [Active,lots_ex] using g)
    simpa only [Shuffle.act_rev,lots_ex] using reroute k v.exchange s
  | wk B _ ih =>
    obtain ⟨β,rfl,a⟩ := v.wk
    have s := ih a (by simpa [Idle,Cell.draw] using u) (by simpa [Active] using g)
    simpa only [kept_false,lots_false,List.map_cons,List.cons_append,dye] using Paint.wk B s
  | par _ ih =>
    obtain ⟨x,y,β,rfl,a⟩ := v.par
    have s := ih a (by simpa only [Idle,kept_false,par_ends] using u)
      (by simpa only [Active,lots_false] using g)
    simp only [kept_false,lots_false,List.map_cons,List.cons_append,dye_par] at s ⊢
    exact .par s
  | ctr _ ih =>
    obtain ⟨x,y,z,β,rfl,k,a⟩ := v.ctr
    have s := ih a (by simpa only [Idle,kept_false,ends_cons,k.draw,support_merge,add_assoc] using u)
      (by simpa only [Active,lots_false] using g)
    simp only [kept_false,lots_false,List.map_cons,List.cons_append] at s ⊢
    exact .ctr (dye_add f k) s
  | split _ ih =>
    obtain ⟨x,y,z,β,rfl,k,a⟩ := v.ctr
    rw [lots_sum k]
    exact ih a u (by simpa only [Active,lots_sum k] using g)
  | mix _ _ i j =>
    obtain ⟨β,γ,rfl,a,h⟩ := v.mix
    obtain ⟨t,z⟩ := idle_app.mp u
    obtain ⟨x,y⟩ := active_app.mp g
    simpa only [kept_app,lots_app,List.map_append,List.length_map,ctx_len,a.len,h.len] using
      paint_fuse (i a t x) (j h z y)
  | tensor _ _ i j =>
    obtain ⟨a,h,β,γ,rfl,_,_,v,w⟩ := v.tensor
    obtain ⟨t,z⟩ := idle_tensor u
    have k : Active f c b (β ++ γ) := by simpa only [Active,lots_false] using g
    obtain ⟨x,y⟩ := active_app.mp k
    have l := i v (by exact t) (by simpa only [Active,lots_false] using x)
    have m := j w (by exact z) (by simpa only [Active,lots_false] using y)
    simp only [kept_false,lots_false,List.map_cons,List.cons_append,dye] at l m
    simpa only [kept_false,kept_app,lots_false,lots_app,List.map_append,List.map_cons,
      List.cons_append,List.length_map,ctx_len,v.clen,w.clen,dye,tint_tensor] using
      paint_rebuild l m
  | fire e => cases e

end Graft

end PWS.LKStar.Gentzen
