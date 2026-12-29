import ProofsWithoutSyntax.LKStarUnitEGentzenPicture

/-! Re-reading the *chosen* receiver. If an exposed syntax tree is
equivalent to another one, it admits the latter's very annotation, not
just an isomorphic output class. Thus a run need never consult a forest
oracle when it chooses a representative. -/
noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Gentzen

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell
open PWS.LKStar.Units.Structural.Weak.Full (FPT FProves FGood)
open PWS.LKStar.Gentzen (Shuffle)
open PWS.LKStar.Units.Structural.Weak.Full (lax Ilax CP LiveWires renameD)

variable {Γ : ASeq} {zs : List Addr} {l m : Rows} {p q : Paper Γ} {a b : Code}

theorem Draws.live (d : Draws p.tree zs l) (u : Boundary Γ zs (ctx l)) (s : Sound l) :
    LiveWires p.tree = Set.univ := by
  obtain ⟨f,i,t⟩ := d
  have e : renameD f (Ilax p.tree) = ink zs l := by
    rw [← t]
    funext z
    exact (Weak.Full.lax_comp p.tree id f z).symm
  have k : Weak.Allowed p.tree.concl (renameD f (Ilax p.tree)) ∅ Set.univ := by
    rw [p.proves.2.1,e,← u.eq]
    exact (allowed_ink s u.enum.1 (u.len.trans (ctx_len l))).mpr fun x _ => balanced_all x
  exact Set.eq_univ_of_univ_subset ((Weak.Full.allowed_rename i).mp k).subset_hub

lemma Draws.whole (d : Draws p.tree zs l) (u : Boundary Γ zs (ctx l)) (s : Sound l) :
    Weak.Full.CP p.tree = Ilax p.tree := by
  rw [Weak.Full.CP,d.live (p:=p) u s,Weak.keep_univ]

lemma ink_tag (f : ℕ → ℕ) (zs : List Addr) (l : Rows) :
    ink zs (tag f l) = renameD f (ink zs l) := by
  funext z
  unfold ink tag renameD
  rw [List.map_map,← table_map,List.map_map]
  congr 2
  exact funext fun x => rename_draw x f

lemma row_unique (s : Sound l) (a : ctx l = ctx m)
    (d : l.map Cell.draw = m.map Cell.draw) : l = m := by
  have u := Elementary.Fresh.simple (l:=l) s.nd
  clear s
  induction l generalizing m with
  | nil => cases m <;> first | rfl | cases a
  | cons x l ih =>
    cases m with
    | nil => cases a
    | cons y m =>
      obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp u
      obtain ⟨e,k⟩ := List.cons.inj a
      obtain ⟨f,r⟩ := List.cons.inj d
      exact congrArg₂ List.cons (Chart.unique hx ⟨rfl,rfl⟩ ⟨e.symm,f.symm⟩) (ih k r hl)

lemma ink_inj (s : Sound l) (u : Boundary Γ zs (ctx l)) (a : ctx l = ctx m)
    (d : ink zs l = ink zs m) : l = m := by
  apply row_unique s a
  apply map_some_inj
  have e : zs.length = (l.map Cell.draw).length := by simpa using u.len
  have g : zs.length = (m.map Cell.draw).length := by simpa using u.len.trans (congrArg List.length a)
  exact (table_list u.enum.1 e).symm.trans ((congrArg (List.map · zs) d).trans
    (table_list u.enum.1 g))

/-- Equality of conclusions and CP at a single address list suffices. -/
theorem transfer_paint (w : p.tree = a.write zs)
    (y : Boundary Γ zs (ctx m)) (h : Paint a m) (k : Sound m)
    (d : Boundary Γ zs (ctx l)) (s : Sound l) (v : View p.cp zs l) : Paint a l := by
  obtain ⟨q,j,r⟩ := reference d s
  have e := related_hub.mp (related_iff.mpr (v.iso r))
  have t : Draws p.tree zs m := w.symm ▸ h.draws k.nd y.nice (y.len.trans (ctx_len m))
  obtain ⟨i,_,g⟩ := e
  rw [t.whole (p:=p) y k,j.whole (p:=q) d s] at g
  obtain ⟨f,b,c⟩ := t
  obtain ⟨u,_,z⟩ := j
  let F := Function.extend f (u ∘ i) (fun _ => 0)
  have a' : F ∘ f = u ∘ i := funext fun x => b.extend_apply (u ∘ i) (fun _ => 0) x
  have a'' : lax p.tree i = Ilax q.tree := by
    funext x
    exact (Weak.Full.lax_comp p.tree id i x).trans (g x)
  have eq : ink zs (tag F m) = ink zs l := by
    rw [ink_tag,← c,← z]
    funext x
    change (lax p.tree f x).map (Graph.rename F) = _
    rw [← Weak.Full.lax_comp,a',Weak.Full.lax_comp,a'']
    exact (Weak.Full.lax_comp q.tree id u x).symm
  have r' := ink_inj s d ((d.unique y).trans (ctx_tag F).symm) eq.symm
  exact r'.symm ▸ h.rename F

theorem Clean.read (c : Clean a (ctx l)) (u : Boundary Γ zs (ctx l)) (s : Sound l)
    (v : View (u.print c.free).cp zs l) : Paint a l := by
  obtain ⟨m,h,e,_,k⟩ := c.choose_spec.decorate
  exact transfer_paint rfl (e.symm ▸ u) h k u s v

end PWS.LKStar.Units.Structural.Gentzen
