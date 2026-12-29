import ProofsWithoutSyntax.LKStarUnitEElementarySuspended

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Elementary

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place Decodes decode
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val)
open PWS.LKStar.Units.Structural.Compound Cell


/-! # Every structural rewrite preserves separation -/

variable {n : ℕ} {x y z u v : Slot} {l m d e p q f k a b c g : Rows}
  {A B : Formula} {s t w : Marks} {i : ℕ} {K : Set ℕ} {r : Bool}
  {L D M E : Seq} {j h : Val ℕ}


lemma fresh_blanks (h : Fresh l) (D : Seq) : Fresh (l ++ blanks D) := by
  rw [Fresh,ends,live_app,live_blanks,List.append_nil]
  exact h

lemma separate_cut_start (n : ℕ) (i : Sound (x::l)) (j : Sound (y::m)) :
    Separated (.send n x.ty y m ((x,true)::quiet l)) := by
  exact ⟨j,by rw [input_cons,input_quiet]; exact i.nd⟩

lemma separate_mix (i : Fresh (l ++ d)) (j : Fresh (m ++ e)) :
    Fresh ((tag even l ++ tag odd m) ++ tag even d ++ tag odd e) := by
  have q := Fresh.tags i j
  rw [tag_app,tag_app] at q
  rw [List.append_assoc (tag even l ++ tag odd m)]
  exact q.perm (Compound.weave ..)

lemma separate_rebuild (i : Fresh ((x::l) ++ d)) (j : Fresh ((y::m) ++ e)) :
    Fresh (((x.rename even)::(tag even l ++ tag even d)) ++
      ((y.rename odd)::(tag odd m ++ tag odd e))) := by
  have h := Fresh.tags i j
  simp only [tag_app,tag_cons,List.cons_append] at h
  exact h

lemma separate_weave (h : Fresh ([z] ++ (a ++ b ++ (c ++ g)))) :
    Fresh ((z::(a ++ c)) ++ b ++ g) := by
  simp only [Fresh,ends_app,ends_cons,List.cons_append] at h ⊢
  convert h using 1
  ac_rfl

lemma separate_clear (s : Slices K l m) (h : Fresh (x::l)) : Fresh (m ++ []) := by
  rw [Fresh,List.append_nil,Slices.ends_eq s]
  rw [Fresh,ends_cons] at h
  exact (Multiset.nodup_add.mp h).2.1.filter _

theorem Redex.separated {a b : Panel} (i : Redex a b) (t : Typed a L D)
    (s : Separated a) : Separated b := by
  cases i with
  | eraseL => exact fresh_blanks s.1.ungap.nd _
  | eraseR => exact (fresh_blanks s.2.ungap.nd _).perm List.perm_append_comm
  | left => exact separate_cut_start _ s.1 s.2
  | right =>
    exact ⟨simple_nil,separate_cut_start _ s.2 s.1,fun _ _ _ => trivial⟩
  | swap => exact Fresh.perm s.2.1 List.perm_append_comm
  | ax => exact fresh_blanks (Sound.ax _ _).nd _
  | plugL | plugR => exact s.1.nd
  | one => exact fresh_blanks (Sound.one _).nd _
  | route u =>
    have a := s.2.perm (u.symm.map Prod.fst)
    exact ⟨a.simple.append s.2.simple,⟨s.1,a⟩,fun _ _ _ => trivial⟩
  | returnRoute u => exact Fresh.perm s.2.1 (u.spec.1.append_right _)
  | pad => exact ⟨simple_nil,⟨s.1,s.2⟩,fun _ _ _ => trivial⟩
  | returnPad => exact s.2.1
  | par =>
    have a := s.2
    rw [Fresh,input_cons,par_ends] at a
    exact ⟨simple_nil,⟨s.1,a⟩,fun _ _ _ => trivial⟩
  | returnPar =>
    change Fresh ((Compound.par _ _ :: _) ++ _)
    rw [Fresh,List.cons_append,par_ends]
    exact s.2.1
  | add h => exact ⟨simple_nil,⟨s.1,(fresh_sum h).mp s.2⟩,fun _ _ _ => trivial⟩
  | returnAdd h => exact (fresh_sum h).mpr s.2.1
  | split h => exact ⟨s.1,(fresh_sum h).mp s.2⟩
  | mix =>
    have a := s.2
    rw [input_app] at a
    exact ⟨simple_nil,⟨s.1,a.parts.1⟩,⟨s.1,a.parts.2⟩,fun _ _ _ _ _ _ => trivial⟩
  | tensor =>
    have a := s.2
    rw [input_cons,input_app] at a
    exact ⟨simple_nil,⟨s.1,a.openTensor.1⟩,⟨s.1,a.openTensor.2⟩,fun _ _ _ _ _ _ => trivial⟩
  | fire =>
    have a := s.2
    rw [input_cons,input_app] at a
    have h := t.send_inv.1
    exact ⟨Fresh.simple s.1.nd,⟨s.1,a.openTensor.1⟩,⟨s.1,a.openTensor.2⟩,
      fun _ _ _ _ p q => ⟨s.1,send_return h s.1 p,send_return h s.1 q⟩⟩
  | combine => exact separate_mix s.2.1 s.2.2.1
  | rebuild => exact ⟨simple_nil,separate_rebuild s.2.1 s.2.2.1,fun _ _ _ => trivial⟩
  | join => exact Fresh.closeTensor s
  | brokenL => exact separate_brokenL s
  | brokenR => exact separate_brokenR s
  | delete => exact s
  | clear _ k => exact separate_clear k s
  | dropL | dropR => exact s.2.2 _ _ .refl
  | weave => exact separate_weave s.2.1
  | firstL =>
    obtain ⟨i,j,k⟩ := s.2.2.2 _ _ _ _ .refl .refl
    exact separate_expose (Redex.typed .firstL t) j k i.openPar
  | firstR =>
    obtain ⟨i,j,k⟩ := s.2.2.2 _ _ _ _ .refl .refl
    exact separate_expose (Redex.typed .firstR t) k j (i.openPar.perm (List.Perm.swap ..))
  | second =>
    obtain ⟨i,j⟩ := s.2.2 _ _ .refl
    exact ⟨simple_nil,⟨i,j.perm List.perm_middle⟩,fun _ _ _ => trivial⟩
  | «seal» => exact separate_collect _ s.2.1
  | again => exact s.2.2 _ _ .refl
  | nil =>
    have a := (show Fresh (_ ++ [] ++ []) from s)
    exact a.parts.1
  | merge h => exact separate_merge h s
  | push => exact s.2.2 _ _ .refl

end PWS.LKStar.Units.Structural.Elementary
