import ProofsWithoutSyntax.LKStarG12Criteria

/-!
# Exactness of the tests on colourings of the context roots
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Probes

open PWS.LKStar.Formula Compound Compound.Cell
open Perm (Addr ASeq Val)

variable {Γ Δ Ω : ASeq} {i j c : Addr} {A : Formula} {κ : Type} [DecidableEq κ]
  {f : Frame Γ Δ Ω i j A} {X : Image.Annals Γ} {Y : Image.Annals Δ} {Z : Image.Annals Ω}

open Image (Annals)

lemma large_iff (b : Big A) :
    Large graphs i j X Y Z ↔ Compound.Reduce f X Y Z := by
  cases A with
  | lit => exact (b _ _ rfl).elim
  | conj | disj => rfl

theorem detect_iff (g : Input f) {H : List Addr → Rows → Prop} {Q : Annals Ω → Prop}
    (e : ∀ ⦃Z : Annals Ω⦄ ⦃zs l⦄, View Z zs l → (H zs l ↔ Q Z)) :
    Detect i j X Y H ↔ ∃ Z, Compound.Reduce f X Y Z ∧ Q Z := by
  constructor
  · rintro ⟨zs,ws,x,l,y,m,en,d,u,s,v,t,k⟩
    obtain ⟨p,q,a,b⟩ := spectrum_forces.mp k
    obtain ⟨hx,hl⟩ := f.tail en u.1
    obtain ⟨hy,hm⟩ := f.swap.tail d v.1
    have ty : y.ty = x.ty.dual := by rw [hy,hx]
    obtain ⟨hp,hq,r⟩ := graph_safe a ty s t
    obtain ⟨Z,w,_⟩ := realize g.out (f.enumerates en d) ((hl.replace hp).app (hm.replace hq)) r
    exact ⟨Z,(large_iff g.big).mp ⟨zs,ws,x,l,y,m,p,q,en,d,u,s,v,t,a,w⟩,(e w).mp b⟩
  · rintro ⟨Z,h,r⟩
    obtain ⟨zs,ws,x,l,y,m,p,q,en,d,u,s,v,t,k,w⟩ := (large_iff g.big).mpr h
    exact ⟨zs,ws,x,l,y,m,en,d,u,s,v,t,spectrum_forces.mpr ⟨p,q,k,(e w).mpr r⟩⟩

open Hughes Hughes.Linking Fibres

variable {T : Table κ} {zs : List Addr} {l : Rows}

/-- The ranking and the two observable tests suffice for the early side. -/
lemma early_terms (h : Clear Ω c)
    (a : ((ofAnnals X).encode (ofAnnals Y) f h).Shows T)
    (u : EliminateEarly f X Y Z) :
    ∃ w, Complete T Ω c A true w ∧ Reads (ofAnnals Z) T w := by
  apply ranked_word h a
  unfold Realized
  rw [wholly]
  exact (eliminateEarly_iff h).mp u

lemma terms_early (h : Clear Ω c)
    (a : ((ofAnnals X).encode (ofAnnals Y) f h).Shows T)
    {w : Word κ} (b : Complete T Ω c A true w) :
    ∃ Z, EliminateEarly f X Y Z ∧ Reads (ofAnnals Z) T w := by
  obtain ⟨Z,t,p⟩ := word_realized h a b
  unfold Realized at t
  rw [wholly] at t
  exact ⟨Z,(eliminateEarly_iff h).mpr t,p⟩

theorem recognized_iff (h : Clear Ω c)
    (a : ((ofAnnals X).encode (ofAnnals Y) f h).Shows T) (g : View Z zs l) :
    Recognized Ω c A T zs l ↔ EliminateEarly f X Y Z := by
  constructor
  · rintro ⟨w,b,m⟩
    obtain ⟨Z',k,p⟩ := terms_early h a b
    exact (eliminateEarly_iff h).mpr (((eliminateEarly_iff h).mp k).iso
      (ofAnnals_iso.mpr (((readsAt_iff p).mp m).iso g)))
  · intro k
    obtain ⟨w,b,p⟩ := early_terms h a k
    exact ⟨w,b,(readsAt_iff p).mpr g⟩

theorem detect_word (g : Input f) {w : Word κ} (k : Reads (ofAnnals Z) T w) :
    Detect i j X Y (fun zs => ReadsAt Ω zs T w) ↔ Compound.Reduce f X Y Z := by
  simp only [Detect,readsAt_iff k,spectrum_forces]
  rw [← large_iff g.big]
  constructor
  · rintro ⟨zs,ws,x,l,y,m,en,d,u,s,v,t,p,q,r,j⟩
    exact ⟨zs,ws,x,l,y,m,p,q,en,d,u,s,v,t,r,j⟩
  · rintro ⟨zs,ws,x,l,y,m,p,q,en,d,u,s,v,t,r,j⟩
    exact ⟨zs,ws,x,l,y,m,en,d,u,s,v,t,p,q,r,j⟩

end PWS.LKStar.G12.Probes
