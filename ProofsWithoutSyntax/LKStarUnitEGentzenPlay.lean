import ProofsWithoutSyntax.LKStarUnitEGentzenAlloc

/-! The calculated annotation of a literal elimination. -/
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
open PWS.LKStar.Units.Image (Annals JoinOK UnitOK Signing)
open PWS.LKStar.Image (iso_refl iso_symm iso_trans)
open PWS.LKStar.Gentzen (Shuffle)

namespace Graft

open PWS.LKStar.Units.Structural.Atomic (Port Wires Allowed allocate terms substitute compose Decodes)
open PWS.LKStar.Units.Structural.Perm (NetAt)
variable {L R : Port} {Ω : ASeq} {N : NetAt L.ι} {M : NetAt R.ι}
  {xs ys : List Addr} {x : Cell L.ι} {y : Cell R.ι} {l : Row L.ι} {m : Row R.ι}
  {f : Atomic.Frame L R Ω} {ok : Allowed L R}

variable {p q r : Code} {U V : Seq}

/-- The two ways an orientation can be used. -/
inductive Play (A : Formula) (U V : Seq) : Code → Code → Code → Prop
  | drop {p q : Code} : Play A U V (.wk A p) q (p.fill U.length V)
  | enter {p q r : Code} : LitHead q (A.dual :: V) →
      Send (solve 0) A V q (port A U) p r → Play A U V p q r

lemma port_type (h : Flat L.Γ (L.x::xs) N (x::l)) : x.ty = lit L.a L.s :=
  Option.some.inj ((List.cons.inj h.types).1.symm.trans L.lit)

lemma roster_terms (h : Flat L.Γ (L.x::xs) N (x::l)) :
    lots ((x,true)::passive l) = terms (N L.x) := by
  rw [lots_true,lots_passive,add_zero,(List.cons.inj h.slots).1]
  have e := port_type h
  rcases x with A|⟨A,t⟩
  · simp [Cell.draw,Cell.val,Atomic.terms]
  · change A = _ at e
    subst A
    simp [Cell.draw,Cell.val,Atomic.terms,graph,extract,PWS.LKStar.Atomic.support_points,
      Multiset.map_map]

lemma pass_idle (d : Decodes L.Γ L.g L.rows N) (e : Decodes R.Γ R.g R.rows M)
    (a : Flat L.Γ (L.x::xs) N (x::l)) (ok : Allowed L R) (i : Perm.Incomp L.Γ) :
    Idle L.s (allocate ok d e).replace ((x,true)::passive l) := by
  have t := (flat_view (a:=L.d) d a i serial_inj).2.nd
  rw [ends_tag] at t
  have nd := Multiset.Nodup.of_map _ t
  rw [ends_cons,Multiset.nodup_add] at nd
  constructor
  swap
  · intro z m v q u w r one
    rw [kept_true,kept_passive] at m
    have at_z : ∃ z, N z = some v := by
      have s : some v ∈ l.map Cell.val := List.mem_map.mpr ⟨z,m,q⟩
      rw [← (List.cons.inj a.slots).2,List.mem_map] at s
      exact ⟨s.choose,s.choose_spec.2⟩
    have lab := (d.ready i).labels _ _ at_z.choose_spec u w r
    rw [one] at lab
    have k : u.1 ∉ terms (N L.x) := by
      intro g
      have n := Atomic.Port.hit_name (P:=L) ⟨u.1,((Atomic.terms_spec d).2 _).mp g⟩
      cases b : u.2 <;> simp [unitLabel,n,b] at lab
    rw [Atomic.Allocation.replace,dite_eq_right k]
    exact ⟨_,rfl⟩
  intro j h
  rw [kept_true,kept_passive] at h
  have k : j ∉ terms (N L.x) := by
    intro g
    have b := (List.cons.inj a.slots).1
    rw [b] at g
    apply (Multiset.disjoint_left.mp nd.2.2) _ h
    have r := port_type a
    rcases x with A|⟨A,v⟩
    · exact (Multiset.notMem_zero _ g).elim
    · change A = _ at r
      subst A
      simp only [Cell.draw,graph,extract,PWS.LKStar.Atomic.mem_points]
      exact ⟨g,trivial⟩
  rw [Atomic.Allocation.replace,dite_eq_right k]
  exact ⟨_,rfl⟩

lemma pass_copy (d : Decodes L.Γ L.g L.rows N) (e : Decodes R.Γ R.g R.rows M)
    (a : Flat L.Γ (L.x::xs) N (x::l)) (ok : Allowed L R) {v : Expansion R.ι}
    (h : M R.x = some ⟨lit L.a (!L.s),v⟩) :
    Active (allocate ok d e).replace (copy L R) v ((x,true)::passive l) := by
  intro j k
  rw [roster_terms a] at k
  have u := ((Atomic.terms_spec d).2 j).mp k
  rw [Atomic.Allocation.replace,dite_eq_left k]
  have r : (⟨terms (M R.x),(allocate ok d e).allowed j k⟩ : Expansion R.ι) = v := by
    cases v
    simp only [h,Atomic.terms]
  rw [r]
  congr 1
  funext i
  simp [copy,u]

lemma pass_drop (d : Decodes L.Γ L.g L.rows N) (e : Decodes R.Γ R.g R.rows M)
    (ok : Allowed L R) (h : N L.x = none) (t : Paint p l) :
    Paint (p.fill (ctx l).length (ctx m))
      (l.map (dye (allocate ok d e).replace) ++ clones (copy L R) (terms (N L.x)) m) := by
  have u : ∀ i, ¬ L.used i := by simp [← (Atomic.terms_spec d).2,h,Atomic.terms]
  have k : (allocate ok d e).replace = fun i => Expansion.one (Atomic.keep R.ι u i) := by
    funext i
    simp [Atomic.Allocation.replace,Atomic.keep,mt ((allocate ok d e).exactHit i).mpr (u i)]
  have r : dye (allocate ok d e).replace = Cell.rename (Atomic.keep R.ι u) := by
    funext x
    cases x with
    | gap => rfl
    | hit v => simp [dye,tint,k,Atomic.grow_rename,Cell.rename,Perm.Val.rename]
  rw [r,h,show terms (none : Option (Val L.ι)) = 0 from rfl,clones_zero,ctx_len]
  simpa only [tag_len] using! (t.rename (Atomic.keep R.ι u)).fill (ctx m)

theorem play_paint (f : Atomic.Frame L R Ω) (ok : Allowed L R)
    (d : Decodes L.Γ L.g L.rows N) (e : Decodes R.Γ R.g R.rows M)
    (a : Flat L.Γ (L.x::xs) N (x::l)) (b : Flat R.Γ (R.x::ys) M (y::m))
    (i : Perm.Incomp L.Γ) (t : Paint p (x::l)) (w : Paint q (y::m))
    (g : Play (lit L.a L.s) (ctx l) (ctx m) p q r) :
    Paint r (l.map (dye (allocate ok d e).replace) ++ clones (copy L R) (terms (N L.x)) m) := by
  cases g with
  | drop =>
    cases t with
    | wk _ t => exact pass_drop d e ok (List.cons.inj a.slots).1 t
  | enter k s =>
    have z := port_type b
    rw [← f.atom,f.sign] at z
    rcases y with A|⟨A,u⟩
    · cases (w.light.unique k.choose_spec).2
    change A = _ at z
    subst A
    have v : Scan p ((x,true)::passive l) (port (lit L.a L.s) (ctx l)) :=
      ⟨by simpa using t,by rw [stamp_head,port_type a]⟩
    have g := pass_copy d e a ok (v:=u) (List.cons.inj b.slots).1
    simpa only [kept_true,kept_passive,roster_terms a] using traverse w s v (pass_idle d e a ok i) g

end Graft

end PWS.LKStar.Units.Structural.Gentzen
