import ProofsWithoutSyntax.LKStarG12Paths

/-!
# A compound step in place

The step moves the ends at the cut to the two new cuts, deletes the edges between them, and
copies nothing. The result is a proof again, whether or not Hughes's step would share a link.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Mass

open PWS.LKStar.Formula
open Perm (Addr ASeq)
open Hughes hiding Joined
open Hughes.Linking

variable {Γ Γ' : ASeq} {X : Linking Γ} {c : Addr} {o : Bool} {A : Formula}

section Places

variable (op : Opening Γ Γ' c o)
include op

lemma opening_leaf {s b : Bool} {p : Path} {a} (h : Leaf Γ (c,s :: b :: p) a) :
    Leaf Γ' (child c b,s :: p) a := by
  obtain ⟨q,a',k⟩ := op.some (!s) b
  obtain ⟨⟨a₂,l⟩,_⟩ := raw_leaf (op.same.mpr (op.cross h k))
  obtain ⟨A,e,m⟩ := l
  obtain ⟨s',q',e',l'⟩ := op.spot e m
  cases e'
  exact leaf_unique l' h ▸ ⟨A,e,m⟩

/-- Roots in use are not the new cuts. -/
lemma opening_far {l : Loc} {a} (h : Leaf Γ l a) (b : Bool) : l.1 ≠ child c b := by
  intro e
  have := h.live
  rw [e,op.free] at this
  exact this rfl

lemma opening_move {l : Loc} {a} (h : Leaf Γ l a) : Leaf Γ' (move c l) a := by
  by_cases n : l.1 = c
  · obtain ⟨s,b,p,rfl⟩ := op.deep h n
    rw [move_at]; exact opening_leaf op h
  · rw [move_off n]
    exact (leaf_congr (op.old n (opening_far op h))).mpr h

end Places

/-- The edges inside the new roots. -/
def halved (X : Linking Γ) (c : Addr) : SimpleGraph (Token X.ι) where
  Adj u v := X.C.Adj u v ∧ (move c (X.loc u)).1 = (move c (X.loc v)).1
  symm := ⟨fun _ _ ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩
  loopless := ⟨fun _ a => X.C.irrefl a.1⟩

lemma halved_off {u v : Token X.ι} (n : (X.loc u).1 ≠ c) : (halved X c).Adj u v ↔ X.C.Adj u v := by
  refine ⟨fun e => e.1,fun e => ⟨e,?_⟩⟩
  have r := (X.hom e).1
  rw [move_off n,move_off (r ▸ n)]; exact r

section Nice

variable (op : Opening Γ Γ' c o)
  (full : ∀ {u v}, (X.loc u).1 = c → (raw Γ).Adj (X.loc u) (X.loc v) → X.C.Adj u v)
include op full

/-- The part of a matching that leads from the end x at the cut to the end y. -/
structure Track (X : Linking Γ) (c : Addr) (U : Set (Token X.ι)) (p : Token X.ι → Token X.ι)
    (x y : Token X.ι) (D : Finset (Token X.ι)) : Prop where
  first : x ∈ D
  last : y ∈ D
  sub : ∀ v ∈ D, v ∈ U
  link : ∀ v ∈ D, Ports.flip v ∈ D
  next : ∀ v ∈ D, (X.loc v).1 ≠ c → p v ∈ D
  only : ∀ v ∈ D, (X.loc v).1 = c → v = x ∨ v = y

set_option maxHeartbeats 400000 in
lemma halved_nice : IsNice (halved X c) (wireColour X.ι) := by
  rw [nice_iff]
  intro U ne fl m
  have old := nice_iff.mp X.nice
  choose! p hp using fun u (hu : u ∈ U) => (m u hu).exists
  have uniq {u v} (hu : u ∈ U) (hv : v ∈ U) (e : (halved X c).Adj u v) : v = p u :=
    (m u hu).unique ⟨hv,e⟩ (hp u hu)
  have off {u} (hu : u ∈ U) (n : (X.loc u).1 ≠ c) : (X.loc (p u)).1 ≠ c :=
    (X.hom (hp u hu).2.1).1 ▸ n
  have deep (u : Token X.ι) (n : (X.loc u).1 = c) : ∃ s b q, X.loc u = (c,s :: b :: q) :=
    op.deep (X.leaf u) n
  -- the other end of the track, in the same class
  have track (x) (hx : x ∈ U) (n : (X.loc x).1 = c) : ∃ y D, Track X c U p x y D ∧ y ≠ x ∧
      y ∈ U ∧ (X.loc y).1 = c ∧ ¬ X.C.Adj x y := by
    let ρ (v : Token X.ι) := if (X.loc v).1 = c then v else p v
    let V : Finset (Token X.ι) := Finset.univ.filter fun v => v ∈ U
    have inV {v} : v ∈ V ↔ v ∈ U := by simp [V]
    obtain ⟨y,D,yx,fy,xD,yD,sub,cτ,cρ,only⟩ := two_ends Ports.flip _ V ρ rfl
      (fun v a => ⟨inV.mpr (fl v (inV.mp a)),Ports.flip_flip v,Ports.flip_ne v⟩) (by
      intro v a
      by_cases w : (X.loc v).1 = c
      · have : ρ v = v := ite_eq_left w
        rw [this,this]; exact ⟨a,rfl⟩
      · have s : ρ v = p v := ite_eq_right w
        have a := inV.mp a
        obtain ⟨pv,f⟩ := hp v a
        have s' : ρ (p v) = p (p v) := ite_eq_right (off a w)
        rw [s,s']
        exact ⟨inV.mpr pv,(uniq pv a f.symm).symm⟩) x (inV.mpr hx) (ite_eq_left n)
    have yU := inV.mp (sub yD)
    have yc : (X.loc y).1 = c := by
      by_contra w
      have s : ρ y = p y := ite_eq_right w
      have := (hp y yU).2.1.ne
      rw [← s,fy] at this
      exact this rfl
    have tr : Track X c U p x y D := ⟨xD,yD,fun v a => inV.mp (sub a),cτ,fun v a w => by
      have s : ρ v = p v := ite_eq_right w
      exact s ▸ cρ v a,fun v a w => only v a (ite_eq_left w)⟩
    refine ⟨y,D,tr,yx,yU,yc,fun e => ?_⟩
    refine old {v | v ∈ D} ⟨x,xD⟩ cτ fun v a => ?_
    by_cases w : (X.loc v).1 = c
    · rcases tr.only v a w with rfl|rfl
      · refine ⟨y,⟨yD,e⟩,fun z ⟨b,f⟩ => ?_⟩
        exact (tr.only z b ((X.hom f).1.symm.trans w)).resolve_left fun h => X.C.irrefl (h ▸ f)
      · refine ⟨x,⟨xD,e.symm⟩,fun z ⟨b,f⟩ => ?_⟩
        exact (tr.only z b ((X.hom f).1.symm.trans w)).resolve_right fun h => X.C.irrefl (h ▸ f)
    · have vU := tr.sub v a
      exact ⟨p v,⟨tr.next v a w,(hp v vU).2.1⟩,fun z ⟨b,f⟩ =>
        uniq vU (tr.sub z b) ((halved_off w).mpr f)⟩
  -- ends at the cut that are not joined lie in the same class
  have class_ {x y s b q} (l : X.loc x = (c,s :: b :: q)) (yc : (X.loc y).1 = c)
      (n : ¬ X.C.Adj x y) : ∃ b' q', X.loc y = (c,s :: b' :: q') ∧ (s = (!o) → b' = b) := by
    obtain ⟨t,b',q',k⟩ := deep y yc
    have n : ¬ (raw Γ).Adj (c,s :: b :: q) (c,t :: b' :: q') := by
      rw [← l,← k]; exact fun e => n (full (by rw [l]) e)
    have lx := X.leaf x
    have ly := X.leaf y
    rw [l] at lx
    rw [k] at ly
    have st : t = s := by
      by_contra d
      obtain rfl : t = !s := (other fun e => d e.symm).symm
      exact n (op.cross lx ly)
    subst st
    refine ⟨b',q',k,fun e => ?_⟩
    by_contra d
    exact n ((op.apart lx ly fun f => d f.symm).mpr (.inr e))
  have moved {u v s t b q r} (l : X.loc u = (c,s :: b :: q)) (k : X.loc v = (c,t :: b :: r)) :
      (move c (X.loc u)).1 = (move c (X.loc v)).1 := by rw [l,k,move_at,move_at]
  by_cases some_ : ∃ x ∈ U, ∃ b q, X.loc x = (c,(!o) :: b :: q)
  · obtain ⟨x₀,hx₀,b,q₀,l₀⟩ := some_
    let B : Set (Token X.ι) := {x | x ∈ U ∧ ∃ q, X.loc x = (c,(!o) :: b :: q)}
    have stay {x} (hx : x ∈ B) : ∃ y D, Track X c U p x y D ∧ y ≠ x ∧ y ∈ B := by
      obtain ⟨hx,q,l⟩ := hx
      obtain ⟨y,D,tr,yx,yU,yc,n⟩ := track x hx (by rw [l])
      obtain ⟨b',q',k,e⟩ := class_ l yc n
      exact ⟨y,D,tr,yx,yU,q',by rw [k,e rfl]⟩
    have inside {x} (hx : x ∈ B) : p x ∈ B := by
      have hx' := hx
      obtain ⟨xU,q,l⟩ := hx
      obtain ⟨pU,e⟩ := hp x xU
      have pc : (X.loc (p x)).1 = c := (X.hom e.1).1.symm.trans (by rw [l])
      obtain ⟨t,b',r,k⟩ := deep _ pc
      have same := e.2
      rw [l,k,move_at,move_at] at same
      obtain rfl : b = b' := child_inj same
      by_cases h : t = !o
      · exact ⟨pU,r,by rw [k,h]⟩
      -- otherwise two ends would be partners of p x
      obtain rfl : t = !!o := (other_not h).trans (Bool.not_not o).symm
      obtain ⟨y,_,_,yx,yU,q',k'⟩ := stay hx'
      have lp := X.leaf (p x)
      have ly := X.leaf y
      rw [k] at lp
      rw [k'] at ly
      have f : X.C.Adj (p x) y := full pc (by
        rw [k,k']
        have := op.cross (s:=!!o) lp (by rw [Bool.not_not]; exact ly)
        rwa [Bool.not_not] at this ⊢)
      exact (yx ((uniq pU yU ⟨f,moved k k'⟩).trans (uniq pU xU e.symm).symm)).elim
    let V : Set (Token X.ι) := {v | ∃ x y D, x ∈ B ∧ y ∈ B ∧ Track X c U p x y D ∧ v ∈ D}
    have inB {v} (h : v ∈ V) (n : (X.loc v).1 = c) : v ∈ B := by
      obtain ⟨x,y,D,a,a',tr,k⟩ := h
      rcases tr.only v k n with rfl|rfl
      · exact a
      · exact a'
    have toV {v} (h : v ∈ B) : v ∈ V := by
      obtain ⟨y,D,tr,_,a⟩ := stay h
      exact ⟨v,y,D,h,a,tr,tr.first⟩
    have VU {v} (h : v ∈ V) : v ∈ U := by obtain ⟨x,y,D,_,_,tr,k⟩ := h; exact tr.sub v k
    refine old V ⟨x₀,toV ⟨hx₀,q₀,l₀⟩⟩ ?_ fun v a => ?_
    · rintro v ⟨x,y,D,a,a',tr,k⟩
      exact ⟨x,y,D,a,a',tr,tr.link v k⟩
    · by_cases w : (X.loc v).1 = c
      · have vB := inB a w
        refine ⟨p v,⟨toV (inside vB),(hp v (VU a)).2.1⟩,fun z ⟨d,f⟩ => ?_⟩
        obtain ⟨_,_,l⟩ := vB
        obtain ⟨_,_,k⟩ := inB d ((X.hom f).1.symm.trans w)
        exact uniq (VU a) (VU d) ⟨f,moved l k⟩
      · obtain ⟨x,y,D,a₁,a₂,tr,k⟩ := a
        exact ⟨p v,⟨⟨x,y,D,a₁,a₂,tr,tr.next v k w⟩,(hp v (tr.sub v k)).2.1⟩,fun z ⟨d,f⟩ =>
          uniq (tr.sub v k) (VU d) ((halved_off w).mpr f)⟩
  · refine old U ne fl fun v a => ⟨p v,⟨(hp v a).1,(hp v a).2.1⟩,fun z ⟨d,f⟩ => ?_⟩
    by_cases w : (X.loc v).1 = c
    · obtain ⟨s,b,q,l⟩ := deep v w
      obtain ⟨t,b',q',k⟩ := deep z ((X.hom f).1.symm.trans w)
      have side {u s b q} (hu : u ∈ U) (l : X.loc u = (c,s :: b :: q)) : s = o := by
        by_contra d
        obtain rfl : s = !o := (other fun e => d e.symm).symm
        exact some_ ⟨u,hu,b,q,l⟩
      obtain rfl := side a l
      obtain rfl := side d k
      have lv := X.leaf v
      have lz := X.leaf z
      have e := X.hom f
      rw [l] at lv e
      rw [k] at lz e
      by_cases bb : b = b'
      · subst bb; exact uniq a d ⟨f,moved l k⟩
      · rcases (op.apart lv lz bb).mp e with h|h
        · exact (h rfl).elim
        · cases t <;> cases h
    · exact uniq a d ((halved_off w).mpr f)

end Nice

/-- The step in place. -/
def halve (X : Linking Γ) (op : Opening Γ Γ' c o)
    (full : ∀ {u v}, (X.loc u).1 = c → (raw Γ).Adj (X.loc u) (X.loc v) → X.C.Adj u v) :
    Linking Γ' where
  ι := X.ι
  C := halved X c
  loc := fun u => move c (X.loc u)
  name := X.name
  leaf := fun u => opening_move op (X.leaf u)
  hom := by
    rintro u v ⟨e,r⟩
    have h := X.hom e
    by_cases n : (X.loc u).1 = c
    · obtain ⟨s,b,p,l⟩ := op.deep (X.leaf u) n
      obtain ⟨t,b',q,k⟩ := op.deep (X.leaf v) (h.1.symm.trans n)
      rw [l,k,move_at,move_at] at r ⊢
      obtain rfl : b = b' := child_inj r
      rw [l,k] at h
      exact op.same.mpr h
    · rw [move_off n,move_off (h.1 ▸ n)]
      exact (op.away n (opening_far op (X.leaf u))).mpr h
  p4 := by
    rintro a b d e ⟨⟨h₁,k₁⟩,⟨h₂,k₂⟩,⟨h₃,k₃⟩,n₁,n₂,n₃⟩
    exact X.p4 a b d e ⟨h₁,h₂,h₃,fun k => n₁ ⟨k,k₁.trans k₂⟩,fun k => n₂ ⟨k,k₁.trans (k₂.trans k₃)⟩,
      fun k => n₃ ⟨k,k₂.trans k₃⟩⟩
  col := fun _ _ e k => X.col e k.1
  nice := halved_nice op full

/-! ## The state after a compound step in place -/

section State

variable {T : State} (ok : T.Ok) (m : c ∈ T.cuts)
  (lone : ∀ c ∈ T.cuts, ∀ A, T.Γ c = some A → T.X.Lone c A)

include ok lone in
/-- Edges at a cut are all present. -/
lemma lone_edge {d : Addr} (md : d ∈ T.cuts) {u v : Token T.X.ι} (n : (T.X.loc u).1 = d)
    (e : (raw T.Γ).Adj (T.X.loc u) (T.X.loc v)) : T.X.C.Adj u v := by
  obtain ⟨A,k⟩ := ok.cut d md
  subst n
  obtain ⟨f,x⟩ := (raw_at k).mp e
  exact (lone _ md _ k).adj (q:=(T.X.loc v).2) rfl (Prod.ext f.symm rfl) x

include ok lone in
lemma lone_one {d : Addr} (md : d ∈ T.cuts) {u v : Token T.X.ι} (n : (T.X.loc u).1 = d)
    (e : T.X.loc u = T.X.loc v) : u = v := by
  obtain ⟨A,k⟩ := ok.cut d md
  subst n
  exact (lone _ md _ k).one rfl e.symm

include lone in
lemma lone_end {l : Loc} (md : l.1 ∈ T.cuts) {a} (h : Leaf T.Γ l a) : ∃ v, T.X.loc v = l := by
  obtain ⟨A,k,s⟩ := h
  exact (lone _ md A k).all s

variable (op : Opening T.Γ Γ' c o)

/-- The state after the compound step at c in place. -/
def halfway : State where
  Γ := Γ'
  cuts := insert (0 :: c) (insert (1 :: c) (T.cuts.erase c))
  X := halve T.X op fun n e => lone_edge ok lone m n e

lemma halfway_loc (u : Token T.X.ι) : (halfway ok m lone op).X.loc u = move c (T.X.loc u) := rfl

lemma halfway_adj {u v : Token T.X.ι} : (halfway ok m lone op).X.C.Adj u v ↔
    T.X.C.Adj u v ∧ (move c (T.X.loc u)).1 = (move c (T.X.loc v)).1 := Iff.rfl

theorem halfway_lifts (l : T.X.Lifts Set.univ) : (halfway ok m lone op).X.Lifts Set.univ := by
  intro (u : Token T.X.ι) _ y r
  have r : (raw Γ').Adj (move c (T.X.loc u)) y := r
  by_cases n : (T.X.loc u).1 = c
  · obtain ⟨s,b,p,k⟩ := op.deep (T.X.leaf u) n
    rw [k,move_at] at r
    obtain ⟨t,q,rfl⟩ := op.young r
    have r := op.same.mp r
    obtain ⟨_,_,lf⟩ := raw_leaf r
    obtain ⟨v,kv⟩ := lone_end lone (l:=(c,t :: b :: q)) m lf
    refine ⟨v,Set.mem_univ _,⟨lone_edge ok lone m n (by rw [k,kv]; exact r),?_⟩,?_⟩
    · rw [k,kv,move_at,move_at]
    · rw [halfway_loc,kv,move_at]; exact (raw Γ').irrefl
  · have far := opening_far op (T.X.leaf u)
    rw [move_off n] at r
    obtain ⟨v,_,e,d⟩ := l (Set.mem_univ u.1) ((op.away n far).mp r)
    have n' : (T.X.loc v).1 ≠ c := (T.X.hom e).1 ▸ n
    refine ⟨v,Set.mem_univ _,(halved_off n).mpr e,fun k => d ?_⟩
    rw [halfway_loc,move_off n'] at k
    exact (op.away n' (opening_far op (T.X.leaf v))).mp k

/-- The step in place duplicates nothing. -/
theorem halfway_turn : Turn T (halfway ok m lone op) c (fun _ => False) (fun k => k)
    (fun u => u) where
  here := m
  dead := fun h => h.elim
  flat := fun h => h.elim
  link := fun _ => rfl
  inj := fun _ _ e => e
  sur := fun w => ⟨w,id,rfl⟩
  shape := by
    intro u _
    by_cases n : (T.X.loc u).1 = c
    · obtain ⟨s,b,p,l⟩ := op.deep (T.X.leaf u) n
      refine .inr ⟨s,b,p,l,?_,?_⟩
      · rw [halfway_loc,l,move_at]
      · change child c b ∈ insert (0 :: c) (insert (1 :: c) (T.cuts.erase c))
        cases b <;> simp [child]
    · exact .inl ⟨n,opening_far op (T.X.leaf u),move_off n⟩
  same := .inl
  glue := fun h => h.elim
  adj := fun {u v} _ _ n => halved_off fun e => n (e ▸ m)
  cuts := by
    intro d n
    change d ∈ insert (0 :: c) (insert (1 :: c) (T.cuts.erase c)) ↔ _
    have a : d ≠ 0 :: c := n false
    have b : d ≠ 1 :: c := n true
    simp [a,b,and_comm]
  none := fun _ _ => id
  back := by
    intro u v _ _ a
    have a : (raw Γ').Adj (move c (T.X.loc u)) (move c (T.X.loc v)) := a
    by_cases n : (T.X.loc u).1 = c
    · obtain ⟨s,b,p,l⟩ := op.deep (T.X.leaf u) n
      rw [l,move_at] at a
      rw [l]
      by_cases n' : (T.X.loc v).1 = c
      · obtain ⟨s',b',p',l'⟩ := op.deep (T.X.leaf v) n'
        rw [l',move_at] at a
        rw [l']
        obtain rfl := child_inj a.1
        exact op.same.mp a
      · rw [move_off n'] at a
        exact (opening_far op (T.X.leaf v) b a.1.symm).elim
    · rw [move_off n] at a
      by_cases n' : (T.X.loc v).1 = c
      · obtain ⟨s',b',p',l'⟩ := op.deep (T.X.leaf v) n'
        rw [l',move_at] at a
        exact (opening_far op (T.X.leaf u) b' a.1).elim
      · rw [move_off n'] at a
        exact (op.away n (opening_far op (T.X.leaf u))).mp a

/-- Every cut stays a single copy with all edges. -/
theorem halfway_lone : ∀ d ∈ (halfway ok m lone op).cuts, ∀ A, Γ' d = some A →
    (halfway ok m lone op).X.Lone d A := by
  have tn := halfway_turn ok m lone op
  -- the place in T
  have place {d p} (md : d ∈ (halfway ok m lone op).cuts) {w : Token T.X.ι}
      (e : move c (T.X.loc w) = (d,p)) : (T.X.loc w).1 ∈ T.cuts ∧
        ((d ≠ c ∧ (∀ b, d ≠ child c b) ∧ T.X.loc w = (d,p)) ∨
          ∃ s b q, d = child c b ∧ p = s :: q ∧ T.X.loc w = (c,s :: b :: q)) := by
    by_cases n : (T.X.loc w).1 = c
    · obtain ⟨s,b,q,l⟩ := op.deep (T.X.leaf w) n
      rw [l,move_at] at e
      exact ⟨n ▸ m,.inr ⟨s,b,q,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm,l⟩⟩
    · rw [move_off n] at e
      have f := opening_far op (T.X.leaf w)
      rw [e] at n f
      exact ⟨by rw [e]; exact ((tn.cuts f).mp md).1,.inl ⟨n,f,e⟩⟩
  intro d md A k
  constructor
  · intro p a sp
    by_cases n : ∃ b, d = child c b
    · obtain ⟨b,rfl⟩ := n
      obtain ⟨s,q,rfl,l⟩ := op.spot k sp
      obtain ⟨v,e⟩ := lone_end lone (l:=(c,s :: b :: q)) m l
      exact ⟨v,by rw [halfway_loc,e,move_at]⟩
    · push Not at n
      obtain ⟨a₁,a₂⟩ := (tn.cuts n).mp md
      obtain ⟨v,e⟩ := lone_end lone (l:=(d,p)) a₁ ⟨A,(op.old a₂ n).symm.trans k,sp⟩
      exact ⟨v,by rw [halfway_loc,e,move_off a₂]⟩
  · intro (w : Token T.X.ι) (w' : Token T.X.ι) p e e'
    obtain ⟨a,g⟩ := place md e
    obtain ⟨_,g'⟩ := place md e'
    have : T.X.loc w = T.X.loc w' := by
      rcases g with ⟨x,y,l⟩|⟨s,b,q,rfl,rfl,l⟩ <;> rcases g' with ⟨x',y',l'⟩|⟨s',b',q',z,z',l'⟩
      · rw [l,l']
      · exact (y b' z).elim
      · exact (y' b rfl).elim
      · obtain rfl := child_inj z
        obtain ⟨rfl,rfl⟩ := List.cons.inj z'
        rw [l,l']
    exact lone_one ok lone a rfl this
  · intro (w : Token T.X.ι) (w' : Token T.X.ι) p q e e' x
    obtain ⟨a,_⟩ := place md e
    have e₁ : move c (T.X.loc w) = (d,p) := e
    have e₂ : move c (T.X.loc w') = (d,q) := e'
    have y := tn.back (u:=w) (v:=w') id id (by
      change (raw Γ').Adj (move c (T.X.loc w)) (move c (T.X.loc w'))
      rw [e₁,e₂]; exact ⟨rfl,A,k,x⟩)
    exact ⟨lone_edge ok lone a rfl y,by rw [e₁,e₂]⟩

end State

end PWS.LKStar.G12.Mass
