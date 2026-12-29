import ProofsWithoutSyntax.LKStarUnitImageRaw

namespace PWS.LKStar.Units.Image

open PWS.LKStar.Units.Perm (Val andVal)
open PWS.LKStar.Units.Formula Graph
open Ports (flip)

variable {ι : Type} {name : ι → Option ℕ} {A B : Formula}
  {l m k : List (Val ι)} {a b v : Val ι} {x y : Token ι}

/-- The roots left after opening all disjunctions and splitting expansions. -/
def Literal (v : Val ι) : Prop := (∃ n s i, v = atom n s i) ∨ ∃ i, v = truth i
def Tensor (v : Val ι) : Prop := ∃ a b, v = andVal a b
def Frontier (l : List (Val ι)) := ∀ v ∈ l, Literal v ∨ Tensor v

def tensors (l : List (Val ι)) := {v ∈ l | Tensor v}

/-- Choose the two child trees of each tensor. Its other values are irrelevant. -/
noncomputable def kid (v : Val ι) (s : Bool) : Val ι := by
  classical
  exact if h : Tensor v then if s then h.choose_spec.choose else h.choose else v

lemma kids (h : Tensor v) : v = andVal (kid v false) (kid v true) := by
  simp only [kid,h,↓reduceDIte,Bool.false_eq_true,↓reduceIte]
  exact h.choose_spec.choose_spec

open Ports (Port ends)
abbrev Wing (ι : Type) := Port (Val ι)

noncomputable def wing (p : Wing ι) : Multiset (Token ι) := (kid p.1 p.2).toks

variable {p q : Wing ι}

lemma kid_toks (h : Tensor v) : v.toks = (kid v false).toks + (kid v true).toks :=
  (congrArg Perm.Val.toks (kids h)).trans (toks_and ..)

lemma wing_mem (hp : p ∈ ends (tensors l)) (m : x ∈ wing p) : x ∈ p.1.toks := by
  rw [kid_toks hp.2]
  rcases p with ⟨v,_|_⟩
  · exact Multiset.mem_add.mpr (.inl m)
  · exact Multiset.mem_add.mpr (.inr m)

lemma Raw.wing_unique (h : Raw name l) (hp : p ∈ ends (tensors l)) (hq : q ∈ ends (tensors l))
    (m : x ∈ wing p) (n : x ∈ wing q) : p = q := by
  have d := h.unique hp.1 hq.1 (wing_mem hp m) (wing_mem hq n)
  rcases p with ⟨v,s⟩
  rcases q with ⟨w,t⟩
  change v = w at d
  subst w
  have nd := h.nd hp.1
  change v.toks.Nodup at nd
  rw [kid_toks hp.2] at nd
  cases s <;> cases t
  · rfl
  · exact (disj_add nd m n).elim
  · exact (disj_add nd n m).elim
  · rfl

lemma wing_link (hp : p ∈ ends (tensors l)) (m : x ∈ wing p)
    (n : y ∈ wing (flip p)) : Link l x y := by
  refine ⟨p.1,hp.1,?_⟩
  have eq := (congrArg graph (kids hp.2)).trans (graph_and ..)
  rw [eq]
  rcases p with ⟨v,_|_⟩
  · exact .inl (across m n)
  · exact .inr (across n m)

/-- An undirected link between ports, witnessed by the two ends of a wire. -/
def WireLink (p q : Wing ι) : Prop := ∃ x ∈ wing p, flip x ∈ wing q

lemma wireLink_symm : ∀ ⦃p q : Wing ι⦄, WireLink p q → WireLink q p := by
  rintro p q ⟨x,a,b⟩
  exact ⟨flip x,b,by simpa⟩

/-- Choose one token at every participating port, using a single wire
for both directions of each matched link. -/
lemma choose_wires {S : Set (Val ι)} (ne : S.Nonempty)
    (m : Ports.Matched WireLink (ends S)) :
    ∃ u : Wing ι → Token ι, (∀ p ∈ ends S, u p ∈ wing p) ∧
      ∀ p ∈ ends S, ∃ q ∈ ends S, flip (u p) = u q := by
  classical
  obtain ⟨f,h⟩ := m
  obtain ⟨v,hv⟩ := ne
  obtain ⟨x,_,_⟩ := (h (v,false) hv).2.2.2
  let _ : Nonempty (Token ι) := ⟨x⟩
  have choices (p) (hp : p ∈ ends S) : ∃ t ∈ wing p, flip t ∈ wing (f p) := (h p hp).2.2.2
  choose! a ha hb using choices
  let pick : Wing ι → Wing ι := fun p => Classical.choose
    (show ({p,f p} : Set (Wing ι)).Nonempty from ⟨p,Or.inl rfl⟩)
  have pick_mem (p) : pick p = p ∨ pick p = f p := Classical.choose_spec
    (show ({p,f p} : Set (Wing ι)).Nonempty from ⟨p,Or.inl rfl⟩)
  have same (p) (hp : p ∈ ends S) : pick (f p) = pick p := by
    let leader (s : Set (Wing ι)) (d : s.Nonempty) := Classical.choose d
    have eq : ({f p,f (f p)} : Set (Wing ι)) = {p,f p} := by
      rw [(h p hp).2.1]
      ext z
      simp [or_comm]
    have k {U V} (d : U = V) (a : Set.Nonempty U) (b : Set.Nonempty V) :
        leader U a = leader V b := by subst V; rfl
    exact k eq ⟨f p,Or.inl rfl⟩ ⟨p,Or.inl rfl⟩
  let u := fun p => if pick p = p then a p else flip (a (f p))
  refine ⟨u,?_,?_⟩
  · intro p hp
    dsimp [u]
    split
    · exact ha p hp
    · have v := hb _ (h p hp).1
      rwa [(h p hp).2.1] at v
  · intro p hp
    obtain ⟨d,e,n,_⟩ := h p hp
    refine ⟨f p,d,?_⟩
    rcases pick_mem p with r|r
    · simp [u,same p hp,r,n.symm,e]
    · simp [u,same p hp,r,n]

/-- A second matching would give an induced matching in the sense of
Hughes, on the union of the chosen colour classes. -/
lemma Raw.free (h : Raw name l) : Ports.Free (tensors l) WireLink := by
  intro S d ne matchS
  obtain ⟨u,m,z⟩ := choose_wires ne matchS
  have ds {p : Wing ι} (a : p ∈ ends S) : p ∈ ends (tensors l) := d a
  let U := u '' ends S
  have un : U.Nonempty := by
    obtain ⟨v,hv⟩ := ne
    exact ⟨_,(v,false),hv,rfl⟩
  apply h.nice U un
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,e⟩ := z p hp
    exact ⟨q,hq,e.symm⟩
  · rintro _ ⟨p,hp,rfl⟩
    have a := m p hp
    have b := m (flip p) hp
    refine ⟨u (flip p),⟨⟨flip p,hp,rfl⟩,wing_link (ds hp) a b⟩,?_⟩
    rintro _ ⟨⟨q,hq,rfl⟩,e⟩
    have k := h.local_link (ds hq).1 (ds hp).1
      (wing_mem (ds hq) (m q hq)) (wing_mem (ds hp) a)
      (show Link l (u q) (u p) by
        obtain ⟨v,mv,r⟩ := e
        exact ⟨v,mv,r.symm⟩)
    rcases Ports.same_pair q p k with r|r
    · subst q
      exact (h.proper e rfl).elim
    · rw [r]

theorem Raw.split_ports (h : Raw name l) (ne : (tensors l).Nonempty) :
    Ports.Split (tensors l) WireLink :=
  Ports.matching_split (l.finite_toSet.subset (fun _ m => m.1)) ne wireLink_symm h.free

lemma partition {P : Token ι → Prop}
    (h : ∀ v ∈ l, (∀ u ∈ v.toks, P u) ∨ (∀ u ∈ v.toks, ¬ P u)) :
    ∃ r s, l.Perm (r ++ s) ∧ (∀ x ∈ bag r, P x) ∧ (∀ x ∈ bag s, ¬ P x) := by
  induction l with
  | nil => exact ⟨[],[],.nil,by simp⟩
  | cons v l ih =>
    obtain ⟨r,s,e,c,d⟩ := ih (fun w hw => h w (by simp [hw]))
    rcases h v (by simp) with a|a
    · exact ⟨v :: r,s,e.cons _,fun u m => (Multiset.mem_add.mp m).elim (a u) (c u),d⟩
    · exact ⟨r,v :: s,(e.cons _).trans List.perm_middle.symm,c,
        fun u m => (Multiset.mem_add.mp m).elim (a u) (d u)⟩

lemma paired_parts {P : Token ι → Prop} (h : Paired name k)
    (d : bag k = bag l + bag m) (f : ∀ x, P (flip x) ↔ P x)
    (a : ∀ x ∈ bag l, P x) (b : ∀ x ∈ bag m, ¬ P x) : Paired name l ∧ Paired name m := by
  unfold Paired at h
  rw [d] at h
  constructor
  · intro u m live
    have r := Multiset.mem_add.mp (h u (Multiset.mem_add.mpr (.inl m)) live)
    exact r.resolve_right (fun n => b _ n ((f u).mpr (a u m)))
  · intro u m live
    have r := Multiset.mem_add.mp (h u (Multiset.mem_add.mpr (.inr m)) live)
    exact r.resolve_left (fun n => b _ m ((f u).mp (a _ n)))

lemma Literal.mono (h : Literal v) (P : Token ι → Prop) :
    (∀ u ∈ v.toks, P u) ∨ (∀ u ∈ v.toks, ¬ P u) := by
  rcases h with ⟨n,s,i,rfl⟩|⟨i,rfl⟩ <;> simp [Classical.em]

/-- After opening one conjunction, all other roots can be assigned
intact to one premise, and both premises are closed under colour mates. -/
theorem split_tensor (h : Raw name l) (f : Frontier l) (ne : (tensors l).Nonempty) :
    ∃ a b r s, l.Perm (andVal a b :: (r ++ s)) ∧ Raw name (a :: r) ∧ Raw name (b :: s) := by
  obtain ⟨v,hv,c,opp,mono,links⟩ := h.split_ports ne
  let P := fun x => ∃ p ∈ ends (tensors l), c p = c (v,false) ∧
    (x ∈ wing p ∨ flip x ∈ wing p)
  have inv (x) : P (flip x) ↔ P x := by simp only [P,Ports.flip_flip,or_comm]
  have checkPort {p : Wing ι} (hp : p ∈ ends (tensors l)) {x : Token ι} (m : x ∈ wing p) :
      P x ↔ c p = c (v,false) := by
    constructor
    · rintro ⟨q,hq,e,u|u⟩
      · exact (congrArg c (h.wing_unique hp hq m u)).trans e
      · exact (links p hp q hq ⟨x,m,u⟩).trans e
    · exact fun e => ⟨p,hp,e,.inl m⟩
  have mv : v ∈ l := hv.1
  obtain ⟨p,q,eq⟩ := List.append_of_mem mv
  have e : l.Perm (v :: (p ++ q)) := by rw [eq]; exact List.perm_middle
  have pair : (v :: (p ++ q)).Nodup := e.nodup_iff.mp h.nodup
  have sing (w : Val ι) (hw : w ∈ p ++ q) : (∀ u ∈ w.toks, P u) ∨ (∀ u ∈ w.toks, ¬ P u) := by
    have lw := e.mem_iff.mpr (List.mem_cons_of_mem v hw)
    rcases f w lw with j|j
    · exact j.mono P
    have nw : w ≠ v := fun z => (List.nodup_cons.mp pair).1 (z ▸ hw)
    have tw : w ∈ tensors l := ⟨lw,j⟩
    have all (x) (mx : x ∈ w.toks) : P x ↔ c (w,false) = c (v,false) := by
      rw [kid_toks j] at mx
      rcases Multiset.mem_add.mp mx with t|t
      · exact checkPort (p := (w,false)) tw t
      · rw [mono w tw nw]
        exact checkPort (p := (w,true)) tw t
    by_cases k : c (w,false) = c (v,false)
    · exact .inl (fun x m => (all x m).mpr k)
    · exact .inr (fun x m t => k ((all x m).mp t))
  obtain ⟨r,s,pm,pr,ps⟩ := partition sing
  have fin : l.Perm (andVal (kid v false) (kid v true) :: (r ++ s)) :=
    (e.trans (pm.cons v)).trans (by rw [← kids hv.2])
  have d := h.perm fin
  have dd : bag (andVal (kid v false) (kid v true) :: (r ++ s)) =
      bag (kid v false :: r) + bag (kid v true :: s) := by
    simp only [bag_cons,bag_append,toks_and]
    ac_rfl
  have pa := paired_parts d.paired dd inv
    (fun x m => (Multiset.mem_add.mp m).elim
      (fun m => (checkPort (p := (v,false)) hv m).mpr rfl) (pr x))
    (fun x m => (Multiset.mem_add.mp m).elim
      (fun m z => opp ((checkPort (p := (v,true)) hv m).mp z).symm) (ps x))
  exact ⟨_,_,r,s,fin,d.cut pa.1 pa.2⟩

end PWS.LKStar.Units.Image
