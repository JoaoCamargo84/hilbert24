import ProofsWithoutSyntax.LKStarG11CutLevels
import ProofsWithoutSyntax.LKStarG11CutLists

/-!
# Late collection when only two literals remain

If the conclusion of a cut consists of two dual literals, then no two ends of a result are
adjacent and all links lift. So a result is given by its number of links. The numbers do not
depend on the edges between the links, and they are computed without them. This settles the
cuts whose runs reach 240 links.
-/

noncomputable section

namespace PWS.LKStar.Hughes

open PWS.LKStar.Formula
open Perm (Addr ASeq PT)
open Image (Annals)
open Linking

namespace Eval

/-- The tables at the end of all runs without collection. `none` marks runs that are longer. -/
def blankEnds (F : ℕ → Formula) (n : ℕ) : List ℕ → Tab → List (Option Tab) :=
  Nat.rec (fun _ _ => [none]) (fun _ r K T => List.casesOn K [some T] fun _ _ =>
    spread (next F K T) fun p => r p.1 p.2) n

variable {F : ℕ → Formula} {S t : State} {K : List ℕ} {T T' : Tab} {G : Ctx}

lemma ends_complete (r : Relation.ReflTransGen Reduce S t) (e : t.cuts = ∅) (h : On F K T S)
    (n : ℕ) : ∃ R ∈ blankEnds F n K T, R = none ∨ ∃ T', R = some T' ∧ On F [] T' t := by
  induction r using Relation.ReflTransGen.head_induction_on generalizing K T n with
  | refl =>
    cases n with
    | zero => exact ⟨none,List.mem_singleton_self _,.inl rfl⟩
    | succ n =>
      obtain rfl := h.nil e
      exact ⟨_,List.mem_singleton_self _,.inr ⟨T,rfl,h⟩⟩
  | head st _ ih =>
    cases n with
    | zero => exact ⟨none,List.mem_singleton_self _,.inl rfl⟩
    | succ n =>
      obtain ⟨p,m,o⟩ := h.step st
      obtain ⟨R,k,q⟩ := ih o n
      refine ⟨R,?_,q⟩
      cases K with
      | nil => cases m
      | cons c K =>
        change R ∈ spread (next F (c :: K) T) fun p => blankEnds F n p.1 p.2
        rw [spread_eq]
        exact List.mem_flatMap.mpr ⟨p,m,k⟩

lemma ends_sound {n : ℕ} (h : On F K T S) (m : some T' ∈ blankEnds F n K T) :
    ∃ t, Relation.ReflTransGen Reduce S t ∧ On F [] T' t := by
  induction n generalizing K T S with
  | zero => cases List.mem_singleton.mp m
  | succ n ih =>
    cases K with
    | nil =>
      cases List.mem_singleton.mp m
      exact ⟨S,.refl,h⟩
    | cons c K =>
      change some T' ∈ spread (next F (c :: K) T) fun p => blankEnds F n p.1 p.2 at m
      rw [spread_eq] at m
      obtain ⟨p,k,m⟩ := List.mem_flatMap.mp m
      obtain ⟨S',r,o⟩ := h.back k
      obtain ⟨t,r',o⟩ := ih o m
      exact ⟨t,.head r r',o⟩

/-- n links between two literal roots, without edges. -/
def blank (p q n : ℕ) : Tab := Nat.rec [] (fun _ r => (⟨p,[],0⟩,⟨q,[],0⟩) :: r) n

lemma blank_eq (p q n : ℕ) : blank p q n = List.replicate n (⟨p,[],0⟩,⟨q,[],0⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (_ :: ·) ih).trans List.replicate_succ.symm

/-- The conclusion has the literal x at p and its dual at q. -/
def Dual (G : Ctx) (p q : ℕ) : Prop := ∀ z F, seqOf G z = some F →
  (z = dec p ∧ ∃ x, F = lit x false) ∨ z = dec q ∧ ∃ x, F = lit x true

def dually (G : Ctx) (p q : ℕ) : Bool := every (fun r => match r.2 with
  | .lit _ false => Nat.beq r.1 p
  | .lit _ true => Nat.beq r.1 q
  | _ => false) G

lemma dually_spec {p q : ℕ} (h : dually G p q = true) : Dual G p q := by
  intro z F e
  replace e : find (code z) G = some F := e
  unfold dually at h
  rw [every_eq] at h
  induction G with
  | nil => cases e
  | cons r G ih =>
    rw [find_cons] at e
    split_ifs at e with c
    · obtain ⟨c',B⟩ := r
      obtain rfl := Option.some.inj e
      have := h _ (List.mem_cons_self ..)
      have c : c' = code z := c
      subst c
      cases B with
      | conj => cases this
      | disj => cases this
      | lit x s =>
        cases s
        · exact .inl ⟨by rw [← beq_iff.mp this,dec_code],x,rfl⟩
        · exact .inr ⟨by rw [← beq_iff.mp this,dec_code],x,rfl⟩
    · exact ih (fun r m => h r (List.mem_cons_of_mem _ m)) e

section Dual

variable {p q : ℕ} {X : Linking (seqOf G)}

lemma Dual.still (h : Dual G p q) {l m : Loc} : ¬ (raw (seqOf G)).Adj l m := by
  rintro ⟨_,F,e,c⟩
  rcases h _ _ e with ⟨_,x,rfl⟩|⟨_,x,rfl⟩ <;> exact c.elim

lemma Dual.lifts (h : Dual G p q) (K : Set X.ι) : X.Lifts K := fun _ _ _ a => (h.still a).elim

lemma Dual.loc (h : Dual G p q) (u : Token X.ι) :
    X.loc u = (dec (cond u.2 q p),[]) := by
  obtain ⟨k,s⟩ := u
  obtain ⟨F,e,t⟩ := X.leaf (k,s)
  generalize X.loc (k,s) = l at e t
  obtain ⟨z,r⟩ := l
  rcases h _ _ e with ⟨rfl,x,rfl⟩|⟨rfl,x,rfl⟩ <;> cases r <;> cases s <;> first
    | rfl
    | exact t.elim
    | (simp [Spot,Graph.litLabel] at t)

lemma blank_loc (n : ℕ) (u : Token (Fin (blank p q n).length)) :
    (blank p q n).table.loc u = (dec (cond u.2 q p),[]) := by
  have m : (blank p q n)[u.1] ∈ blank p q n := List.getElem_mem _
  rw [show ∀ x, x ∈ blank p q n ↔ x ∈ List.replicate n (End.mk p [] 0,End.mk q [] 0) from
    fun _ => by rw [blank_eq]] at m
  have m := (List.mem_replicate.mp m).2
  change (pick (blank p q n)[u.1] u.2).loc = _
  rw [m]
  cases u.2 <;> rfl

lemma blank_adj (n : ℕ) (u v : Token (Fin (blank p q n).length)) :
    (blank p q n).table.adj u v = false := by
  have m : (blank p q n)[u.1] ∈ blank p q n := List.getElem_mem _
  rw [show ∀ x, x ∈ blank p q n ↔ x ∈ List.replicate n (End.mk p [] 0,End.mk q [] 0) from
    fun _ => by rw [blank_eq]] at m
  have m := (List.mem_replicate.mp m).2
  change bit (pick (blank p q n)[u.1] u.2).near _ = false
  rw [m]
  cases u.2 <;> exact bit_none _

/-- Over two dual literals the number of links is all there is. -/
theorem Dual.shows (h : Dual G p q) (s : X.Shows T.table) :
    X.Shows (blank p q T.length).table := by
  obtain ⟨e,_,_⟩ := s
  have len : (blank p q T.length).length = T.length := by rw [blank_eq]; simp
  refine ⟨(finCongr len).trans e,fun u v => ?_,fun u => ?_⟩
  · rw [blank_adj]
    exact iff_of_false (fun a => h.still (X.hom a)) (by simp)
  · rw [blank_loc]
    exact h.loc _

end Dual

/-- The lengths of the tables, if there is one for every run. -/
def lengths (L : List (Option Tab)) : Option (List ℕ) :=
  List.rec (some []) (fun R _ r => Option.rec none (fun T => Option.rec none
    (fun l => some (cond (someOf (Nat.beq (size T)) l) l (size T :: l))) r) R) L

lemma lengths_spec {L : List (Option Tab)} {l : List ℕ} (h : lengths L = some l) :
    none ∉ L ∧ ∀ n, n ∈ l ↔ ∃ T, some T ∈ L ∧ T.length = n := by
  induction L generalizing l with
  | nil => cases h; simp
  | cons R L ih =>
    cases R with
    | none => cases h
    | some T =>
      have h : Option.rec (motive:=fun _ => Option (List ℕ)) none
        (fun l => some (cond (someOf (Nat.beq (size T)) l) l (size T :: l))) (lengths L) =
          some l := h
      cases e : lengths L with
      | none => rw [e] at h; cases h
      | some m =>
        rw [e] at h
        have h := Option.some.inj h
        obtain ⟨a,b⟩ := ih e
        have step : ∀ n, n ∈ l ↔ T.length = n ∨ n ∈ m := by
          intro n
          rw [size_eq] at h
          cases c : someOf (Nat.beq T.length) m <;> rw [c] at h
          · rw [← h]
            change n ∈ T.length :: m ↔ _
            rw [List.mem_cons,eq_comm]
          · rw [← h]
            change n ∈ m ↔ _
            obtain ⟨k,i,j⟩ := (someOf_eq _ _).mp c
            exact ⟨.inr,fun x => x.elim (fun x => x ▸ (beq_iff.mp j) ▸ i) id⟩
        refine ⟨by simpa using a,fun n => ?_⟩
        rw [step,b]
        constructor
        · rintro (r|⟨U,u,r⟩)
          · exact ⟨T,List.mem_cons_self ..,r⟩
          · exact ⟨U,List.mem_cons_of_mem _ u,r⟩
        · rintro ⟨U,u,r⟩
          rcases List.mem_cons.mp u with u|u
          · cases u; exact .inl r
          · exact .inr ⟨U,u,r⟩

/-- The results of late collection over two dual literals p and q. -/
def facing (p q : ℕ) (k : Trial) : Option (List (ℕ × ℕ)) :=
  Option.rec none (fun s => cond (dually (remain 1 2 s.1 s.2) p q)
    (Option.rec none (fun l => survey (remain 1 2 s.1 s.2) (each (blank p q) l))
      (lengths (blankEnds (scheme k.A (remain 1 2 s.1 s.2)) 8 [128]
        (join 128 1 2 (table k.x) (table k.y))))) none) (setting k)

lemma facing_spec {p q : ℕ} {k : Trial} {l : List (ℕ × ℕ)} (h : facing p q k = some l) :
    ∃ s m, setting k = some s ∧ Dual (remain 1 2 s.1 s.2) p q ∧
      lengths (blankEnds (scheme k.A (remain 1 2 s.1 s.2)) 8 [128]
        (join 128 1 2 (table k.x) (table k.y))) = some m ∧
          survey (remain 1 2 s.1 s.2) (each (blank p q) m) = some l := by
  unfold facing at h
  cases a : setting k with
  | none => rw [a] at h; cases h
  | some s =>
    rw [a] at h
    have h : cond (dually (remain 1 2 s.1 s.2) p q)
      (Option.rec (motive:=fun _ => Option (List (ℕ × ℕ))) none
        (fun l => survey (remain 1 2 s.1 s.2) (each (blank p q) l))
        (lengths (blankEnds (scheme k.A (remain 1 2 s.1 s.2)) 8 [128]
          (join 128 1 2 (table k.x) (table k.y))))) none = some l := h
    cases d : dually (remain 1 2 s.1 s.2) p q with
    | false => rw [d] at h; cases h
    | true =>
      rw [d] at h
      cases b : lengths (blankEnds (scheme k.A (remain 1 2 s.1 s.2)) 8 [128]
          (join 128 1 2 (table k.x) (table k.y))) with
      | none => rw [b] at h; cases h
      | some m => rw [b] at h; exact ⟨s,m,rfl,dually_spec d,b,h⟩

theorem Scene.late_bare {G H : Ctx} {Γ Δ Ω : ASeq} {i j : Addr} {A : Formula} {x y : PT}
    {f : Compound.Frame Γ Δ Ω i j A} {P : Annals Γ} {Q : Annals Δ} {l : List (ℕ × ℕ)}
    {p q : ℕ} {m : List ℕ} (s : Scene G H f) (hp : (ofAnnals P).Shows (table x).table)
    (hq : (ofAnnals Q).Shows (table y).table) (d : Dual (remain 1 2 G H) p q)
    (e : lengths (blankEnds (scheme A (remain 1 2 G H)) 8 [128]
      (join 128 1 2 (table x) (table y))) = some m)
    (h : survey (remain 1 2 G H) (each (blank p q) m) = some l) :
    Lists (EliminateLate f P Q) l := by
  have inc := s.incomp
  obtain ⟨_,_,a,b,_,c,fo⟩ := s.parts
  obtain ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,_⟩ := s
  have clear := flat_clear (n:=7) a b
  have o := start_on f clear hp hq (cuts_spec c) (forms_spec fo)
  obtain ⟨no,len⟩ := lengths_spec e
  refine survey_spec inc h (fun i => (eliminateLate_congr (Image.iso_refl _)
    (Image.iso_refl _) i).mp) (fun Z z => ?_) fun R r => ?_
  · obtain ⟨t,r,m',i⟩ := (eliminateLate_iff clear).mp z
    obtain ⟨R,n,k⟩ := ends_complete r m' o 8
    obtain ⟨T,rfl,o'⟩ := k.resolve_left (by rintro rfl; exact no n)
    have rest := (Run.sound (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r)
      (start_ok clear) (start_lax clear P Q)).2.1.trans (start_rest clear)
    rw [State.rest_empty m'] at rest
    obtain ⟨Γ',cuts,X⟩ := t
    have rest : Γ' = _ := rest
    subst rest
    have i' := (core_self (d.lifts _)).symm.trans i
    refine ⟨blank p q T.length,?_,.inr (d.shows ?_)⟩
    · rw [each_eq]
      exact List.mem_map_of_mem ((len _).mpr ⟨T,n,rfl⟩)
    · exact o'.table.iso i'
  · rw [each_eq] at r
    obtain ⟨n,q',rfl⟩ := List.mem_map.mp r
    obtain ⟨T,u,rfl⟩ := (len n).mp q'
    obtain ⟨t,r,k⟩ := ends_sound o u
    obtain ⟨_,rest,l'⟩ := Run.sound
      (Relation.ReflTransGen.mono (p:=Step) (fun _ _ => Or.inl) _ _ r) (start_ok clear)
        (start_lax clear P Q)
    replace rest := rest.trans (start_rest clear)
    rw [State.rest_empty k.none] at rest
    obtain ⟨Γ',cuts,X⟩ := t
    have rest : Γ' = _ := rest
    subst rest
    have i := (ofAnnals_result X l').symm
    have i' := (core_self (d.lifts _)).symm.trans i
    exact .inr ⟨X.result l',(eliminateLate_iff clear).mpr ⟨_,r,k.none,i⟩,
      (d.shows k.table).iso i'⟩

end Eval

theorem Trial.late_facing {k : Trial} {l : List (ℕ × ℕ)} {p q : ℕ}
    (h : Eval.facing p q k = some l) : ∃ c : k.Cut, Lists (Late c) l := by
  obtain ⟨s,m,i,d,e,h⟩ := Eval.facing_spec h
  obtain ⟨c,s,bx,by_⟩ := Eval.setting_spec (G:=s.1) (H:=s.2) i
  exact ⟨c,s.late_bare (Eval.strong_shows c.left bx) (Eval.strong_shows c.right by_) d e h⟩

/-- One cut whose results are listed by `facing`. -/
lemma late_one {L : List Trial} {p q i : ℕ} {l : List (ℕ × ℕ)}
    (h : (L[i]?).bind (Eval.facing p q) = some l) : Classes (fun _ c => Trial.Late c)
      ((L.drop i).take 1) l.length (l.countP fun x => 0 < x.2) := by
  cases e : L[i]? with
  | none => rw [e] at h; cases h
  | some k =>
    rw [e] at h
    have q : (L.drop i).take 1 = [k] := by
      rw [List.take_one,List.head?_drop,e]; rfl
    rw [q]
    exact ⟨[l],.cons (Trial.late_facing h) .nil,by simp,by simp⟩

lemma Classes.pieces {Rel : ∀ k : Trial, k.Cut → Annals k.rest → Prop} {L : List Trial}
    {i j n m n' m' : ℕ} (h : Classes Rel (L.take i) n m)
    (k : Classes Rel ((L.drop i).take j) n' m') :
    Classes Rel (L.take (i + j)) (n + n') (m + m') := by
  rw [List.take_add]; exact h.append k

end PWS.LKStar.Hughes
