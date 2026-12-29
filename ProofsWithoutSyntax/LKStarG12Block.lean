import ProofsWithoutSyntax.LKStarG12ResolvedLiteral

/-!
# Necessary conditions for a literal to lose a resolved witness

Use a tag marking exactly the complement of the chosen early image.
Every bypass must lie wholly inside that image. In addition, the host
projection contains no extra host, and at least one bypass exists.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.G12.Outer

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

variable {Γ Δ : ASeq} {U V : Linking Γ} {W : Linking Δ} {P : Addr → Prop}
  {p : V.ι → Bool} {A B : Formula} {c : Addr} {x : ℕ} {s b : Bool}

/-- The false tags are precisely the embedded early couples. -/
def ExactTag (U : Linking Γ) (V : Linking Δ) (p : V.ι → Bool) : Prop :=
  ∃ e : U.ι → V.ι, (∀ i, p i = false ↔ i ∈ Set.range e) ∧ Function.Injective e ∧
    (∀ u v, U.C.Adj u v ↔ V.C.Adj (e u.1,u.2) (e v.1,v.2)) ∧
      ∀ u, V.loc (e u.1,u.2) = U.loc u

lemma ExactTag.tagged (a : ExactTag U V p) : Tagged U V p false := by
  obtain ⟨e,h,k⟩ := a
  exact ⟨e,fun i => (h _).mpr ⟨i,rfl⟩,k⟩

lemma Ahead.exactTag (a : Ahead P U V) : ∃ p, ExactTag U V p ∧ Extra P V p := by
  obtain ⟨p,⟨e,t,i,g,l⟩,M,k,j,m,r⟩ := a
  have n : j ∉ Set.range e := by
    rintro ⟨v,rfl⟩
    exact Bool.false_ne_true ((t v).symm.trans r)
  exact ⟨fun i => decide (i ∉ Set.range e),⟨e,by simp,i,g,l⟩,_,k,j,m,decide_eq_true n⟩

def Avoiding (P : Addr → Prop) (V : Linking Γ) (p : V.ι → Bool) (c : Addr) : Prop :=
  ∃ M, Resolved P V M ∧ ¬ V.Reaches M c ∧ ∃ i ∈ M, p i = true

lemma Avoiding.project (h : Γ c = some (conj A B)) (n : ¬ P c) (b : Bool)
    (a : Avoiding P V p c) : Avoiding P (V.project h b) (fun i => p i.val) c := by
  obtain ⟨M,g,d,i,m,t⟩ := a
  have sub : M ⊆ V.avoids c (!b) := fun v k s r => d ⟨(v,s),k,r.1⟩
  refine ⟨_,g.project h n (b:=b) sub,?_,⟨i,sub m⟩,⟨i,m,rfl⟩,t⟩
  rintro ⟨⟨j,r⟩,⟨_,k,rfl⟩,e⟩
  exact d ⟨(j.val,r),k,(strip_root _ _).symm.trans e⟩

theorem literal_avoid (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (n : ¬ P c) (b : Bool) (a : Tagged U V p false) (w : Avoiding P V p c) :
    Ahead P (U.literal h b) (V.literal h b) := by
  obtain ⟨M,r,m,t⟩ := w.project h n b
  cases b
  · exact ⟨_,(a.project h false).insert_with (· || ·) rfl (a.project h true) facing_first,
      base_extra (Y:=V.project h true) (q:=fun i => p i.val) facing_first update_same r m t⟩
  · exact ⟨_,(a.project h true).insert_with (· || ·) rfl (a.project h false) facing_second,
      base_extra (Y:=V.project h false) (q:=fun i => p i.val) facing_second update_same r m t⟩

/-- A potential failure starts at a literal with a bypass but no
extra bypass, and every actual host in the projection is early. -/
structure Block (P : Addr → Prop) (U V : Linking Γ) (p : V.ι → Bool)
    (c : Addr) (b : Bool) : Prop where
  image : ExactTag U V p
  extra : Extra P V p
  bypass : Bypass P V c
  confined : ¬ Avoiding P V p c
  live : ¬ MarkedHost V p c b

theorem block_of_loss (h : Γ c = some (conj (lit x s) (lit x (!s))))
    (n : ¬ P c) (b : Bool) (a : Ahead P U V) (l : V.Lax)
    (loss : ¬ Ahead P (U.literal h b).core (V.literal h b)) :
    ∃ p, Block P U V p c b := by
  obtain ⟨p,t,w⟩ := a.exactTag
  have e : ¬ (Bypass P V c → MarkedHost V p c b) :=
    fun g => loss ((literal_marked h n b t.tagged w l g).keep _)
  obtain ⟨m,k⟩ := not_imp.mp e
  exact ⟨p,t,w,m,fun g => loss ((literal_avoid h n b t.tagged g).keep _),k⟩

lemma Block.hosts (a : Block P U V p c b) {u : Token V.ι} (m : Under c b (V.loc u))
    (t : u.1 ∈ V.avoids c (!b)) : p u.1 = false :=
  Bool.eq_false_iff.mpr fun r => a.live ⟨u,r,m,t⟩

lemma Block.used (a : Block P U V p c b) (h : Γ c = some (conj A B)) (n : ¬ P c) :
    ∃ q, ∃ u, ((V.project h q).loc u).1 = c := by
  obtain ⟨M,w,i,m,k⟩ := a.extra
  have touch : V.Reaches M c := by_contra fun z => a.confined ⟨M,w,z,i,m,k⟩
  obtain ⟨u,t,d⟩ := touch
  rcases w.side h n with e|e
  · exact ⟨false,(⟨u.1,e t⟩,u.2),(strip_root _ _).trans d⟩
  · exact ⟨true,(⟨u.1,e t⟩,u.2),(strip_root _ _).trans d⟩

end PWS.LKStar.G12.Outer
