import ProofsWithoutSyntax.LKStarG13SidePlan

/-!
# F1 · A side move of the traversed premise, with units

`Reverse T` lists what a relation from one slot to a block needs, one field for each kind of rule.
`traverse` pushes the block to the leaves of the traversed premise. `Gather T` is the easy direction,
where a rule is added below the traversed premise.
-/

noncomputable section
open scoped Classical

namespace PWS.LKStar.Units.Structural.Compound.Side

set_option linter.concreteInstances false
attribute [local instance] wide

open PWS.LKStar.Units.Formula Graph
open PWS.LKStar.Units.Structural.Wide hiding move place
open PWS.LKStar.Units.Structural.Perm (Addr ASeq Val NetAt)
open Cell

variable {T : Rows → Rows → Prop} {σ τ δ : Plan} {l l' m m' d e p q k f r xs ys zs : Rows}
  {x y z u v : Slot} {R : Cut} {A B : Formula} {w w' t t' : Marks} {s : Piece}

/-! ## Routes -/

lemma route_refl (h : ctx l = ctx (stay w)) : Route w w l l := by
  obtain ⟨a,h,u,v⟩ := get_tickets h
  exact ⟨a,a,.refl _,h,u,u,v,v⟩

lemma route_app (h : Route w w' l l') (g : Route t t' m m') :
    Route (w ++ t) (w' ++ t') (l ++ m) (l' ++ m') := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨c,e,q,g,rfl,rfl,rfl,rfl⟩ := g
  exact ⟨a++c,b++e,p.append q,fun x h => (List.mem_append.mp h).elim (f x) (g x),
    by simp,by simp,by simp,by simp⟩

lemma ticket_unique {a b : List Ticket} (f : ∀ p ∈ a, Fits p) (g : ∀ p ∈ b, Fits p)
    (h : a.map Prod.fst = b.map Prod.fst) (k : a.filterMap Prod.snd = b.filterMap Prod.snd) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons => cases h
  | cons p a i =>
    cases b with
    | nil => cases h
    | cons q b =>
      obtain ⟨fp,f'⟩ := List.forall_mem_cons.mp f
      obtain ⟨fq,g'⟩ := List.forall_mem_cons.mp g
      obtain ⟨h₁,h'⟩ := List.cons.inj h
      clear f g h
      rcases p with ⟨p,_|c⟩ <;> rcases q with ⟨q,_|c'⟩ <;> obtain rfl : p = q := h₁
      · rw [i f' g' h' k]
      · cases (show p.2 = true from fp).symm.trans fq.1
      · cases (show p.2 = true from fq).symm.trans fp.1
      · obtain ⟨rfl,k'⟩ := List.cons.inj (show c :: _ = c' :: _ from k)
        rw [i f' g' h' k']

lemma route_trans {n : Rows} {o : Marks} (h : Route w t l m) (g : Route t o m n) : Route w o l n := by
  obtain ⟨a,b,p,f,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨c,e,q,g,h,rfl,k,rfl⟩ := g
  obtain rfl := ticket_unique g (fun x h => f x (p.mem_iff.mpr h)) h k
  exact ⟨a,e,p.trans q,f,rfl,rfl,rfl,rfl⟩

lemma route_comm (h : ctx l = ctx (stay w)) (g : ctx m = ctx (stay t)) :
    Route (w ++ t) (t ++ w) (l ++ m) (m ++ l) := by
  obtain ⟨a,ha,rfl,rfl⟩ := get_tickets h
  obtain ⟨b,hb,rfl,rfl⟩ := get_tickets g
  exact ⟨a++b,b++a,List.perm_append_comm,fun x k => (List.mem_append.mp k).elim (ha x) (hb x),
    by simp,by simp,by simp,by simp⟩

/-- Two neighbouring blocks at the front change places. -/
lemma route_front {w₁ w₂ : Marks} {l₁ l₂ : Rows} (h : ctx l₁ = ctx (stay w₁))
    (g : ctx l₂ = ctx (stay w₂)) (k : ctx l = ctx (stay w)) :
    Route (w₁ ++ (w₂ ++ w)) (w₂ ++ (w₁ ++ w)) (l₁ ++ (l₂ ++ l)) (l₂ ++ (l₁ ++ l)) := by
  simpa only [List.append_assoc] using route_app (route_comm h g) (route_refl k)

@[simp] lemma stay_quiet (l : Rows) : stay (quiet l) = l := by
  induction l with
  | nil => rfl
  | cons x l i => exact (stay_false ..).trans (congrArg _ i)

lemma quiet_app (l m : Rows) : quiet (l ++ m) = quiet l ++ quiet m := List.map_append

/-! ## Marked rows -/

inductive Mk (T : Rows → Rows → Prop) : Plan → Marks → Marks → Prop
  | nil : Mk T [] [] []
  | mark {x : Slot} {σ : Plan} {w w' : Marks} : Mk T σ w w' → Mk T σ ((x,true)::w) ((x,true)::w')
  | un {x : Slot} {s : Piece} {σ : Plan} {v : Rows} {w w' : Marks} : Pt T [s] [x] v → Mk T σ w w' →
      Mk T (s::σ) ((x,false)::w) (quiet v ++ w')

lemma Mk.types (h : Mk T σ w w') : ctx (stay w) = dom σ ∧ ctx (stay w') = cod σ := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | mark _ i => simpa only [stay_true] using i
  | un p _ i =>
    obtain ⟨a,b⟩ := p.types
    simp only [ctx_cons,dom_cons,dom_nil,cod_cons,cod_nil,List.append_nil] at a b
    constructor
    · rw [stay_false,ctx_cons,i.1,dom_cons,← a]; rfl
    · rw [stay_app,stay_quiet,ctx_app,i.2,b,cod_cons]

lemma Mk.app (h : Mk T σ w w') (g : Mk T τ t t') : Mk T (σ ++ τ) (w ++ t) (w' ++ t') := by
  induction h with
  | nil => exact g
  | mark _ i => exact .mark i
  | un p _ i => rw [List.append_assoc]; exact .un p i

lemma Mk.split (h : Mk T σ (w ++ t) w') : ∃ σ₁ σ₂ w₁ w₂, σ = σ₁ ++ σ₂ ∧ w' = w₁ ++ w₂ ∧
    Mk T σ₁ w w₁ ∧ Mk T σ₂ t w₂ := by
  induction w generalizing σ w' with
  | nil => exact ⟨[],σ,[],w',rfl,rfl,.nil,h⟩
  | cons x w i =>
    cases h with
    | mark h =>
      obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := i h
      exact ⟨_,_,_,_,rfl,rfl,.mark p,q⟩
    | un a h =>
      obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := i h
      exact ⟨_,_,_,_,rfl,(List.append_assoc ..).symm,.un a p,q⟩

lemma Pt.one_cons (h : Pt T (s::σ) (x::l) r) (a : [x.ty] = s.dom) :
    ∃ v l', r = v ++ l' ∧ Pt T [s] [x] v ∧ Pt T σ l l' :=
  Pt.cut (σ:=[s]) (l:=[x]) h (by simpa using a)

lemma Pt.dom (h : Pt T [s] [x] r) : [x.ty] = s.dom := by simpa using h.types.1

lemma perm_mk {a b : List Ticket} (h : a.Perm b) (f : ∀ p ∈ a, Fits p)
    (g : Mk T σ (b.map Prod.fst) t') : ∃ σ₀ w₀, Mk T σ₀ (a.map Prod.fst) w₀ ∧
      ∀ l₀, Pt T σ₀ (a.filterMap Prod.snd) l₀ →
        ∃ m', Pt T σ (b.filterMap Prod.snd) m' ∧ Route w₀ t' l₀ m' := by
  have one : ∀ (a : List Ticket) (S : Plan) (v : Marks), (∀ p ∈ a, Fits p) →
      Mk T S (a.map Prod.fst) v → ctx (a.filterMap Prod.snd) = PWS.LKStar.Units.Structural.Compound.Side.dom S :=
    fun a S v f g => (ticket_types f).trans g.types.1
  induction h generalizing σ t' with
  | nil =>
    cases g
    exact ⟨[],[],.nil,fun l h => by cases h; exact ⟨[],.nil,route_refl rfl⟩⟩
  | @cons p a b h i =>
    obtain ⟨fp,fa⟩ := List.forall_mem_cons.mp f
    obtain ⟨S,σ₁,v,t₁,rfl,rfl,g₁,g₂⟩ := Mk.split (w:=[p].map Prod.fst) g
    obtain ⟨σ₀,w₀,k,j⟩ := i fa g₂
    refine ⟨S++σ₀,v++w₀,Mk.app (w:=[p].map Prod.fst) g₁ k,fun l₀ h₀ => ?_⟩
    have e : (p::a).filterMap Prod.snd = [p].filterMap Prod.snd ++ a.filterMap Prod.snd := by
      rw [← List.filterMap_append]; rfl
    have e' : (p::b).filterMap Prod.snd = [p].filterMap Prod.snd ++ b.filterMap Prod.snd := by
      rw [← List.filterMap_append]; rfl
    rw [e] at h₀
    obtain ⟨r,l₁,rfl,h₁,h₂⟩ := h₀.cut (one [p] S v (by simpa using fp) g₁)
    obtain ⟨m',h₃,c⟩ := j _ h₂
    exact ⟨r++m',by rw [e']; exact h₁.app h₃,route_app (route_refl (h₁.types.2.trans g₁.types.2.symm)) c⟩
  | swap p q a =>
    obtain ⟨fp,fa⟩ := List.forall_mem_cons.mp f
    obtain ⟨fq,fa⟩ := List.forall_mem_cons.mp fa
    obtain ⟨S,σ₁,v,t₁,rfl,rfl,g₁,g₂⟩ := Mk.split (w:=[p].map Prod.fst) g
    obtain ⟨S',σ₂,v',t₂,rfl,rfl,g₂,g₃⟩ := Mk.split (w:=[q].map Prod.fst) g₂
    refine ⟨S'++(S++σ₂),v'++(v++t₂),Mk.app (w:=[q].map Prod.fst) g₂ (Mk.app (w:=[p].map Prod.fst) g₁ g₃),
      fun l₀ h₀ => ?_⟩
    have e : ∀ p q : Ticket, (q::p::a).filterMap Prod.snd = [q].filterMap Prod.snd ++
        ([p].filterMap Prod.snd ++ a.filterMap Prod.snd) := by
      intro p q; rw [← List.filterMap_append,← List.filterMap_append]; rfl
    rw [e] at h₀
    obtain ⟨r,l₁,rfl,h₁,h₂⟩ := h₀.cut (one [q] S' v' (by simpa using fp) g₂)
    obtain ⟨r',l₂,rfl,h₂,h₃⟩ := h₂.cut (one [p] S v (by simpa using fq) g₁)
    refine ⟨r'++(r++l₂),by rw [e]; exact h₂.app (h₁.app h₃),
      route_front (h₁.types.2.trans g₂.types.2.symm) (h₂.types.2.trans g₁.types.2.symm)
        (h₃.types.2.trans g₃.types.2.symm)⟩
  | trans h h' i j =>
    obtain ⟨σ₀,w₀,k,c⟩ := j (fun p m => f p (h.mem_iff.mpr m)) g
    obtain ⟨σ₁,w₁,k',c'⟩ := i f k
    refine ⟨σ₁,w₁,k',fun l₀ h₀ => ?_⟩
    obtain ⟨m₁,h₁,r₁⟩ := c' _ h₀
    obtain ⟨m₂,h₂,r₂⟩ := c _ h₁
    exact ⟨m₂,h₂,route_trans r₁ r₂⟩

/-! ## The inverse direction -/

/-- A point, a truth axiom, or a conjunction with one term. -/
def Prime (c : Slot) : Prop :=
  (∃ a b i, c = hit (atom a b i)) ∨ (∃ i, c = hit (truth i)) ∨ ∃ a b, c = hit (Perm.andVal a b)

abbrev Go (R : Cut) (A : Formula) (z : Slot) (f : Rows) := Sweep forest R A z f

structure Reverse (T : Rows → Rows → Prop) : Prop where
  one : ∀ {xs zs}, T xs zs → ∃ c, xs = [c]
  prime : ∀ {c c' zs}, Prime c → T [c] zs → c'.ty = c.ty → ∃ ls, T [c'] ls ∧ ctx ls = ctx zs ∧
    ∀ {R A z f w l d}, ctx l = ctx (stay w) → Go R A z f ((c,false)::w) (c'::l) d → Go R A z f (quiet zs ++ w) (ls ++ l) d
  gap : ∀ {B zs}, T [gap B] zs → ∀ {R A z f w l d}, Go R A z f w l d →
    Go R A z f (quiet zs ++ w) (zs ++ l) d
  par : ∀ {x y zs}, T [par x y] zs → ∃ s₁ s₂ xs ys, Pt T [s₁] [x] xs ∧ Pt T [s₂] [y] ys ∧
    ∀ {x' y' xs' ys'}, Pt T [s₁] [x'] xs' → Pt T [s₂] [y'] ys' →
      ∃ ls, T [Compound.par x' y'] ls ∧ ctx ls = ctx zs ∧ ∀ {R A z f w l d}, ctx l = ctx (stay w) →
        Go R A z f (quiet xs ++ (quiet ys ++ w)) (xs' ++ (ys' ++ l)) d →
        Go R A z f (quiet zs ++ w) (ls ++ l) d
  sum : ∀ {x y u zs}, AddCell x y u → T [u] zs → ∃ s₁ s₂ xs ys, Pt T [s₁] [x] xs ∧ Pt T [s₂] [y] ys ∧
    ∀ {x' y' u' xs' ys'}, AddCell x' y' u' → Pt T [s₁] [x'] xs' → Pt T [s₂] [y'] ys' →
      ∃ ls, T [u'] ls ∧ ctx ls = ctx zs ∧ ∀ {R A z f w l d}, ctx l = ctx (stay w) →
        Go R A z f (quiet xs ++ (quiet ys ++ w)) (xs' ++ (ys' ++ l)) d →
        Go R A z f (quiet zs ++ w) (ls ++ l) d

lemma Pt.cases_one (o : ∀ xs zs, T xs zs → ∃ c, xs = [c]) (h : Pt T [s] [x] r) :
    (s = .keep x.ty ∧ r = [x]) ∨ ∃ Δ, s = .block [x.ty] Δ ∧ ctx r = Δ ∧ T [x] r := by
  generalize e : [x] = q at h
  generalize e' : [s] = ρ at h
  cases h with
  | nil => cases e
  | keep a h =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e'
    cases h; exact .inl ⟨by rw [a],rfl⟩
  | block t a b h =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e'
    obtain ⟨c,rfl⟩ := o _ _ t
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    cases h
    rw [List.append_nil]
    exact .inr ⟨_,by rw [← a]; rfl,b,t⟩

lemma Pt.same_one {Γ : Seq} (h : Pt T (keeps Γ) l l') : l = l' :=
  Pt.same (Γ:=Γ) (Δ:=[]) (by simpa [keeps] using h)

lemma refl_of {Γ : Seq} (h : Γ = ctx l) : Pt T (keeps Γ) l l := h ▸ .refl l

lemma keep_one (x : Slot) : Pt T [.keep x.ty] [x] [x] := .keep rfl .nil

lemma block_one {Δ : Seq} (h : T [x] r) (e : ctx r = Δ) (g : x.ty = A) :
    Pt T [.block [A] Δ] [x] r := by
  have := Pt.block (Γ:=[A]) h (by simp [g]) e .nil
  simpa using this

section
variable (V : Reverse T)
include V

lemma Reverse.solid {c c' : Slot} {v : Rows} (hc : Prime c) (h : Pt T [s] [c] v) (e : c'.ty = c.ty) :
    ∃ ls, Pt T [s] [c'] ls ∧ ∀ {R A z f w l d}, ctx l = ctx (stay w) →
      Go R A z f ((c,false)::w) (c'::l) d → Go R A z f (quiet v ++ w) (ls ++ l) d := by
  rcases h.cases_one (fun _ _ => V.one) with ⟨rfl,rfl⟩|⟨Δ,rfl,rfl,t⟩
  · exact ⟨[c'],by rw [← e]; exact keep_one _,fun _ g => g⟩
  · obtain ⟨ls,t',e',g⟩ := V.prime hc t e
    exact ⟨ls,block_one t' e' e,g⟩

/-- **A move of the traversed premise passes.** -/
theorem traverse (L : Law T) (s₀ : Typed R) (P : Pass T R) (hz : z.ty = A.dual)
    (h : Sweep forest R A z f w l d) (g : Mk T σ w w') :
    ∃ l', Pt T σ l l' ∧ Sweep forest R A z f w' l' d := by
  induction h generalizing σ w' with
  | one i =>
    cases g with | un p g =>
    cases g
    obtain ⟨ls,q,g⟩ := V.solid (.inr (.inl ⟨_,rfl⟩)) p rfl
    have h₁ := g (l:=[]) rfl (.one i : Go R A z f _ _ _)
    exact ⟨ls,q,by simpa using h₁⟩
  | ax a i =>
    cases g with | @un _ s σ v _ _ p g =>
    cases g with | @un _ s' σ v' _ _ p' g =>
    cases g
    have h₀ : Go R A z f _ _ _ := .ax a i
    obtain ⟨ls,q,g⟩ := V.solid (.inl ⟨_,_,_,rfl⟩) p rfl
    obtain ⟨ls',q',g'⟩ := V.solid (.inl ⟨_,_,_,rfl⟩) p' rfl
    have h₁ := Sweep.perm (route_comm (l:=ls) (w:=quiet v) (m:=[hit (atom a true i)])
      (t:=[(hit (atom a true i),false)]) (by rw [stay_quiet,q.types.2,p.types.2]) rfl) (g rfl h₀)
    have h₂ := Sweep.perm (route_comm (l:=ls') (w:=quiet v') (m:=ls) (t:=quiet v)
      (by rw [stay_quiet,q'.types.2,p'.types.2])
      (by rw [stay_quiet,q.types.2,p.types.2])) (g' (by rw [stay_quiet,q.types.2,p.types.2]) h₁)
    exact ⟨ls++ls',q.app q',by simpa using h₂⟩
  | plugL i e =>
    cases g with | mark g =>
    cases g with | un p g =>
    cases g
    subst A
    have h₀ : Go R _ z f _ _ _ := .perm (route_comm (l:=[]) (m:=[z]) (w:=[(hit (atom _ false i),true)])
      (t:=[(hit (atom _ true i),false)]) rfl (congrArg (fun A => [A]) hz)) (.plugL i rfl)
    obtain ⟨ls,q,g⟩ := V.solid (.inl ⟨_,_,_,rfl⟩) p hz
    have h₁ := Sweep.perm (route_comm (l:=ls) (m:=[]) (by rw [stay_quiet,q.types.2,p.types.2]) rfl)
      (g (l:=[]) rfl h₀)
    exact ⟨ls,q,by rw [List.append_nil]; exact h₁⟩
  | plugR i e =>
    cases g with | un p g =>
    cases g with | mark g =>
    cases g
    subst A
    obtain ⟨ls,q,g⟩ := V.solid (.inl ⟨_,_,_,rfl⟩) p hz
    have h₁ := g (l:=[]) rfl (.plugR i rfl : Go R _ z f _ _ _)
    exact ⟨ls,q,by simpa using h₁⟩
  | perm r _ i =>
    obtain ⟨a,b,p,h,rfl,rfl,rfl,rfl⟩ := r
    obtain ⟨σ₀,w₀,g₀,k⟩ := perm_mk p h g
    obtain ⟨l₀,h₀,j⟩ := i g₀
    obtain ⟨m',h₁,r⟩ := k _ h₀
    exact ⟨m',h₁,.perm r j⟩
  | gap B _ i =>
    cases g with | un p g =>
    obtain ⟨l',h',j⟩ := i g
    rcases p.cases_one (fun _ _ => V.one) with ⟨rfl,rfl⟩|⟨Δ,rfl,rfl,t⟩
    · exact ⟨_,.keep rfl h',.gap B j⟩
    · exact ⟨_,.block t rfl rfl h',V.gap t j⟩
  | @par x y a b w l d j i =>
    have ty := (sweep_types s₀ hz j).1
    simp only [stay_false,ctx_cons,List.cons.injEq] at ty
    cases g with | @un _ s σ v _ w₁ p g =>
    have e : (Compound.par a b).ty = (Compound.par x y).ty := by rw [par_ty,par_ty,ty.1,ty.2.1]
    rcases p.cases_one (fun _ _ => V.one) with ⟨rfl,rfl⟩|⟨Δ,rfl,rfl,t⟩
    · obtain ⟨r,h',j⟩ := i (.un (keep_one x) (.un (keep_one y) g))
      rw [← ty.1] at h'
      obtain ⟨r,rfl,-,h'⟩ := h'.head
      rw [← ty.2.1] at h'
      obtain ⟨r,rfl,-,h'⟩ := h'.head
      exact ⟨_,.keep e h',.par j⟩
    · obtain ⟨s₁,s₂,xs,ys,hx,hy,k⟩ := V.par t
      obtain ⟨r,h',j⟩ := i (.un hx (.un hy g))
      obtain ⟨xs',r,rfl,hx',h'⟩ := h'.one_cons (by rw [ty.1]; exact hx.dom)
      obtain ⟨ys',r,rfl,hy',h'⟩ := h'.one_cons (by rw [ty.2.1]; exact hy.dom)
      obtain ⟨ls,t',e',k⟩ := k hx' hy'
      exact ⟨ls++r,(block_one t' e' e).app h',k (h'.types.2.trans g.types.2.symm) j⟩
  | @sum x y u a b c w l d e₁ e₂ j i =>
    have ty := (sweep_types s₀ hz j).1
    simp only [stay_false,ctx_cons,List.cons.injEq] at ty
    cases g with | @un _ s σ v _ w₁ p g =>
    have e : c.ty = u.ty := by
      rw [AddCell.types e₂ |>.2,AddCell.types e₁ |>.2,ty.1]
    rcases p.cases_one (fun _ _ => V.one) with ⟨rfl,rfl⟩|⟨Δ,rfl,rfl,t⟩
    · obtain ⟨r,h',j⟩ := i (.un (keep_one x) (.un (keep_one y) g))
      rw [← ty.1] at h'
      obtain ⟨r,rfl,-,h'⟩ := h'.head
      rw [← ty.2.1] at h'
      obtain ⟨r,rfl,-,h'⟩ := h'.head
      exact ⟨_,.keep e h',.sum e₁ e₂ j⟩
    · obtain ⟨s₁,s₂,xs,ys,hx,hy,k⟩ := V.sum e₁ t
      obtain ⟨r,h',j⟩ := i (.un hx (.un hy g))
      obtain ⟨xs',r,rfl,hx',h'⟩ := h'.one_cons (by rw [ty.1]; exact hx.dom)
      obtain ⟨ys',r,rfl,hy',h'⟩ := h'.one_cons (by rw [ty.2.1]; exact hy.dom)
      obtain ⟨ls,t',e',k⟩ := k e₂ hx' hy'
      exact ⟨ls++r,(block_one t' e' e).app h',k (h'.types.2.trans g.types.2.symm) j⟩
  | split a _ i =>
    cases g with | mark g =>
    obtain ⟨l',h',j⟩ := i (.mark (.mark g))
    exact ⟨l',h',.split a j⟩
  | mix _ _ r i j =>
    obtain ⟨σ₁,σ₂,w₁,w₂,rfl,rfl,g₁,g₂⟩ := g.split
    obtain ⟨l',h₁,j₁⟩ := i g₁
    obtain ⟨m',h₂,j₂⟩ := j g₂
    have td := (sweep_types s₀ hz j₁).2.trans (sweep_types s₀ hz j₂).2.symm
    obtain ⟨p',k',r',hp,hk⟩ := parallel_move L r h₁ h₂ (.refl _) (refl_of td)
    cases hk.same_one
    exact ⟨p',hp,.mix j₁ j₂ r'⟩
  | @tensor a b x y u w t l m d e p k h₁ h₂ r i j =>
    have tx := (List.cons.inj (sweep_types s₀ hz h₁).1).1
    have ty := (List.cons.inj (sweep_types s₀ hz h₂).1).1
    have tu := (rejoin_types r).1
    cases g with | @un _ s σ v _ w₁ q g =>
    obtain ⟨σ₁,σ₂,w₁,w₂,rfl,rfl,g₁,g₂⟩ := g.split
    obtain ⟨l',h₁',j₁⟩ := i (.un (keep_one _) g₁)
    obtain ⟨m',h₂',j₂⟩ := j (.un (keep_one _) g₂)
    rw [← show x.ty = (hit a : Slot).ty from tx] at h₁'
    rw [← show y.ty = (hit b : Slot).ty from ty] at h₂'
    obtain ⟨l',rfl,-,h₁'⟩ := h₁'.head
    obtain ⟨m',rfl,-,h₂'⟩ := h₂'.head
    have td := (sweep_types s₀ hz j₁).2.trans (sweep_types s₀ hz j₂).2.symm
    obtain ⟨p',k',r',hp,hk⟩ := rejoin_move L r h₁' h₂' (.refl _) (refl_of td)
    cases hk.same_one
    obtain ⟨ls,q',g⟩ := V.solid (c':=u) (.inr (.inr ⟨a,b,rfl⟩)) q
      (by rw [tu,show x.ty = (hit a : Slot).ty from tx,show y.ty = (hit b : Slot).ty from ty]; rfl)
    exact ⟨ls++p',q'.app hp,g (hp.types.2.trans (by rw [cod_app,stay_app,ctx_app,g₁.types.2,g₂.types.2]))
      (.tensor j₁ j₂ r')⟩
  | @fire a b x y w t l m d e p k eq h₁ h₂ r i j =>
    have tx := (List.cons.inj (sweep_types s₀ hz h₁).1).1
    have ty := (List.cons.inj (sweep_types s₀ hz h₂).1).1
    cases g with | mark g =>
    obtain ⟨σ₁,σ₂,w₁,w₂,rfl,rfl,g₁,g₂⟩ := g.split
    obtain ⟨l',h₁',j₁⟩ := i (.un (keep_one _) g₁)
    obtain ⟨m',h₂',j₂⟩ := j (.un (keep_one _) g₂)
    rw [← show x.ty = (hit a : Slot).ty from tx] at h₁'
    rw [← show y.ty = (hit b : Slot).ty from ty] at h₂'
    obtain ⟨l',rfl,-,h₁'⟩ := h₁'.head
    obtain ⟨m',rfl,-,h₂'⟩ := h₂'.head
    have td := (sweep_types s₀ hz j₁).2.symm
    have te := (sweep_types s₀ hz j₂).2.symm
    obtain ⟨p',k',r',hp,hk⟩ := principal_move L s₀ P r
      (by rw [tx,ty]; exact hz.trans (congrArg dual eq.symm)) h₁' h₂'
      (refl_of td) (refl_of te) (.refl f)
    cases hk.same_one
    exact ⟨p',hp,.fire eq j₁ j₂ r'⟩

end

/-! ## The forward direction -/

/-- A rule below the traversed premise. -/
def Gather (T : Rows → Rows → Prop) : Prop :=
  ∀ {xs zs xs'}, T xs zs → ctx xs' = ctx xs → ∃ ls, T xs' ls ∧ ctx ls = ctx zs ∧
    ∀ {R A z f w l d}, ctx l = ctx (stay w) → Go R A z f (quiet xs ++ w) (xs' ++ l) d →
      Go R A z f (quiet zs ++ w) (ls ++ l) d

theorem gather (G : Gather T) (h : Pt T σ l l') : ∀ {w p₀ p}, ctx p₀ = ctx (stay w) →
    ctx p = ctx l → Go R A z f (w ++ quiet l) (p₀ ++ p) q →
    ∃ p', Pt T σ p p' ∧ Go R A z f (w ++ quiet l') (p₀ ++ p') q := by
  induction h with
  | nil =>
    intro w p₀ p e₀ e j
    cases p with
    | cons => cases e
    | nil => exact ⟨[],.nil,j⟩
  | @keep B x σ l l' a h i =>
    intro w p₀ p e₀ e j
    obtain _|⟨y,p⟩ := p
    · cases e
    obtain ⟨ey,e⟩ := List.cons.inj e
    obtain ⟨p',h',j'⟩ := i (w:=w ++ [(x,false)]) (p₀:=p₀ ++ [y]) (p:=p)
      (by rw [ctx_app,stay_app,ctx_app,e₀]; exact congrArg (fun A => _ ++ [A]) ey) e
      (by rw [List.append_assoc,List.append_assoc]; exact j)
    rw [List.append_assoc,List.append_assoc] at j'
    exact ⟨y::p',.keep (ey.trans a) h',j'⟩
  | @block Γ Δ xs zs σ l l' t a b h i =>
    intro w p₀ p e₀ e j
    rw [ctx_app] at e
    obtain ⟨p₁,p₂,rfl,e₁,e₂⟩ := List.map_eq_append_iff.mp e
    change ctx p₁ = _ at e₁
    change ctx p₂ = _ at e₂
    obtain ⟨ls,t',et,k⟩ := G t e₁
    rw [quiet_app] at j
    have j₁ := Sweep.perm (route_front e₀ (l₂:=p₁) (w₂:=quiet xs) (by rw [stay_quiet,e₁])
      (l:=p₂) (w:=quiet l) (by rw [stay_quiet,e₂])) j
    have ew : ctx (p₀ ++ p₂) = ctx (stay (w ++ quiet l)) := by
      rw [ctx_app,stay_app,ctx_app,e₀,stay_quiet,e₂]
    have j₂ := Sweep.perm (route_front (l₁:=ls) (w₁:=quiet zs) (by rw [stay_quiet,et]) e₀
      (l:=p₂) (w:=quiet l) (by rw [stay_quiet,e₂])) (k ew j₁)
    rw [← List.append_assoc,← List.append_assoc] at j₂
    obtain ⟨p',h',j'⟩ := i (w:=w ++ quiet zs) (p₀:=p₀ ++ ls) (p:=p₂)
      (by rw [ctx_app,stay_app,ctx_app,e₀,stay_quiet,et]) e₂ j₂
    rw [List.append_assoc,List.append_assoc,← quiet_app] at j'
    exact ⟨ls++p',.block t' (e₁.trans a) (et.trans b) h',j'⟩

/-! ## The whole calculation -/

/-- A move of the traversed premise passes, in either of the two ways. -/
def Moves (T : Rows → Rows → Prop) : Prop := Reverse T ∨ Gather T

lemma quiet_mk (V : Reverse T) (h : Pt T σ l l') : Mk T σ (quiet l) (quiet l') := by
  induction h with
  | nil => exact .nil
  | keep a _ i => subst a; exact .un (keep_one _) i
  | @block Γ Δ xs zs σ l l' t a b _ i =>
    obtain ⟨c,rfl⟩ := V.one t
    subst a
    rw [quiet_app zs]
    exact .un (block_one t b rfl) i

theorem Moves.receive (V : Moves T) (L : Law T) (s₀ : Typed R) (P : Pass T R)
    (h : Receive forest R x l y m p q) (e : y.ty = x.ty.dual) (a : Pt T σ l l') (b : Pt T τ m m') :
    ∃ p' q', Pt T σ p p' ∧ Pt T τ q q' ∧ Receive forest R x l' y m' p' q' := by
  obtain ⟨pos,h⟩ := h
  obtain ⟨q',hq,h⟩ := template L s₀ P e h b
  obtain ⟨p',hp,h⟩ : ∃ p', Pt T σ p p' ∧ Sweep forest R x.ty y m' ((x,true)::quiet l') p' q' := by
    rcases V with V|G
    · exact traverse V L s₀ P e h (.mark (quiet_mk V a))
    · exact gather G a (w:=[(x,true)]) (p₀:=[]) rfl
        (by simpa using (sweep_types s₀ e h).1) h
  exact ⟨p',q',hp,hq,pos,h⟩

theorem Moves.round (V : Moves T) (L : Law T) (s₀ : Typed R) (P : Pass T R) :
    Pass T (Round forest R) := by
  intro x l y m p q σ τ l' m' h e a b
  cases h with
  | erase h =>
    cases h with
    | left => exact ⟨_,_,a,b.blank L,.erase (.left ..)⟩
    | right => exact ⟨_,_,a.blank L,b,.erase (.right ..)⟩
  | left i j h =>
    obtain ⟨p',q',hp,hq,h⟩ := V.receive L s₀ P h e a b
    exact ⟨p',q',hp,hq,.left i j h⟩
  | right i j h =>
    obtain ⟨q',p',hq,hp,h⟩ := V.receive L s₀ P h (turn e) b a
    exact ⟨p',q',hp,hq,.right i j h⟩

lemma round_typed (s₀ : Typed R) : Typed (Round forest R) := by
  intro x l y m p q h e
  cases h with
  | erase h => cases h <;> simp
  | left _ _ h => simpa using sweep_types s₀ e h.2
  | right _ _ h => simpa using (sweep_types s₀ (turn e) h.2).symm

lemma run_typed (n : ℕ) : Typed (run forest n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact h.elim
  | succ n i => exact round_typed i

/-- **A side move passes the calculation.** -/
theorem Moves.run (V : Moves T) (L : Law T) (n : ℕ) : Pass T (run forest n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  | succ n i => exact V.round L (run_typed n) i

theorem Moves.calculate (V : Moves T) (L : Law T) (h : Calculate forest x l y m p q)
    (e : y.ty = x.ty.dual) (a : Pt T σ l l') (b : Pt T τ m m') :
    ∃ p' q', Pt T σ p p' ∧ Pt T τ q q' ∧ Calculate forest x l' y m' p' q' :=
  V.run L _ _ _ _ _ _ _ _ _ _ _ h e a b

end PWS.LKStar.Units.Structural.Compound.Side
