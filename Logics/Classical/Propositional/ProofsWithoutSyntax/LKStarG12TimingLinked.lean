import ProofsWithoutSyntax.LKStarG12PathDecide
import ProofsWithoutSyntax.LKStarG12Timing
import ProofsWithoutSyntax.LKStarAgreementControls

/-!
# Kernel evaluation of the timing criterion on Example C
-/

noncomputable section


namespace PWS.LKStar.G12.Fibres.Linked

open PWS.LKStar.Formula Hughes Hughes.Linking
open Perm (Addr ASeq)

open Mend.Controls
open Compound.Examples (P Q port leftC rightC resultC)
open Hughes.Eval (dec)

/-- The inverses of the address codes actually present in the inputs.
The general inverse uses choice. Check these finite replacements below. -/
def addr : ℕ → Addr
  | 1 => [0]
  | 2 => [1]
  | 4 => [2]
  | 8 => [3]
  | 16 => [4]
  | _ => port

def short (U : Hughes.Eval.Tab) : Table (Fin U.length) where
  loc u := let e := Hughes.Eval.pick U[u.1] u.2; (addr e.root,e.path)
  adj := U.table.adj

lemma short_eq (U : Hughes.Eval.Tab)
    (h : ∀ i : Fin U.length, ∀ b : Bool,
      let e := Hughes.Eval.pick U[i] b
      Hughes.Eval.code (addr e.root) = e.root) : short U = U.table := by
  have a : (short U).loc = U.table.loc := by
    funext u
    let e := Hughes.Eval.pick U[u.1] u.2
    change (addr e.root,e.path) = (dec e.root,e.path)
    have z : Hughes.Eval.code (addr e.root) = e.root := h u.1 u.2
    exact Prod.ext (by rw [← Hughes.Eval.dec_code (addr e.root),z]) rfl
  unfold short
  exact congrArg (fun loc => Table.mk loc U.table.adj) a

abbrev inputC := (short leftTabC).encode (short rightTabC) port port [7]
abbrev Key := Fin leftTabC.length ⊕ Fin rightTabC.length

def letters : List Key := (List.finRange leftTabC.length).map Sum.inl ++
  (List.finRange rightTabC.length).map Sum.inr

theorem letters_all : ∀ i, i ∈ letters := by decide +kernel

theorem clearC : Clear resultC [7] := by
  rw [← dec₇]
  exact clear_board (by decide) (by decide)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem no_longer (full : Bool) : Exhausted inputC letters resultC [7] (conj P Q) full 4 := by
  cases full <;> unfold Exhausted <;> decide +kernel

local instance : Decidable (Saturates inputC resultC [7] (conj P Q)) :=
  decideSaturation letters_all clearC (no_longer false) (no_longer true)

theorem test : Saturates inputC resultC [7] (conj P Q) := by decide +kernel

theorem timing {X : Image.Annals leftC} {Y : Image.Annals rightC}
    (f : Compound.Frame leftC rightC resultC port port (conj P Q))
    (sX : (ofAnnals X).Shows leftTabC.table) (sY : (ofAnnals Y).Shows rightTabC.table) :
    Timing f X Y := by
  have pX : Compound.Examples.Positions (port :: [[0],[1],[2]]) (Compound.Examples.bothPQ ::
      Compound.Examples.ctxC) := ⟨by decide,by decide,rfl⟩
  have pY : Compound.Examples.Positions (port :: [[3],[4]]) (Compound.Examples.full ::
      Compound.Examples.supply) := ⟨by decide,by decide,rfl⟩
  apply (numbering (f.finite pX.target.1 pY.target.1) clearC (sX.encode sY f clearC)).mpr
  have u := test
  unfold inputC at u
  rw [short_eq leftTabC (by decide +kernel),short_eq rightTabC (by decide +kernel)] at u
  exact u

end PWS.LKStar.G12.Fibres.Linked
