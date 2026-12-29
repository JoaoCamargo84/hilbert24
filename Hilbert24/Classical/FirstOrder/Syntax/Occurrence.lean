import Hilbert24.Classical.FirstOrder.Syntax.Formula

/-!
# Occurrences · proposed interface

Identify a position by its sequent slot and path in the formula tree. Distinguish
literal, binder and argument positions. A use of a bound variable must refer to its
own binder even when another binder prints with the same name. Term substitution
may change argument paths while leaving all formula positions fixed.
-/
