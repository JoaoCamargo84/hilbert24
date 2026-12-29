import Hilbert24.Classical.FirstOrder.Syntax.Formula

/-!
# Renaming and substitution · proposed interface

Separate parameter renaming, weakening into a larger bound context and opening
a binder with a term. Under a quantifier, preserve the new bound variable and lift
all substituted terms. Test identity and composition under two successive binders.
-/
