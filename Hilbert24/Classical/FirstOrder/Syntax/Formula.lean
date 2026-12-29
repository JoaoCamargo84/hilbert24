import Hilbert24.Classical.FirstOrder.Syntax.Term

/-!
# Formulas · proposed interface

Negation normal form has signed predicate applications, truth, falsity,
conjunction, disjunction and both quantifiers. A binder extends the term context
for its body. Keep vacuous binders in the syntax so that any later removal can be
stated as an explicit transformation with hypotheses.
-/
