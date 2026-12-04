# No.95 Lean formalization scope

The file `No95Lean.lean` formalizes the fixed three-phase 4-row, 8-group model
using the paper's block encoding `z = 8*r+x` and group collision count. Its
theorems verify that the three displayed eight-element phases are distinct
and closed under ternary XOR, check row bijectivity and zero excess of the concrete quadratic
witness, and a lower bound of four for all 512 normalized row-XOR layouts
and all 4,096 full row-XOR shift tuples, with one layout attaining four.

This is a supplemental proof of these finite claims only. The ternary-closure
certificate checks affineness in the finite F₂⁵ sense, although the generic
equivalence between that criterion and the affine-subspace definition is not
formalized here. It does not prove the enumeration of all 620 affine
phases, the classification of 191,890 pairs and 168 exceptional pairs, or
theorems about translation closure, algebraic degree, and GPU measurements.
There are no `sorry` or axioms in the source. The GitHub Actions build status
must be checked before describing it as compiled.
