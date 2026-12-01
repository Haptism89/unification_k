module

public import KDomino.Defs
public import KDomino.Geometry
public import KDomino.Semantics
public import KDomino.Markers
public import KDomino.Extraction
public import KDomino.Labels
public import KDomino.Canonical
public import KDomino.Assembly
public import KDomino.Negative
public import KDomino.Positive
public import KDomino.ComputabilityInterface
public import KDomino.Compiler
public import KDomino.External

/-!
# `KDomino`: unification in `K` from the domino problem, with one variable

A fourth, independent proof that unification in the modal logic `K` is undecidable: a reduction of
the (unseeded) domino problem for the quadrant to unification of formulas in the single variable
`p₀` (the downloaded formalization `unification_domino`, namespace `KUnif.Domino` renamed to
`KDomino`). It is stated for the definitions `KUnif.Formula`, `KUnif.K`, `KUnif.Unifiable`,
`KUnif.OnlyP` and `KUnif.gnum` of the main development.

* `KDomino.domino_reduction_one_variable` (`KDomino/Positive.lean`): for every tile set `D`,
  `OnlyP (psiRaw D) ∧ ((¬ D.Tileable) ↔ Unifiable (psiRaw D))`, proved without hypotheses.
* `KDomino.computable_reductionCode` (`KDomino/Compiler.lean`): the reduction map
  `c ↦ gnum (psiRaw (decodeTileset c))` is computable (indeed primitive recursive).
* `KDomino.main_of_dominoUndecidable`, `KDomino.mainAllFormulas_of_dominoUndecidable`,
  `KDomino.mainPromise_of_dominoUndecidable` (`KDomino/External.lean`):
  `DominoUndecidable → KUnif.MainTheorem`, `… → KUnif.MainTheoremAllFormulas`,
  `… → KUnif.MainTheoremPromise`.

**Dependence on an external theorem.** The undecidability of unification obtained here depends on
the proposition `KDomino.DominoUndecidable` (Berger 1966: the domino problem is undecidable; it is
formalized in the Lean project LeanWang, which is not imported here). It is NOT proved in this
repository and is NOT an axiom: it is a hypothesis of the three theorems above. The unconditional
proofs of `KUnif.MainTheorem`, `KUnif.MainTheoremAllFormulas` and `KUnif.MainTheoremPromise` are
those of the main development (`KUnif.mainTheorem`, `KUnif.mainTheoremAllFormulas`,
`KUnif.mainTheoremPromise`).
-/
