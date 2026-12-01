import KDomino

/-!
Run with `lake env lean CheckKDomino.lean` after `lake build`.

Checks of the library `KDomino` (the reduction of the domino problem to unification in `K` with
one variable): prints the definitions behind the statements, the main statements, the external
proposition and the conditional undecidability theorems, their axioms, and checks that no
declaration of the modules `KDomino.*` depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

**External theorem.** `main_of_dominoUndecidable`, `mainAllFormulas_of_dominoUndecidable` and
`mainPromise_of_dominoUndecidable` have the hypothesis `DominoUndecidable` (Berger 1966: the domino
problem is undecidable; formalized in the Lean project LeanWang, not imported here). This
proposition is not proved in this repository and is not an axiom, so it does not appear in the
axiom reports below; the conclusions `KUnif.MainTheorem`, `KUnif.MainTheoremAllFormulas` and
`KUnif.MainTheoremPromise` are obtained from this route only under that hypothesis.
-/

open Lean Elab Command KDomino

/-! Tile sets and the domino problem (`KDomino/Defs.lean`). -/
#print Tileset
#print Tileset.IsTiling
#print Tileset.Tileable

/-! The formula `psiRaw D` and the definitions it is built from (`KDomino/Defs.lean`; `beta`,
`diaIt`, `boxIt`, `bigAnd`, `bigOr`, `gammaF` are those of `KUnif/Defs.lean`). -/
#print bitWidth
#print markerDepth
#print bitF
#print highF
#print phaseBitB
#print phaseBitC
#print hubTag
#print tileTag
#print phaseF
#print literalF
#print patternF
#print labelF
#print allF
#print someF
#print gbox
#print gdia
#print allowedF
#print localF
#print crF
#print clF
#print bodyF
#print B
#print psiRaw
#print KUnif.gammaF
#print KUnif.beta

/-! The coding of tile sets and the reduction map (`KDomino/ComputabilityInterface.lean`,
`KDomino/Compiler.lean`). -/
#print TilesetCode
#print decodeTileset
#print codeTileable
#print reductionCode
#check @code_domino
#check @computable_reductionCode

/-! The main results (`KDomino/Positive.lean`). -/
#check @domino_reduction_one_variable
#check @not_tileable_iff_unifiable
#check @onlyP_psiRaw

/-! The external theorem and the conditional theorems (`KDomino/External.lean`). -/
#print DominoUndecidable
#check @nonTileable_undecidable
#check @main_of_dominoUndecidable
#check @mainAllFormulas_of_dominoUndecidable
#check @mainPromise_of_dominoUndecidable

/-! The statements are about the definitions of `KUnif` (`KUnif/Statement.lean`). -/
example : ∀ {n : ℕ} (D : Tileset n),
    KUnif.OnlyP (psiRaw D) ∧ ((¬ D.Tileable) ↔ KUnif.Unifiable (psiRaw D)) :=
  @domino_reduction_one_variable
example : KUnif.Unifiable = fun A : KUnif.Formula => ∃ s : ℕ → KUnif.Formula, A.subst s ∈ KUnif.K :=
  rfl
example : Computable fun c : TilesetCode => KUnif.gnum (psiRaw (decodeTileset c)) :=
  computable_reductionCode
example : DominoUndecidable ↔
    ¬ ComputablePred fun c : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) => (decodeTileset c).Tileable :=
  Iff.rfl
example : DominoUndecidable → KUnif.MainTheorem := main_of_dominoUndecidable
example : DominoUndecidable → KUnif.MainTheoremAllFormulas := mainAllFormulas_of_dominoUndecidable
example : DominoUndecidable → KUnif.MainTheoremPromise := mainPromise_of_dominoUndecidable

/-! Axioms. -/
#print axioms domino_reduction_one_variable
#print axioms not_tileable_iff_unifiable
#print axioms onlyP_psiRaw
#print axioms code_domino
#print axioms computable_reductionCode
#print axioms nonTileable_undecidable
#print axioms main_of_dominoUndecidable
#print axioms mainAllFormulas_of_dominoUndecidable
#print axioms mainPromise_of_dominoUndecidable

/-- Every declaration of the modules `KDomino.*` uses only the three standard axioms. -/
elab "#check_all_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless (`KDomino).isPrefixOf m do continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    let other := axs.filter (fun a => !std.contains a)
    unless other.isEmpty do bad := bad.push (c, other)
  logInfo m!"checked {n} declarations of the modules KDomino.*; \
    declarations with other axioms: {bad.size} {bad.toList}"

#check_all_axioms
