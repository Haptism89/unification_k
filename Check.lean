import KUnif

/-!
Run with `lake env lean Check.lean` after `lake build`.

Prints the main statements and their axioms, then checks that no declaration of the project
depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command KUnif

/-! The definitions behind the statement (`KUnif/Statement.lean`). -/
#print Sat
#print ValidIn
#print K
#print Unifiable
#print OnlyP
#print gnum

/-! The statement and its proof (`KUnif/Main.lean`). -/
#print MainTheorem
#check @mainTheorem
#check @kUnification_undecidable_oneVar
#check @kUnification_undecidable
#check @kUnification_undecidable_oneVar_promise

/-! The numbering `gnum` (`KUnif/Numbering.lean`). -/
#check @computablePred_range_gnum_onlyP
#check @computablePred_range_gnum
#check @mainTheorem_iff_promise
#check @encode_eq_gnum
#check @primrec_gnum

/-! Axioms of the main results. -/
#print axioms kUnification_undecidable_oneVar
#print axioms kUnification_undecidable
#print axioms mainTheorem
#print axioms mainTheoremAllFormulas
#print axioms mainTheoremPromise
#print axioms kUnification_undecidable_oneVar_promise
#print axioms prop_3_12
#print axioms wordEq_iff_unifiable
#print axioms markov_post
#print axioms wordEq_iff_conGen
#print axioms lemma_3_11
#print axioms not_unifiable_of_not_wordEq_fin
#print axioms mem_K_iff_univ
#print axioms computablePred_range_gnum_onlyP
#print axioms computablePred_range_gnum
#print axioms mainTheorem_iff_promise
#print axioms primrec_gnum

/-- Every declaration of the modules `KUnif.*` uses only the three standard axioms. -/
elab "#check_all_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless (`KUnif).isPrefixOf m do continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    let other := axs.filter (fun a => !std.contains a)
    unless other.isEmpty do bad := bad.push (c, other)
  logInfo m!"checked {n} declarations of the modules KUnif.*; \
    declarations with other axioms: {bad.size} {bad.toList}"

#check_all_axioms
