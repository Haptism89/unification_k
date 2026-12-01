import KMargins

/-!
Run with `lake env lean CheckKMargins.lean` after `lake build`.

Checks of the library `KMargins` (the two-counter-machine reduction with two variables): prints
the definitions behind the statements, the main statements, the bridge to `KUnif` and the
conditional undecidability theorem, their axioms, and checks that no declaration of the modules
`KMargins.*` depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

**External theorem.** `kUnification_undecidable_of_twoCounterHalting` has the hypothesis
`TwoCounterHaltingUndecidable` (Minsky 1967: the halting problem of deterministic two-counter
machines is undecidable). This proposition is not proved in Lean and is not an axiom, so it does
not appear in the axiom reports below; the conclusion `KUnif.MainTheoremAllFormulas` is obtained
from this route only under that hypothesis.
-/

open Lean Elab Command KMargins

/-! The syntax and semantics of the download (`KMargins/Syntax.lean`, `KMargins/Positive.lean`). -/
#print Formula
#print Formula.subst
#print Formula.Ground
#print Formula.Sat
#print Formula.Valid
#print Formula.Unifiable
#print Mono

/-! Two-counter machines (`KMargins/Machine.lean`). -/
#print Action
#print Instr
#print Machine
#print Machine.instr
#print Machine.step
#print Machine.run
#print Machine.Halts

/-! The reduction (`KMargins/ReductionSyntax.lean`, `KMargins/Compiler.lean`,
`KMargins/Main.lean`). -/
#print input
#print translate
#print compile
#print reduction

/-! Main results of the download (`KMargins/Main.lean`). -/
#check @halts_iff_K_unifiable
#check @halts_iff_ground_unifier
#check @nonhalting_no_substitution
#check @unifiable_alphabet_iff
#check @passive_reduction

/-! The bridge to `KUnif` (`KMargins/Bridge.lean`). -/
#print toKUnif
#check @valid_iff_mem_K
#check @vars_toKUnif
#check @unifiable_iff_kUnif_unifiable
#check @halts_iff_kUnif_unifiable

/-! Coding and computability (`KMargins/Coding.lean`, `KMargins/Computability.lean`). -/
#print Machine.raw
#print RawMachine.Ok
#check @machineEquiv
#check @primcodableMachine
#check @computable_gnum_reduction

/-! The external theorem and the conditional theorem (`KMargins/External.lean`). -/
#print TwoCounterHaltingUndecidable
#check @kUnification_undecidable_of_twoCounterHalting

/-! Axioms. -/
#print axioms halts_iff_K_unifiable
#print axioms halts_iff_ground_unifier
#print axioms nonhalting_no_substitution
#print axioms unifiable_alphabet_iff
#print axioms passive_reduction
#print axioms unifiable_iff_kUnif_unifiable
#print axioms halts_iff_kUnif_unifiable
#print axioms computable_gnum_reduction
#print axioms kUnification_undecidable_of_twoCounterHalting

/-- Every declaration of the modules `KMargins.*` uses only the three standard axioms. -/
elab "#check_all_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless (`KMargins).isPrefixOf m do continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    let other := axs.filter (fun a => !std.contains a)
    unless other.isEmpty do bad := bad.push (c, other)
  logInfo m!"checked {n} declarations of the modules KMargins.*; \
    declarations with other axioms: {bad.size} {bad.toList}"

#check_all_axioms
