module

public import KCounter.Computability

/-!
# The external theorem and the conditional main theorem

This file marks the one place where the second proof depends on a result that is not proved in
Lean. `TwoCounterUndecidable` is the undecidability of reachability for two-counter machines,
stated as a proposition (a definition, not an axiom). The theorem
`kUnification_undecidable_of_twoCounter` derives from it the one-variable main statement
`KUnif.MainTheorem` of `KUnif/Statement.lean`, through the reduction `inputOne`, the bridge of
`KCounter/Bridge.lean` and the computability of the reduction (`KCounter/Computability.lean`).
-/

@[expose] public section

namespace KCounter

open Machine ReductionInput SourceMachine Bridge Computability

/-- **External theorem, not proved in Lean.** Reachability for two-counter machines is
undecidable: no computable procedure decides, for a program of commands `P` and configurations
`a` and `b`, whether `SourceReach P a b` (programs are coded as lists of pairs of a state and a
command, commands and configurations through `commandEquiv` and `configEquiv`).

It follows from the undecidability of the halting problem for two-counter machines,
M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall 1967, sections 11
and 14; see also A. Dudenhefner, *Certified Decision Procedures for Two-Counter Machines*,
FSCD 2022, LIPIcs 228, Definition 2 and Theorem 6, whose Coq Library of Undecidability Proofs
mechanizes it.

Halting reduces to exact reachability by clearing the counters before a fresh final state.
The commands `inc1`, `inc2`, `test1`, `test2`, `halt` are Minsky's instructions: increment a
counter, or test a counter and, if it is positive, decrement it and go to the first state, and
if it is zero go to the second state. Let `P` be a Minsky machine, that is, a program with
exactly one command for each of its states, and `a` a configuration whose state is a state of
`P`. Take two states `h'` and `f` that do not occur in `P`, replace the command `halt` at every
halting state `h` by `test1 h h'`, and add the command `test2 h' f`. The new program `P'` again
has one command for each of its states except `f`, and it runs as `P` until `P` halts; from a
halting state it empties the first counter, then the second, and enters `f`, where it stops.
Since `f` occurs only in the added command, `P` halts from `a` iff `SourceReach P' a ⟨f, 0, 0⟩`.
The map from `(P, a)` to `(P', a, ⟨f, 0, 0⟩)` is computable, so a decision procedure for
`SourceReach` would decide the halting problem for two-counter machines. `SourceReach` also
allows programs with several commands for one state; the reduction only uses programs with one
command per state, which is enough. -/
def TwoCounterUndecidable : Prop :=
  ¬ ComputablePred fun x : SourceProgram × Config × Config => SourceReach x.1 x.2.1 x.2.2

/-- **The main theorem of `KUnif`, from the external theorem.** If reachability for two-counter
machines is undecidable (`TwoCounterUndecidable`, an external theorem that is not proved in
Lean), then unification in `K` is undecidable already for formulas in the single variable `p`:
`KUnif.MainTheorem`, the statement of `KUnif/Statement.lean`. The proof reduces reachability to
the one-variable unification problem by `(P, a, b) ↦ gnum (toKUnif (inputOne (compile P) a b))`:
this map is computable (`computable_gnum_inputOne_compile`), the formula is in the variable `p`
(`onlyP_inputOne`), it is unifiable iff `SourceReach P a b` (`sourceReach_iff_kunif_one`), and
different formulas have different Gödel numbers (`KUnif.gnum_injective`). -/
theorem kUnification_undecidable_of_twoCounter (h : TwoCounterUndecidable) :
    KUnif.MainTheorem := by
  intro hc
  apply h
  refine ComputablePred.computable_of_manyOneReducible
    ⟨_, computable_gnum_inputOne_compile, fun x => ?_⟩ hc
  constructor
  · intro hr
    exact ⟨_, rfl, onlyP_inputOne _ _ _, (sourceReach_iff_kunif_one _ _ _).mp hr⟩
  · rintro ⟨φ, hφ, -, hu⟩
    rw [KUnif.gnum_injective hφ] at hu
    exact (sourceReach_iff_kunif_one _ _ _).mpr hu

end KCounter
