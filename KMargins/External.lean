module

public import KMargins.Computability

/-!
# The external theorem and the undecidability of unification in `K`

* `TwoCounterHaltingUndecidable`: the undecidability of the halting problem for deterministic
  two-counter machines started at the counters `(0, 0)`. **This is an external theorem: it is
  stated here as a proposition and NOT proved in Lean.** It is not an `axiom`; it enters only as
  the hypothesis of `kUnification_undecidable_of_twoCounterHalting`.
* `kUnification_undecidable_of_twoCounterHalting`: if the external theorem holds, then the set of
  Gödel numbers of the unifiable formulas is not computable (`KUnif.MainTheoremAllFormulas`).
  The proof uses the reduction of the download (`halts_iff_K_unifiable`), the bridge to `KUnif`
  (`halts_iff_kUnif_unifiable`), the computability of `M ↦ gnum (toKUnif (reduction M))`
  (`computable_gnum_reduction`) and the injectivity of `KUnif.gnum`.
-/

@[expose] public section

set_option autoImplicit false

namespace KMargins

/-- **External theorem, not proved in Lean.** The halting problem for deterministic two-counter
machines started at the counters `(0, 0)` is undecidable: the set of machines `M` (coded by
natural numbers as in `KMargins/Coding.lean`) with `M.Halts` is not computable.

This is the classical theorem of M. L. Minsky, *Computation: Finite and Infinite Machines*,
Prentice-Hall 1967, sections 11 and 14: deterministic two-counter machines are universal, so their
halting problem from the counters `(0, 0)` is undecidable, an input being produced by an
initialization program. See also A. Dudenhefner, *Certified Decision Procedures for Two-Counter
Machines*, FSCD 2022, LIPIcs 228, Definition 2 and Theorem 6, whose Coq Library of Undecidability
Proofs mechanizes the classical result.

The machines are those of `KMargins/Machine.lean`: states `0, …, n`, a start and a halting state,
instructions `inc1`, `inc2`, `dec1`, `dec2` (decrement, or jump if the counter is `0`) and `jump`;
a state without an instruction jumps to the halting state, and `M.Halts` says that the halting
state occurs in the run from the counters `(0, 0)`. This is a proposition, not an axiom: it is
used only as a hypothesis. -/
def TwoCounterHaltingUndecidable : Prop :=
  ¬ ComputablePred fun M : Machine => M.Halts

/-- **Unification in `K` is undecidable, conditionally on the external theorem
`TwoCounterHaltingUndecidable`** (Minsky's theorem, not proved in Lean): the set of Gödel numbers
of the unifiable formulas of `KUnif` is not computable. The machine `M` is reduced to the formula
`toKUnif (reduction M)` in the two variables `p₀`, `p₁`. -/
theorem kUnification_undecidable_of_twoCounterHalting (h : TwoCounterHaltingUndecidable) :
    KUnif.MainTheoremAllFormulas := by
  intro hdec
  apply h
  refine ComputablePred.computable_of_manyOneReducible
    ⟨_, computable_gnum_reduction, fun M => ?_⟩ hdec
  show M.Halts ↔ ∃ φ : KUnif.Formula,
    KUnif.gnum φ = KUnif.gnum (toKUnif (reduction M)) ∧ KUnif.Unifiable φ
  rw [halts_iff_kUnif_unifiable]
  constructor
  · intro hu
    exact ⟨_, rfl, hu⟩
  · rintro ⟨φ, hφ, hu⟩
    rwa [KUnif.gnum_injective hφ] at hu

end KMargins
