module

public import Mathlib.Computability.Halting

/-!
# Unification for modal logic K is undecidable: the statement

This file imports only Mathlib. It contains the definitions of Section 2 of the paper on which
the main theorem depends, and the statement of the main theorem (Theorem 3.13) as the
proposition `MainTheorem`. The proof is in `KUnif/Main.lean`: the theorem
`kUnification_undecidable_oneVar` has exactly the type `MainTheorem`, which is checked there by
`mainTheorem : MainTheorem := kUnification_undecidable_oneVar`.

* formulas, substitution and the variables of a formula;
* Kripke models, truth, validity in a frame, and the logic `K` as the set of formulas valid in
  every Kripke frame (the paper's semantic definition; no proof calculus is used anywhere);
* unifiers and unifiability (Definition 2.2), formulas in the single variable `p`;
* the coding of formulas by natural numbers.
-/

@[expose] public section

namespace KUnif

/-! ## Formulas -/

/-- Formulas: the variables `p₀, p₁, …` (`var n` is `pₙ`), the constants `⊤` and `⊥`, the
connectives `∧`, `∨`, `→` and the operator `□`. -/
inductive Formula : Type where
  | var : ℕ → Formula
  | top : Formula
  | bot : Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | box : Formula → Formula
  deriving DecidableEq

namespace Formula

/-- Negation `¬φ := φ → ⊥`. -/
def neg (φ : Formula) : Formula := imp φ bot

/-- The diamond `◇φ := ¬□¬φ`. -/
def dia (φ : Formula) : Formula := neg (box (neg φ))

/-- Equivalence `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Formula) : Formula := and (imp φ ψ) (imp ψ φ)

/-- The indices `n` of the variables `pₙ` that occur in `φ`. -/
def vars : Formula → Set ℕ
  | var n => {n}
  | top => ∅
  | bot => ∅
  | and φ ψ => vars φ ∪ vars ψ
  | or φ ψ => vars φ ∪ vars ψ
  | imp φ ψ => vars φ ∪ vars ψ
  | box φ => vars φ

/-- The formula `σ(φ)`: a substitution `σ : ℕ → Formula` replaces every variable `pₙ` of `φ` by
`σ n`, simultaneously. -/
def subst (σ : ℕ → Formula) : Formula → Formula
  | var n => σ n
  | top => top
  | bot => bot
  | and φ ψ => and (subst σ φ) (subst σ ψ)
  | or φ ψ => or (subst σ φ) (subst σ ψ)
  | imp φ ψ => imp (subst σ φ) (subst σ ψ)
  | box φ => box (subst σ φ)

end Formula

/-! ## Kripke semantics -/

/-- Truth `x ⊨ φ` at the world `x` of the Kripke model `⟨W, R, V⟩`. The valuation `V` assigns to
every variable `pₙ` the set `V n ⊆ W` of the worlds at which `pₙ` is true. -/
def Sat {W : Type*} (R : W → W → Prop) (V : ℕ → Set W) : W → Formula → Prop
  | x, .var n => x ∈ V n
  | _, .top => True
  | _, .bot => False
  | x, .and φ ψ => Sat R V x φ ∧ Sat R V x ψ
  | x, .or φ ψ => Sat R V x φ ∨ Sat R V x ψ
  | x, .imp φ ψ => Sat R V x φ → Sat R V x ψ
  | x, .box φ => ∀ y, R x y → Sat R V y φ

/-- `φ` is valid in the frame `⟨W, R⟩`: it is true at every world under every valuation. -/
def ValidIn {W : Type*} (R : W → W → Prop) (φ : Formula) : Prop :=
  ∀ (V : ℕ → Set W) (x : W), Sat R V x φ

/-- The modal logic `K`: the set of formulas valid in every Kripke frame `⟨W, R⟩`, that is, for
every non-empty type `W` of worlds and every relation `R` on `W`. -/
def K : Set Formula :=
  {φ | ∀ (W : Type) [Nonempty W] (R : W → W → Prop), ValidIn R φ}

/-! ## Unification (Definition 2.2) -/

/-- `φ` is unifiable: some substitution `σ` is a unifier of `φ`, that is, `σ(φ) ∈ K`. -/
def Unifiable (φ : Formula) : Prop :=
  ∃ σ : ℕ → Formula, φ.subst σ ∈ K

/-- `φ` is a formula in the single variable `p = p₀`: every variable occurring in `φ` is `p₀`. -/
def OnlyP (φ : Formula) : Prop :=
  ∀ n ∈ φ.vars, n = 0

/-! ## Coding -/

/-- The code of a formula: the formula in Polish notation, as a list of natural numbers. -/
def code : Formula → List ℕ
  | .bot => [0]
  | .var n => [1, n]
  | .and φ ψ => 2 :: (code φ ++ code ψ)
  | .or φ ψ => 3 :: (code φ ++ code ψ)
  | .imp φ ψ => 4 :: (code φ ++ code ψ)
  | .box φ => 5 :: code φ
  | .top => [6]

/-- The Gödel number of a formula: the number of its code in Mathlib's standard numbering of the
lists of natural numbers. Different formulas have different Gödel numbers (`gnum_injective` in
`KUnif/Computability.lean`). -/
def gnum (φ : Formula) : ℕ := Encodable.encode (code φ)

/-! ## The main theorem -/

/-- **Theorem 3.13.** The unification problem for `K` is undecidable, already for formulas in
one variable: the set of Gödel numbers of the unifiable formulas in the single variable `p` is
not computable. Proved as `kUnification_undecidable_oneVar` in `KUnif/Main.lean`. -/
def MainTheorem : Prop :=
  ¬ ComputablePred fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ OnlyP φ ∧ Unifiable φ

/-- Theorem 3.13 for all formulas: the set of Gödel numbers of the unifiable formulas is not
computable. Proved as `kUnification_undecidable` in `KUnif/Main.lean`. -/
def MainTheoremAllFormulas : Prop :=
  ¬ ComputablePred fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ Unifiable φ

/-- Theorem 3.13 as a promise problem: no computable function decides unifiability on the Gödel
numbers of the formulas in the single variable `p`, whatever it does on other numbers. This
implies `MainTheorem`. Proved as `kUnification_undecidable_oneVar_promise` in
`KUnif/Main.lean`. -/
def MainTheoremPromise : Prop :=
  ¬ ∃ f : ℕ → Bool, Computable f ∧
    ∀ φ : Formula, OnlyP φ → (f (gnum φ) = true ↔ Unifiable φ)

end KUnif
