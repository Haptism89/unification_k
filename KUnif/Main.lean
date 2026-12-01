module

public import KUnif.Reduction
public import KUnif.Computability
public import KUnif.PostMarkov

/-!
# Unification for modal logic K is undecidable (Theorem 3.13)

The proof of the paper: take a finite presentation `⟨Σ | P⟩` with undecidable word problem
(Theorem 2.5, `markov_post`). The presentation is fixed, and only the words `u, v` vary. The map
`(u, v) ↦ Φ_{u,v}` is computable (`computable_gnum_phiFin`), `u ≈_P v` iff `Φ_{u,v}` is
unifiable (Proposition 3.12, `prop_3_12`), and `Φ_{u,v}` contains no variable other than `p`
(`onlyP_phiFin`). So a decision procedure for the unification of one-variable formulas would
decide the word problem of the presentation.

* `kUnification_undecidable_oneVar`: Theorem 3.13 for formulas in one variable;
* `kUnification_undecidable`: Theorem 3.13 for all formulas;
* `kUnification_undecidable_oneVar_promise`: Theorem 3.13 as a promise problem, for algorithms
  that need to be correct only on the Gödel numbers of one-variable formulas;
* `mainTheorem`, `mainTheoremAllFormulas`, `mainTheoremPromise`: these are exactly the
  statements `MainTheorem`, `MainTheoremAllFormulas` and `MainTheoremPromise` of
  `KUnif/Statement.lean`.
-/

@[expose] public section

namespace KUnif

open Formula

/-- For a fixed presentation over `Fin k`, the map `(u, v) ↦ gnum Φ_{u,v}` is computable. -/
theorem computable_gnum_phiFin {k : ℕ} (P : List (List (Fin k) × List (Fin k))) :
    Computable fun y : List (Fin k) × List (Fin k) => gnum (phiFin P y.1 y.2) := by
  have h : Primrec fun y : List (Fin k) × List (Fin k) => (y.1.map Fin.val, y.2.map Fin.val) :=
    Primrec.pair (Primrec.list_map Primrec.fst (Primrec.fin_val.comp Primrec.snd).to₂)
      (Primrec.list_map Primrec.snd (Primrec.fin_val.comp Primrec.snd).to₂)
  exact ((primrec_gnum_phiF k (mapRules Fin.val P)).comp h).to_comp

/-- **Theorem 3.13.** The unification problem for `K` is undecidable, already for formulas in
one variable: the set of Gödel numbers of the unifiable formulas in the single variable `p` is
not computable. -/
theorem kUnification_undecidable_oneVar :
    ¬ ComputablePred fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ OnlyP φ ∧ Unifiable φ := by
  obtain ⟨k, P, hund⟩ := markov_post
  intro hdec
  apply hund
  refine ComputablePred.computable_of_manyOneReducible
    ⟨_, computable_gnum_phiFin P, fun y => ?_⟩ hdec
  show WordEq P y.1 y.2 ↔ _
  rw [prop_3_12]
  constructor
  · intro h
    exact ⟨_, rfl, onlyP_phiFin P y.1 y.2, h⟩
  · rintro ⟨φ, hφ, -, h⟩
    rwa [gnum_injective hφ] at h

/-- **Theorem 3.13** for all formulas: the set of Gödel numbers of the unifiable formulas is not
computable. -/
theorem kUnification_undecidable :
    ¬ ComputablePred fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ Unifiable φ := by
  obtain ⟨k, P, hund⟩ := markov_post
  intro hdec
  apply hund
  refine ComputablePred.computable_of_manyOneReducible
    ⟨_, computable_gnum_phiFin P, fun y => ?_⟩ hdec
  show WordEq P y.1 y.2 ↔ _
  rw [prop_3_12]
  constructor
  · intro h
    exact ⟨_, rfl, h⟩
  · rintro ⟨φ, hφ, h⟩
    rwa [gnum_injective hφ] at h

/-- **Theorem 3.13** as a promise problem: no computable function decides unifiability on the
Gödel numbers of the formulas in the single variable `p`, whatever it does on other numbers. -/
theorem kUnification_undecidable_oneVar_promise :
    ¬ ∃ f : ℕ → Bool, Computable f ∧
      ∀ φ : Formula, OnlyP φ → (f (gnum φ) = true ↔ Unifiable φ) := by
  rintro ⟨f, hf, hcorr⟩
  obtain ⟨k, P, hund⟩ := markov_post
  apply hund
  refine ComputablePred.computable_iff.2
    ⟨fun y => f (gnum (phiFin P y.1 y.2)), hf.comp (computable_gnum_phiFin P), ?_⟩
  funext y
  apply propext
  show WordEq P y.1 y.2 ↔ f (gnum (phiFin P y.1 y.2)) = true
  rw [prop_3_12, hcorr _ (onlyP_phiFin P y.1 y.2)]

/-- `kUnification_undecidable_oneVar` proves exactly `MainTheorem` of `KUnif/Statement.lean`. -/
theorem mainTheorem : MainTheorem := kUnification_undecidable_oneVar

/-- `kUnification_undecidable` proves exactly `MainTheoremAllFormulas` of
`KUnif/Statement.lean`. -/
theorem mainTheoremAllFormulas : MainTheoremAllFormulas := kUnification_undecidable

/-- `kUnification_undecidable_oneVar_promise` proves exactly `MainTheoremPromise` of
`KUnif/Statement.lean`. -/
theorem mainTheoremPromise : MainTheoremPromise := kUnification_undecidable_oneVar_promise

end KUnif
