module

public import KDomino.Positive

/-! # Exact decision-problem interface.
This module fixes the source coding and proves the logical part of the many-one
reduction to the MainTheorem in KUnif.Statement. This intermediate module exposes two
computability premises, discharged respectively by Compiler and WangBridge.
-/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

/-- A natural-number alphabet size and lists of allowed horizontal and vertical
    pairs. Duplicates and pairs outside the alphabet are harmless. -/
abbrev TilesetCode := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

def decodeTileset (c : TilesetCode) : Tileset c.1 where
  horizontal t u := decide ((t.val,u.val) ∈ c.2.1)
  vertical t u := decide ((t.val,u.val) ∈ c.2.2)

def codeTileable (c : TilesetCode) : Prop := (decodeTileset c).Tileable

/-- The actual map from finite tile data to a Gödel number of the existing
    ordinary monomodal language. This is a terminating Lean definition.
    The candidate Mathlib.Computable proof is in Compiler.lean. -/
def reductionCode (c : TilesetCode) : ℕ := gnum (psiRaw (decodeTileset c))

theorem code_reduction (c : TilesetCode) :
    (¬ codeTileable c) ↔ ∃ φ : Formula, gnum φ = reductionCode c ∧ OnlyP φ ∧ Unifiable φ := by
  constructor
  · intro h
    exact ⟨psiRaw (decodeTileset c),rfl,onlyP_psiRaw (decodeTileset c),
      (not_tileable_iff_unifiable (decodeTileset c)).1 h⟩
  · rintro ⟨φ,hφ,_,hu⟩
    have he : φ = psiRaw (decodeTileset c) := gnum_injective hφ
    rw [he] at hu
    exact (not_tileable_iff_unifiable (decodeTileset c)).2 hu

theorem code_reduction_all (c : TilesetCode) :
    (¬ codeTileable c) ↔ ∃ φ : Formula, gnum φ = reductionCode c ∧ Unifiable φ := by
  constructor
  · intro h
    exact ⟨psiRaw (decodeTileset c),rfl,(not_tileable_iff_unifiable (decodeTileset c)).1 h⟩
  · rintro ⟨φ,hφ,hu⟩
    have he : φ = psiRaw (decodeTileset c) := gnum_injective hφ
    rw [he] at hu
    exact (not_tileable_iff_unifiable (decodeTileset c)).2 hu

/-- Undecidability of the stated unification problem by the domino encoding,
    with both intermediate computability premises explicit.
    `hsource` is the complementary form of undecidability of the ordinary
    unseeded quadrant domino problem for the stated finite table coding. -/
theorem undecidable_from_domino
    (hsource : ¬ ComputablePred (fun c : TilesetCode => ¬ codeTileable c))
    (hmap : Computable reductionCode) : MainTheorem := by
  intro hdec
  apply hsource
  exact ComputablePred.computable_of_manyOneReducible
    ⟨reductionCode,hmap,code_reduction⟩ hdec

theorem undecidable_all_from_domino
    (hsource : ¬ ComputablePred (fun c : TilesetCode => ¬ codeTileable c))
    (hmap : Computable reductionCode) : MainTheoremAllFormulas := by
  intro hdec
  apply hsource
  exact ComputablePred.computable_of_manyOneReducible
    ⟨reductionCode,hmap,code_reduction_all⟩ hdec

end KDomino
