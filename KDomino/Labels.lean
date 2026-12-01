module

public import KDomino.Extraction
public import Mathlib.Data.Nat.Bitwise

/-! # Exact binary marker labels (V8 §2.1).
The original residue-coded `labelF`, including its n=1 convention, is retained.
No extra primitive letter or assumption about a frame is introduced. -/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

/-- Read k bits, least significant first. -/
def bitNumber (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if b k then 2 ^ k + bitNumber b k else bitNumber b k

theorem bitNumber_lt (b : ℕ → Bool) : ∀ k, bitNumber b k < 2 ^ k
  | 0 => by simp [bitNumber]
  | k + 1 => by
      have ih := bitNumber_lt b k
      rw [bitNumber, pow_succ]
      split <;> omega

theorem bitNumber_testBit (b : ℕ → Bool) : ∀ k j, j < k → (bitNumber b k).testBit j = b j
  | 0, j, h => by omega
  | k + 1, j, h => by
      by_cases hj : j < k
      · have ih := bitNumber_testBit b k j hj
        rw [bitNumber]
        cases hb : b k with
        | false => simpa [hb] using ih
        | true => simpa [hb, Nat.testBit_two_pow_add_gt hj] using ih
      · have he : j = k := by omega
        subst j
        have hz := Nat.testBit_lt_two_pow (bitNumber_lt b k)
        rw [bitNumber]
        cases b k <;> simp [Nat.testBit_two_pow_add_eq, hz]

/-- Uniqueness of a number in [0,2^k) from its first k bits. -/
theorem small_number_eq {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j < k, a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact h j hj
  · have hkj : k ≤ j := by omega
    have hp : (2 : ℕ)^k ≤ 2^j := by
      exact Nat.pow_le_pow_right (by decide) hkj
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]

/-- The selected width covers every tile number, including the zero-width case. -/
theorem width_covers (n : ℕ) : n ≤ 2 ^ bitWidth n := by
  unfold bitWidth
  split
  · simp_all
  · have h := Nat.lt_log2_self (n := n - 1)
    omega

section
variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- An exact semantic characterization of the actual list-conjunction pattern. -/
theorem sat_patternF (k c : ℕ) (x : W) :
    Sat R V x (patternF k c) ↔
      ∀ j < k, (c.testBit j = true ↔ Sat R V x (bitF j)) := by
  classical
  rw [patternF, sat_bigAnd]
  constructor
  · intro h j hj
    have h' := h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    cases hb : c.testBit j <;> simp_all [literalF]
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    have hj' := h j (List.mem_range.1 hj)
    cases hb : c.testBit j <;> simp_all [literalF]

/-- A label is exactly a bounded bit code with the specified residue. -/
theorem sat_labelF (n : ℕ) (t : Fin n) (x : W) :
    Sat R V x (labelF n t) ↔ ∃ c : ℕ, c < 2 ^ bitWidth n ∧ c % n = t.val ∧
      ∀ j < bitWidth n, (c.testBit j = true ↔ Sat R V x (bitF j)) := by
  rw [labelF, sat_bigOr]
  constructor
  · rintro ⟨a, ha, hs⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    have hc' : c < 2 ^ bitWidth n ∧ c % n = t.val := by simpa using hc
    exact ⟨c, hc'.1, hc'.2, (sat_patternF _ _ x).1 hs⟩
  · rintro ⟨c, hbound, hres, hbits⟩
    refine ⟨patternF (bitWidth n) c, List.mem_map.2 ⟨c, ?_, rfl⟩,
      (sat_patternF _ _ x).2 hbits⟩
    simp [hbound, hres]

/-- V8's label partition holds at *every* world for n>0. -/
theorem label_partition (n : ℕ) (hn : 0 < n) (x : W) :
    ∃! t : Fin n, Sat R V x (labelF n t) := by
  classical
  let b : ℕ → Bool := fun j => decide (Sat R V x (bitF j))
  let c := bitNumber b (bitWidth n)
  let t : Fin n := ⟨c % n, Nat.mod_lt _ hn⟩
  have hc : c < 2 ^ bitWidth n := bitNumber_lt b _
  have hb (j : ℕ) (hj : j < bitWidth n) :
      c.testBit j = true ↔ Sat R V x (bitF j) := by
    rw [bitNumber_testBit b _ j hj]
    simp [b]
  refine ⟨t, (sat_labelF n t x).2 ⟨c, hc, rfl, hb⟩, ?_⟩
  intro u hu
  obtain ⟨d, hd, hres, hbits⟩ := (sat_labelF n u x).1 hu
  have he : d = c := small_number_eq hd hc (by
    intro j hj
    have hiff := (hbits j hj).trans (hb j hj).symm
    cases h₁ : d.testBit j <;> cases h₂ : c.testBit j <;> simp_all)
  apply Fin.ext
  change u.val = c % n
  rw [← he, hres]

/-- In a model with the prescribed bit pattern for a tile number, that exact
    number is its label. The premise states actual truth, not a free valuation. -/
theorem label_of_prescribed_bits {n : ℕ} (t : Fin n) (x : W)
    (h : ∀ j < bitWidth n, (t.val.testBit j = true ↔ Sat R V x (bitF j))) :
    Sat R V x (labelF n t) := by
  apply (sat_labelF n t x).2
  exact ⟨t.val, lt_of_lt_of_le t.isLt (width_covers n), Nat.mod_eq_of_lt t.isLt, h⟩

end
end KDomino
