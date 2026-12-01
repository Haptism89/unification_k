module

public import KDomino.Semantics

/-! # V8 §2.1: shared marker chain.
For arbitrary main-world graph and bit assignment, no marker points back
into the main graph. The original R and its ground semantics are reused.
-/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

abbrev MarkWorld (W : Type) (m : ℕ) := W ⊕ Fin (m + 1)

/-- The chain contains z₀,…,z_m. Every main world sees z_m and exactly the
    lower markers corresponding to its assigned bits. -/
def markRel {W : Type} {m : ℕ} (base : W → W → Prop) (bits : W → ℕ → Bool) :
    MarkWorld W m → MarkWorld W m → Prop
  | .inl x, .inl y => base x y
  | .inl x, .inr i => i.val = m ∨ (i.val < m ∧ bits x i.val = true)
  | .inr i, .inr j => i.val = j.val + 1
  | .inr _, .inl _ => False

section
variable {W : Type} {m : ℕ} {base : W → W → Prop} {bits : W → ℕ → Bool}
local notation "Rₘ" => markRel (m := m) base bits

/-- Exact paths from a marker are confined to the chain. -/
theorem marker_path : ∀ (k : ℕ) (i : Fin (m + 1)) (y : MarkWorld W m),
    pathN Rₘ k (Sum.inr i) y ↔
      ∃ j : Fin (m + 1), k + j.val = i.val ∧ y = Sum.inr j
  | 0, i, y => by
      rw [pathN_zero]
      constructor
      · rintro rfl
        exact ⟨i, by simp, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rw [show j = i from Fin.ext (by omega)]
  | k + 1, i, y => by
      rw [pathN_succ]
      constructor
      · rintro ⟨z, hz, hp⟩
        cases z with
        | inl z => exact False.elim hz
        | inr j =>
            obtain ⟨j', hj', rfl⟩ := (marker_path k j y).1 hp
            change i.val = j.val + 1 at hz
            exact ⟨j', by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hi := i.isLt
        let t : Fin (m + 1) := ⟨k + j.val, by omega⟩
        refine ⟨Sum.inr t, ?_, (marker_path k t _).2 ⟨j, rfl, rfl⟩⟩
        change i.val = t.val + 1
        dsimp [t]
        omega

theorem marker_path_exists (k : ℕ) (i : Fin (m + 1)) :
    (∃ y, pathN Rₘ k (Sum.inr i) y) ↔ k ≤ i.val := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨j, hj, _⟩ := (marker_path k i y).1 hy
    omega
  · intro h
    have hi := i.isLt
    let j : Fin (m + 1) := ⟨i.val - k, by omega⟩
    refine ⟨Sum.inr j, (marker_path k i _).2 ⟨j, ?_, rfl⟩⟩
    dsimp [j]
    omega

/-- Every main world has a path of each length ≤ m+1, through the high marker.
    No assumption about paths or cycles among the main worlds is needed. -/
theorem main_path_exists (x : W) (k : ℕ) (hk : k ≤ m + 1) :
    ∃ y, pathN Rₘ k (Sum.inl x) y := by
  cases k with
  | zero => exact ⟨Sum.inl x, rfl⟩
  | succ k =>
      let i : Fin (m + 1) := ⟨m, by omega⟩
      obtain ⟨y, hy⟩ := (marker_path_exists (base := base) (bits := bits) k i).2 (by
        dsimp [i]
        omega)
      exact ⟨y, (pathN_succ).2 ⟨Sum.inr i, Or.inl rfl, hy⟩⟩

variable (V : ℕ → Set (MarkWorld W m))

theorem sat_height (k : ℕ) (x : MarkWorld W m) :
    Sat Rₘ V x (diaIt k top) ↔ ∃ y, pathN Rₘ k x y := by
  rw [sat_diaIt]
  simp

theorem marker_beta (i : Fin (m + 1)) (j : ℕ) :
    Sat Rₘ V (Sum.inr i) (beta j) ↔ i.val = j := by
  simp only [beta, sat_and, sat_neg, sat_height, marker_path_exists]
  omega

theorem main_not_beta (x : W) (j : ℕ) (hj : j ≤ m) :
    ¬ Sat Rₘ V (Sum.inl x) (beta j) := by
  intro h
  have hp := main_path_exists (m := m) (base := base) (bits := bits) x (j + 1) (by omega)
  exact h.2 ((sat_height V (j + 1) (Sum.inl x)).2 hp)

theorem main_high (x : W) : Sat Rₘ V (Sum.inl x) (highF m) :=
  (sat_height V (m + 1) (Sum.inl x)).2
    (main_path_exists (base := base) (bits := bits) x (m + 1) (by omega))

theorem marker_not_high (i : Fin (m + 1)) : ¬ Sat Rₘ V (Sum.inr i) (highF m) := by
  intro h
  have hp := (marker_path_exists (base := base) (bits := bits) (m + 1) i).1
    ((sat_height V (m + 1) (Sum.inr i)).1 h)
  have hi := i.isLt
  omega

/-- The shared-marker realization of each bit. This is the semantic content
    of the binary coding, not merely a construction of a frame. -/
theorem realize_bit (x : W) (j : ℕ) (hj : j < m) :
    Sat Rₘ V (Sum.inl x) (bitF j) ↔ bits x j = true := by
  rw [bitF, sat_dia]
  constructor
  · rintro ⟨y, hxy, hy⟩
    cases y with
    | inl y => exact False.elim (main_not_beta V y j (by omega) hy)
    | inr i =>
        have hij := (marker_beta V i j).1 hy
        change i.val = m ∨ (i.val < m ∧ bits x i.val = true) at hxy
        rw [hij] at hxy
        rcases hxy with heq | hbit
        · omega
        · exact hbit.2
  · intro h
    let i : Fin (m + 1) := ⟨j, by omega⟩
    refine ⟨Sum.inr i, Or.inr ⟨hj, h⟩, (marker_beta V i j).2 rfl⟩

end
end KDomino
