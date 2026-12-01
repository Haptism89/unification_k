module

public import KDomino.Canonical
public import KDomino.Negative

/-! # Closing the finite-obstruction and reduction obligations.
No modal compactness axiom or parameter is used. The generic compression lemma is proved in KUnif.Compression.
The undecidability of the ordinary unseeded domino problem and the effective
coding in Mathlib's computability framework remain separate obligations.
-/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

@[simp] theorem ground_B {n : ℕ} (D : Tileset n) {a : Formula} (ha : Ground a) :
    Ground (B D a) := by
  simp [B,bodyF,crF,clF,ha]

/-- The ground B-theory of the input tileset, including the test B(⊥). -/
def tests {n : ℕ} (D : Tileset n) : Set Formula :=
  {b | ∃ a : Formula, Ground a ∧ b = B D a}

theorem tests_ground {n : ℕ} (D : Tileset n) : GroundSet (tests D) := by
  rintro b ⟨a,ha,rfl⟩
  exact ground_B D ha

/-- Select the actual list of test arguments from a finite list in the theory.
    Membership, not equality of syntactic occurrences, is all that is needed. -/
theorem tests_preimage {n : ℕ} (D : Tileset n) : ∀ l : List Formula,
    (∀ b ∈ l, b ∈ tests D) →
      ∃ θs : List Formula, (∀ a ∈ θs, Ground a) ∧ θs.map (B D) = l
  | [], _ => ⟨[],by simp,rfl⟩
  | b :: l, h => by
      obtain ⟨a,ha,rfl⟩ := h b (by simp)
      obtain ⟨θs,hθ,hmap⟩ := tests_preimage D l
        (fun c hc => h c (List.mem_cons.2 (Or.inr hc)))
      refine ⟨a :: θs,?_,by simp [hmap]⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ha
      · exact hθ c hc

/-- Exact duality between finite satisfiability and an actual finite list of
    ground instances with K-valid negated conjunction. -/
theorem finitelySat_tests_iff {n : ℕ} (D : Tileset n) :
    FinitelySat (tests D) ↔ ¬ FiniteObstruction D := by
  classical
  constructor
  · intro hs hobs
    obtain ⟨θs,hθ,hvalid⟩ := hobs
    obtain ⟨W,R,V,x,hx⟩ := hs (θs.map (B D)) (by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hb
      exact ⟨a,hθ a ha,rfl⟩)
    exact hvalid W R V x ((sat_bigAnd x _).2 hx)
  · intro h l hl
    obtain ⟨θs,hθ,hmap⟩ := tests_preimage D l hl
    by_contra hn
    apply h
    refine ⟨θs,hθ,?_⟩
    intro W R V x hx
    apply hn
    refine ⟨W,R,V,x,?_⟩
    rw [← hmap]
    exact (sat_bigAnd x _).1 hx

/-- Every finitely satisfiable B-theory gives a tiling. The canonical
    construction is on Type, as required by the original KUnif.K. -/
theorem tileable_of_consistent_tests {n : ℕ} (D : Tileset n) (hn : 0 < n)
    (h : FinitelySat (tests D)) : D.Tileable := by
  obtain ⟨x,hx⟩ := can_extend (tests_ground D) h
  apply tileable_of_all_ground_tests D x (can_saturation (tileTag n) (ground_tileTag n))
  · intro w _
    exact label_partition n hn w
  · intro a ha
    exact (can_truth (B D a) (ground_B D ha) x).2 (hx ⟨a,ha,rfl⟩)

/-- The previously open positive premise, for nonempty input alphabets. -/
theorem obstruction_of_not_tileable {n : ℕ} (D : Tileset n) (hn : 0 < n)
    (h : ¬ D.Tileable) : FiniteObstruction D := by
  classical
  by_contra hnobs
  exact h (tileable_of_consistent_tests D hn ((finitelySat_tests_iff D).2 hnobs))

/-- The full reduction for the stronger raw-feedback one-variable variant.
    For n=0 the formula was defined to be ⊤. Neither direction is left as
    a premise. The proof script is a candidate until it compiles locally. -/
theorem domino_reduction {n : ℕ} (D : Tileset n) : MainReduction D := by
  by_cases hn : n = 0
  · subst n
    constructor
    · intro _
      exact empty_raw_unifiable D
    · intro _
      exact not_tileable_empty D
  · exact reduction_from_obligations D
      (obstruction_of_not_tileable D (Nat.pos_of_ne_zero hn)) (uniform_of_tiling D)

theorem not_tileable_iff_unifiable {n : ℕ} (D : Tileset n) :
    (¬ D.Tileable) ↔ Unifiable (psiRaw D) := domino_reduction D

/-- All input variables are the original p₀, and unifiers remain unrestricted. -/
theorem domino_reduction_one_variable {n : ℕ} (D : Tileset n) :
    OnlyP (psiRaw D) ∧ ((¬ D.Tileable) ↔ Unifiable (psiRaw D)) :=
  ⟨onlyP_psiRaw D,not_tileable_iff_unifiable D⟩

end KDomino
