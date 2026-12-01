module

public import KUnif.Reduction
public import Mathlib.Tactic.FinCases

/-!
# The nice presentation (Example 2.6)

`Σ = {a, b}`, with `a = 0` and `b = 1` in `Fin 2`, and `P = {ab = a, ba = b}`.

* `depthBound_nice`, `vdepth_axiomA_nice`: `L = 2`, `d = 5`, and the deepest occurrence of `p`
  in `A_M(p)` lies under five boxes;
* `head?_eq_of_wordEq`: steps preserve the first letter;
* `wordEq_abb_a`, `not_wordEq_ab_ba`: `abb ≈_P a` and `ab ≉_P ba`;
* `wordEq_head`, `three_elements`: every non-empty word is equivalent to its first letter, and
  the presented monoid has three elements;
* `unifiable_abb_a`, `not_unifiable_ab_ba`: `Φ_{abb,a}` is unifiable and `Φ_{ab,ba}` is not.
-/

@[expose] public section

namespace KUnif

namespace Nice

/-- The letter `a`. -/
abbrev a : Fin 2 := 0

/-- The letter `b`. -/
abbrev b : Fin 2 := 1

/-- The nice presentation `⟨a, b | ab = a, ba = b⟩`. -/
def nice : List (List (Fin 2) × List (Fin 2)) := [([a, b], [a]), ([b, a], [b])]

/-- `L = 2` and `d = max(3, 2L+1) = 5`. -/
theorem depthBound_nice :
    maxRelLen (mapRules Fin.val nice) = 2 ∧ depthBound (mapRules Fin.val nice) = 5 :=
  ⟨rfl, rfl⟩

/-- Every occurrence of `p` in `A_M(p)` has depth at most `5`, and some has depth `5`. -/
theorem vdepth_axiomA_nice :
    vdepth (axiomA 2 (mapRules Fin.val nice) (Formula.var 0)) = 5 := by
  decide

/-- A step preserves the first letter. -/
theorem head?_eq_of_step {x y : List (Fin 2)} (h : Step nice x y) : x.head? = y.head? := by
  obtain ⟨α, γ, e, he, rfl, rfl⟩ := h
  simp only [nice, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> cases α <;> rfl

/-- Equivalent words have the same first letter. -/
theorem head?_eq_of_wordEq {x y : List (Fin 2)} (h : WordEq nice x y) : x.head? = y.head? := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
      rcases hst with h | h
      · exact ih.trans (head?_eq_of_step h)
      · exact ih.trans (head?_eq_of_step h).symm

/-- `abb ≈_P ab ≈_P a`. -/
theorem wordEq_abb_a : WordEq nice [a, b, b] [a] := by
  have h₁ : Step nice [a, b, b] [a, b] := ⟨[], [b], ([a, b], [a]), by simp [nice], rfl, rfl⟩
  have h₂ : Step nice [a, b] [a] := ⟨[], [], ([a, b], [a]), by simp [nice], rfl, rfl⟩
  exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inl h₁)) (Or.inl h₂ :
    Step nice [a, b] [a] ∨ Step nice [a] [a, b])

/-- `ab ≉_P ba`: the first letters differ. -/
theorem not_wordEq_ab_ba : ¬ WordEq nice [a, b] [b, a] := fun h =>
  absurd (head?_eq_of_wordEq h) (by decide)

/-- A step by the relation `e ∈ P` in the context `α _ γ`. -/
theorem step_of (α γ : List (Fin 2)) {e : List (Fin 2) × List (Fin 2)} (he : e ∈ nice) :
    Step nice (α ++ e.1 ++ γ) (α ++ e.2 ++ γ) :=
  ⟨α, γ, e, he, rfl, rfl⟩

theorem mem_ab : (([a, b], [a]) : List (Fin 2) × List (Fin 2)) ∈ nice := by simp [nice]

theorem mem_ba : (([b, a], [b]) : List (Fin 2) × List (Fin 2)) ∈ nice := by simp [nice]

/-- Every word of length two is equivalent to its first letter, e.g. `aa ≈_P aba ≈_P ab ≈_P a`. -/
theorem wordEq_two (x c : Fin 2) : WordEq nice [x, c] [x] := by
  have ab : WordEq nice [a, b] [a] := Relation.ReflTransGen.single (Or.inl (step_of [] [] mem_ab))
  have ba : WordEq nice [b, a] [b] := Relation.ReflTransGen.single (Or.inl (step_of [] [] mem_ba))
  have aa : WordEq nice [a, a] [a] := by
    have h₁ : WordEq nice [a, a] [a, b, a] :=
      Relation.ReflTransGen.single (Or.inr (step_of [] [a] mem_ab))
    have h₂ : WordEq nice [a, b, a] [a, b] :=
      Relation.ReflTransGen.single (Or.inl (step_of [a] [] mem_ba))
    exact wordEq_trans h₁ (wordEq_trans h₂ ab)
  have bb : WordEq nice [b, b] [b] := by
    have h₁ : WordEq nice [b, b] [b, a, b] :=
      Relation.ReflTransGen.single (Or.inr (step_of [] [b] mem_ba))
    have h₂ : WordEq nice [b, a, b] [b, a] :=
      Relation.ReflTransGen.single (Or.inl (step_of [b] [] mem_ab))
    exact wordEq_trans h₁ (wordEq_trans h₂ ba)
  fin_cases x <;> fin_cases c
  · exact aa
  · exact ab
  · exact ba
  · exact bb

/-- Every non-empty word is equivalent to its first letter. -/
theorem wordEq_head (x : Fin 2) : ∀ w : List (Fin 2), WordEq nice (x :: w) [x]
  | [] => Relation.ReflTransGen.refl
  | c :: w => wordEq_trans (wordEq_append_right w (wordEq_two x c)) (wordEq_head x w)

/-- The presented monoid has three elements, the classes of `e`, `a` and `b`: every word is
equivalent to one of `e`, `a`, `b`, and no two of them are equivalent. -/
theorem three_elements :
    (∀ w : List (Fin 2), WordEq nice w [] ∨ WordEq nice w [a] ∨ WordEq nice w [b]) ∧
      ¬ WordEq nice [] [a] ∧ ¬ WordEq nice [] [b] ∧ ¬ WordEq nice [a] [b] := by
  refine ⟨fun w => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases w with _ | ⟨x, w⟩
    · exact Or.inl Relation.ReflTransGen.refl
    · fin_cases x
      · exact Or.inr (Or.inl (wordEq_head _ w))
      · exact Or.inr (Or.inr (wordEq_head _ w))
  · exact absurd (head?_eq_of_wordEq h) (by decide)
  · exact absurd (head?_eq_of_wordEq h) (by decide)
  · exact absurd (head?_eq_of_wordEq h) (by decide)

/-- `Φ_{abb,a}` is unifiable. -/
theorem unifiable_abb_a : Unifiable (phiFin nice [a, b, b] [a]) :=
  (prop_3_12 nice _ _).1 wordEq_abb_a

/-- `Φ_{ab,ba}` is not unifiable. -/
theorem not_unifiable_ab_ba : ¬ Unifiable (phiFin nice [a, b] [b, a]) := fun h =>
  not_wordEq_ab_ba ((prop_3_12 nice _ _).2 h)

end Nice

end KUnif
