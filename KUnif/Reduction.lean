module

public import KUnif.Compression
public import KUnif.Countermodel

/-!
# The reduction is correct (Proposition 3.12)

* `exists_ground_unifier` (Lemmas 3.5 and 3.11): if `u ≈_P v`, then `Φ_{u,v}` has a unifier `σ`
  with `σ(p)` ground;
* `wordEq_iff_unifiable` (Proposition 3.12): for words `u, v` over the letters `0, …, k-1`,
  `u ≈_P v` iff `Φ_{u,v}` is unifiable;
* `onlyP_phiF`: `Φ_{u,v}` is a formula in the single variable `p`;
* `exists_ground_unifier_fin`, `prop_3_12`, `onlyP_phiFin`: the same for a presentation over
  the alphabet `Σ = Fin k` and the formula `phiFin`, the form used in the proof of
  Theorem 3.13; here the countermodel is the frame of Definition 3.3 for `Σ* / ≈_P`.
-/

@[expose] public section

namespace KUnif

open Formula

/-- **Lemmas 3.5 and 3.11.** If `u ≈_P v`, then `Φ_{u,v}` has a unifier `σ` with `σ(p)`
ground. -/
theorem exists_ground_unifier (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ)
    (hP : PresBelow k P) (hu : LettersBelow k u) (h : WordEq P u v) :
    ∃ σ : ℕ → Formula, Ground (σ 0) ∧ (phiF k P u v).subst σ ∈ K := by
  obtain ⟨θs, hθ, hfin⟩ := equations k P u v hP hu h
  refine lemma_3_11 k P u v θs hθ (mem_K_iff_valid.2 ?_)
  have hmap : θs.map (inst (axiomA k P (var 0))) = θs.map (axiomA k P) :=
    List.map_congr_left fun θ _ => inst_axiomA k P θ
  rwa [hmap] at hfin

/-- **Proposition 3.12.** For all words `u, v` over the letters `0, …, k-1` of a presentation
`P` over these letters, `u ≈_P v` iff `Φ_{u,v}` is unifiable. -/
theorem wordEq_iff_unifiable (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ)
    (hP : PresBelow k P) (hu : LettersBelow k u) (hv : LettersBelow k v) :
    WordEq P u v ↔ Unifiable (phiF k P u v) := by
  constructor
  · intro h
    obtain ⟨σ, -, hσ⟩ := exists_ground_unifier k P u v hP hu h
    exact ⟨σ, hσ⟩
  · intro h
    by_contra hne
    exact not_unifiable_of_not_wordEq k P u v hP hu hv hne h

/-! ### `Φ_{u,v}` is a formula in the single variable `p` -/

theorem subst_bigAnd (s : ℕ → Formula) :
    ∀ l : List Formula, (bigAnd l).subst s = bigAnd (l.map (Formula.subst s))
  | [] => rfl
  | [φ] => rfl
  | φ :: ψ :: l => by
      rw [bigAnd, subst_and, subst_bigAnd s (ψ :: l)]
      rfl

theorem subst_boxIt (s : ℕ → Formula) (φ : Formula) :
    ∀ n, (boxIt n φ).subst s = boxIt n (φ.subst s)
  | 0 => rfl
  | n + 1 => by simp [boxIt, subst_boxIt s φ n]

/-- `Φ_{u,v}` contains no variable other than `p`. -/
theorem onlyP_phiF (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ) :
    OnlyP (phiF k P u v) := by
  apply onlyP_of_subst_eq
  have hA : (axiomA k P (var 0)).subst (fun _ => var 0) = axiomA k P (var 0) :=
    inst_axiomA k P (var 0)
  have hU := (ground_hubF k).subst_eq (fun _ => var 0)
  have hT := (ground_targetD k u v).subst_eq (fun _ => var 0)
  simp only [phiF, thetaF, gammaF, subst_imp, subst_and, subst_bigAnd, List.map_map,
    Function.comp_def, subst_boxIt, hA, hU, hT, subst_var, Formula.neg, subst_bot]

/-! ### Presentations over the alphabet `Fin k` -/

/-- **Lemmas 3.5 and 3.11**, for `Σ = Fin k`: if `u ≈_P v`, then `Φ_{u,v}` has a unifier `σ`
with `σ(p)` ground. -/
theorem exists_ground_unifier_fin {k : ℕ} (P : List (List (Fin k) × List (Fin k)))
    (u v : List (Fin k)) (h : WordEq P u v) :
    ∃ σ : ℕ → Formula, Ground (σ 0) ∧ (phiFin P u v).subst σ ∈ K :=
  exists_ground_unifier k _ _ _ (presBelow_mapRules_val P) (lettersBelow_map_val u)
    ((wordEq_map_iff Fin.val_injective).2 h)

/-- **Proposition 3.12** for a finite presentation `⟨Σ | P⟩` with `Σ = Fin k`: for all words
`u, v ∈ Σ*`, `u ≈_P v` iff `Φ_{u,v}` is unifiable. -/
theorem prop_3_12 {k : ℕ} (P : List (List (Fin k) × List (Fin k))) (u v : List (Fin k)) :
    WordEq P u v ↔ Unifiable (phiFin P u v) := by
  constructor
  · intro h
    obtain ⟨σ, -, hσ⟩ := exists_ground_unifier_fin P u v h
    exact ⟨σ, hσ⟩
  · intro h
    by_contra hne
    exact not_unifiable_of_not_wordEq_fin P u v hne h

/-- `Φ_{u,v}` contains no variable other than `p`. -/
theorem onlyP_phiFin {k : ℕ} (P : List (List (Fin k) × List (Fin k))) (u v : List (Fin k)) :
    OnlyP (phiFin P u v) :=
  onlyP_phiF _ _ _ _

end KUnif
