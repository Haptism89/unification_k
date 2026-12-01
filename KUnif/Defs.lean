module

public import KUnif.Basic
public import KUnif.Presentation

/-!
# The reduction: definitions (Section 3, Definitions 3.1, 3.2 and 3.8)

A finite presentation `⟨Σ | P⟩` is given by the number `k` of letters, the letters being the
numbers `0, …, k-1`, and a list `P` of defining relations over these letters (`PresBelow k P`).
The letter `a_i` of the paper (`1 ≤ i ≤ k`) is the number `i - 1` here. For words `u, v` the
paper defines the formula `Φ_{u,v}` in the single variable `p`, and proves that `u ≈_P v` iff
`Φ_{u,v}` is unifiable (Proposition 3.12, `wordEq_iff_unifiable` in `KUnif/Reduction.lean`).

Notation of the paper and names here, with `m = k + 3`:
* `β_j` = `beta j`, `μ_j` = `mu k j`; `μ₀` = `hubF k`, `μ₁` = `cellF k`, and for the letter
  `a` (the paper's `a_{a+1}`) `μ_{a+2}` = `edgeF k a`;
* `δ = μ₁ ∧ ◇μ₀` = `deltaF k`, `χ = ◇β_{k+2}` = `chiF k`;
* `□(δ → λ)` = `tbox k λ`, `[a]λ` = `lbox k a λ`, `[w]λ` = `wbox k w λ` (Definition 3.1);
* `A_M(p)` = `axiomA k P p`, `Γ(p)` = `gammaF (hubF k) d p`, `D_{u,v}` = `targetD k u v`,
  `Φ_{u,v}` = `phiF k P u v`, with `L` = `maxRelLen P` and `d = max(3, 2L+1)` = `depthBound P`
  (Definition 3.2);
* the depth of the occurrences of the variables (Definition 3.8): `vdepth φ` is the largest
  depth of an occurrence of a variable in `φ`, so every occurrence has depth at most `n` iff
  `vdepth φ ≤ n`.

Finite conjunctions and disjunctions are `bigAnd` and `bigOr`: `⋀ [φ₁, …, φₙ] = φ₁ ∧ (… ∧ φₙ)` and
`⋁ [φ₁, …, φₙ] = φ₁ ∨ (… ∨ φₙ)`; as in the paper, the empty conjunction is `⊤` and the empty
disjunction is `⊥`.
-/

@[expose] public section

namespace KUnif

open Formula

/-! ### Ground formulas, occurrence depth, instances -/

/-- `φ` contains a variable. -/
def hasVar : Formula → Bool
  | .var _ => true
  | .top => false
  | .bot => false
  | .and φ ψ => hasVar φ || hasVar ψ
  | .or φ ψ => hasVar φ || hasVar ψ
  | .imp φ ψ => hasVar φ || hasVar ψ
  | .box φ => hasVar φ

/-- `φ` is ground: it contains no variable. -/
def Ground (φ : Formula) : Prop := hasVar φ = false

/-- The depth of the occurrences of the variables of `φ` (Definition 3.8): the largest number of
boxes (diamonds included) in whose scope an occurrence of a variable lies, and `0` if `φ` is
ground. -/
def vdepth : Formula → ℕ
  | .var _ => 0
  | .top => 0
  | .bot => 0
  | .and φ ψ => max (vdepth φ) (vdepth ψ)
  | .or φ ψ => max (vdepth φ) (vdepth ψ)
  | .imp φ ψ => max (vdepth φ) (vdepth ψ)
  | .box φ => if hasVar φ then vdepth φ + 1 else 0

/-- The instance `A(ψ)`: every variable of `A` is replaced by `ψ`. For a formula `A(p)` in the
single variable `p` this is the paper's `A(ψ)`. -/
def inst (A ψ : Formula) : Formula := A.subst fun _ => ψ

/-- Finite conjunction: `⋀ [φ₁, …, φₙ] = φ₁ ∧ (… ∧ φₙ)`, and `⋀ [] = ⊤`. -/
def bigAnd : List Formula → Formula
  | [] => top
  | [φ] => φ
  | φ :: ψ :: l => and φ (bigAnd (ψ :: l))

/-- Finite disjunction: `⋁ [φ₁, …, φₙ] = φ₁ ∨ (… ∨ φₙ)`, and `⋁ [] = ⊥`. -/
def bigOr : List Formula → Formula
  | [] => bot
  | [φ] => φ
  | φ :: ψ :: l => or φ (bigOr (ψ :: l))

/-- `□ⁿ φ`. -/
def boxIt : ℕ → Formula → Formula
  | 0, φ => φ
  | n + 1, φ => box (boxIt n φ)

/-- `◇ⁿ φ`. -/
def diaIt : ℕ → Formula → Formula
  | 0, φ => φ
  | n + 1, φ => dia (diaIt n φ)

/-! ### Definition 3.1: the auxiliary formulas, `m = k + 3` -/

/-- `β_j = ◇ʲ⊤ ∧ ¬◇ʲ⁺¹⊤`: the longest path from the world has length `j`. -/
def beta (j : ℕ) : Formula := and (diaIt j top) (neg (diaIt (j + 1) top))

/-- `μ_j = ◇^{m+1}⊤ ∧ ◇β_j ∧ ⋀_{i<j} ¬◇β_i`, with `m + 1 = k + 4`. -/
def mu (k j : ℕ) : Formula :=
  and (diaIt (k + 4) top)
    (and (dia (beta j)) (bigAnd ((List.range j).map fun i => neg (dia (beta i)))))

/-- `μ₀`; in the frame of Definition 3.3 it is true exactly at `h`. -/
def hubF (k : ℕ) : Formula := mu k 0

/-- `μ₁`; in the frame of Definition 3.3 it is true exactly at the elements of `M`. -/
def cellF (k : ℕ) : Formula := mu k 1

/-- `μ_{a+2}` for the letter `a` (the paper's `μ_{i+1}` for the letter `a_i`, `i = a + 1`). -/
def edgeF (k a : ℕ) : Formula := mu k (a + 2)

/-- `χ = ◇β_{k+2}`. -/
def chiF (k : ℕ) : Formula := dia (beta (k + 2))

/-- `δ = μ₁ ∧ ◇μ₀`. -/
def deltaF (k : ℕ) : Formula := and (cellF k) (dia (hubF k))

/-- `□(δ → λ)`. -/
def tbox (k : ℕ) (F : Formula) : Formula := box (imp (deltaF k) F)

/-- `[a]λ = □(μ_{a+2} → □(δ → λ))` for the letter `a`. -/
def lbox (k a : ℕ) (F : Formula) : Formula := box (imp (edgeF k a) (tbox k F))

/-- `[a₁⋯a_q]λ = [a₁]⋯[a_q]λ` and `[e]λ = λ`. -/
def wbox (k : ℕ) (w : List ℕ) (F : Formula) : Formula := w.foldr (lbox k) F

/-! ### Definition 3.2: the translation -/

/-- `A_M(p) = ⋀_{(r,s)∈P} □(δ → ([r]p ↔ [s]p)) ∧ ⋀_{a∈Σ} (□(δ → p) → □(δ → [a]p))`. -/
def axiomA (k : ℕ) (P : List (List ℕ × List ℕ)) (p : Formula) : Formula :=
  and (bigAnd (P.map fun e => tbox k (iff (wbox k e.1 p) (wbox k e.2 p))))
    (bigAnd ((List.range k).map fun a => imp (tbox k p) (tbox k (lbox k a p))))

/-- `D_{u,v} = □(δ → ([u]χ ↔ [v]χ))` with `χ = ◇β_{k+2}`. -/
def targetD (k : ℕ) (u v : List ℕ) : Formula :=
  tbox k (iff (wbox k u (chiF k)) (wbox k v (chiF k)))

/-- `Γ(p) = μ₀ ∧ ⋀_{l=1}^{2d+2} ((p → □^l(μ₀ → p)) ∧ (¬p → □^l(μ₀ → ¬p)))`, written for an
arbitrary formula `Uf` in place of `μ₀`. -/
def gammaF (Uf : Formula) (d : ℕ) (p : Formula) : Formula :=
  and Uf (bigAnd ((List.range (2 * d + 2)).map fun r =>
    and (imp p (boxIt (r + 1) (imp Uf p))) (imp (neg p) (boxIt (r + 1) (imp Uf (neg p))))))

/-- `L`: the largest length of a word occurring in `P`, and `0` if `P` is empty. -/
def maxRelLen (P : List (List ℕ × List ℕ)) : ℕ :=
  P.foldr (fun e acc => max (max e.1.length e.2.length) acc) 0

/-- `d = max(3, 2L+1)`. -/
def depthBound (P : List (List ℕ × List ℕ)) : ℕ := max 3 (1 + 2 * maxRelLen P)

/-- The antecedent `Γ(p) ∧ A_M(p)` of `Φ_{u,v}`, with `p = p₀`. -/
def thetaF (k : ℕ) (P : List (List ℕ × List ℕ)) : Formula :=
  and (gammaF (hubF k) (depthBound P) (var 0)) (axiomA k P (var 0))

/-- `Φ_{u,v} = (Γ(p) ∧ A_M(p)) → D_{u,v}`. -/
def phiF (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ) : Formula :=
  imp (thetaF k P) (targetD k u v)

/-! ### Words over the letters `0, …, k-1` -/

/-- All letters of `w` are among the `k` letters `0, …, k-1`. -/
def LettersBelow (k : ℕ) (w : List ℕ) : Prop := ∀ a ∈ w, a < k

/-- `P` is a presentation over the `k` letters `0, …, k-1`. -/
def PresBelow (k : ℕ) (P : List (List ℕ × List ℕ)) : Prop :=
  ∀ e ∈ P, LettersBelow k e.1 ∧ LettersBelow k e.2

/-- The letters of a word over `Fin k`, as numbers, are below `k`. -/
theorem lettersBelow_map_val {k : ℕ} (w : List (Fin k)) : LettersBelow k (w.map Fin.val) := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact b.isLt

theorem presBelow_mapRules_val {k : ℕ} (P : List (List (Fin k) × List (Fin k))) :
    PresBelow k (mapRules Fin.val P) := by
  intro e he
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
  exact ⟨lettersBelow_map_val _, lettersBelow_map_val _⟩

/-- A word over the letters `0, …, k-1` is a word over `Fin k`. -/
theorem exists_fin_word {k : ℕ} : ∀ {w : List ℕ}, LettersBelow k w →
    ∃ w' : List (Fin k), w'.map Fin.val = w
  | [], _ => ⟨[], rfl⟩
  | a :: w, h => by
      obtain ⟨w', hw'⟩ := exists_fin_word (k := k) (w := w)
        (fun b hb => h b (List.mem_cons_of_mem _ hb))
      exact ⟨⟨a, h a List.mem_cons_self⟩ :: w', by simp [hw']⟩

/-- A presentation over the letters `0, …, k-1` is a presentation over `Fin k`. -/
theorem exists_fin_pres {k : ℕ} : ∀ {P : List (List ℕ × List ℕ)}, PresBelow k P →
    ∃ P' : List (List (Fin k) × List (Fin k)), mapRules Fin.val P' = P
  | [], _ => ⟨[], rfl⟩
  | e :: P, h => by
      obtain ⟨P', hP'⟩ := exists_fin_pres (k := k) (P := P)
        (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      obtain ⟨r, hr⟩ := exists_fin_word (h e List.mem_cons_self).1
      obtain ⟨s, hs⟩ := exists_fin_word (h e List.mem_cons_self).2
      refine ⟨(r, s) :: P', ?_⟩
      simp only [mapRules, List.map_cons] at hP' ⊢
      rw [hP', hr, hs]

/-- `Φ_{u,v}` for a presentation `⟨Σ | P⟩` with `Σ = Fin k`: the letter `a_i` of the paper is
`i - 1 : Fin k`. -/
def phiFin {k : ℕ} (P : List (List (Fin k) × List (Fin k))) (u v : List (Fin k)) : Formula :=
  phiF k (mapRules Fin.val P) (u.map Fin.val) (v.map Fin.val)

end KUnif
