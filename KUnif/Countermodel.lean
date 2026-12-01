module

public import KUnif.Semantics

/-!
# The countermodel (Definition 3.3, Lemma 3.4)

If `u ≉_P v`, then `Φ_{u,v}` is not unifiable (Lemma 3.4, `not_unifiable_of_not_wordEq_fin`
for a presentation over `Σ = Fin k`, and `not_unifiable_of_not_wordEq` for a presentation over
the letters `0, …, k-1`).

The frame of Definition 3.3 (`CWorld`, `CWorld.rel`), for the monoid `M = Σ*/≈_P` and `m = k + 3`:
the world `h` (`hub`), the elements `x ∈ M` (`elem x`), the worlds `c(x,a)` for `x ∈ M` and
`a ∈ Σ` (`edge x a`) and the path `z_m → ⋯ → z_0` (`chain i` is `z_i`, `i ≤ m`). The relation:
`x → c(x,a) → xā`, `z_{j+1} → z_j`, `h → x → h`, and `h → z_0`, `x → z_1`, `c(x,a) → z_{a+2}`
(the paper's `c(x,a_i) → z_{i+1}`), `ū → z_{k+2}`, and every world outside the path sees `z_m`.
`Φ_{u,v}` is false at `h` under every valuation (`CWorld.not_sat_phiFin`); by Fact 2.1 no
substitution instance of `Φ_{u,v}` is valid.

The frame is built for an arbitrary right action `act : M → Fin k → M` of the letters on a type
`M`; Lemma 3.4 uses the presented monoid (`wordSetoid`, `mAct`).
-/

@[expose] public section

namespace KUnif

open Formula

/-- `◇ⁿ⊤` holds at `x` iff some path of length `n` starts at `x`. -/
theorem sat_diaIt_top {W : Type*} {R : W → W → Prop} {V : ℕ → Set W} (n : ℕ) (x : W) :
    Sat R V x (diaIt n top) ↔ ∃ y, pathN R n x y := by
  rw [sat_diaIt]
  simp

/-! ### The frame of Definition 3.3 -/

/-- The worlds of the frame of Definition 3.3 for a monoid `M` and the alphabet `Σ = Fin k`:
`h` (`hub`), the elements of `M` (`elem`), the worlds `c(x,a)` for `x ∈ M` and `a ∈ Σ` (`edge`)
and the worlds `z_0, …, z_m`, `m = k + 3` (`chain`). -/
inductive CWorld (M : Type) (k : ℕ) : Type
  | hub : CWorld M k
  | elem : M → CWorld M k
  | edge : M → Fin k → CWorld M k
  | chain : Fin (k + 4) → CWorld M k

namespace CWorld

variable {M : Type} {k : ℕ}

/-- The relation `R*` of Definition 3.3, for the right action `act` of the letters on `M` and the
element `ub` (the paper's `ū`); `m = k + 3`. -/
def rel (act : M → Fin k → M) (ub : M) : CWorld M k → CWorld M k → Prop
  | hub, elem _ => True
  | hub, chain i => i.val = k + 3 ∨ i.val = 0
  | elem _, hub => True
  | elem w, edge w' _ => w' = w
  | elem w, chain i => i.val = k + 3 ∨ i.val = 1 ∨ (w = ub ∧ i.val = k + 2)
  | edge w a, elem w' => w' = act w a
  | edge _ a, chain i => i.val = k + 3 ∨ i.val = a.val + 2
  | chain i, chain j => i.val = j.val + 1
  | _, _ => False

variable {act : M → Fin k → M} {ub : M} {V : ℕ → Set (CWorld M k)}

theorem rel_hub_elem {w : M} : rel act ub hub (elem w) := trivial

theorem rel_elem_hub {w : M} : rel act ub (elem w) hub := trivial

theorem rel_elem_edge {w w' : M} {a : Fin k} : rel act ub (elem w) (edge w' a) ↔ w' = w :=
  Iff.rfl

theorem rel_edge_elem {w w' : M} {a : Fin k} : rel act ub (edge w a) (elem w') ↔ w' = act w a :=
  Iff.rfl

theorem rel_chain_iff {i : Fin (k + 4)} {x : CWorld M k} :
    rel act ub (chain i) x ↔ ∃ j : Fin (k + 4), i.val = j.val + 1 ∧ x = chain j := by
  cases x <;> simp [rel]

/-- `x` sees `z_j`. -/
def SeesZ (act : M → Fin k → M) (ub : M) (x : CWorld M k) (j : ℕ) : Prop :=
  ∃ i : Fin (k + 4), i.val = j ∧ rel act ub x (chain i)

theorem seesZ_hub {j : ℕ} : SeesZ act ub hub j ↔ j = k + 3 ∨ j = 0 := by
  constructor
  · rintro ⟨i, rfl, h⟩
    exact h
  · rintro (rfl | rfl)
    · exact ⟨⟨k + 3, by omega⟩, rfl, Or.inl rfl⟩
    · exact ⟨⟨0, by omega⟩, rfl, Or.inr rfl⟩

theorem seesZ_elem {w : M} {j : ℕ} :
    SeesZ act ub (elem w) j ↔ j = k + 3 ∨ j = 1 ∨ (w = ub ∧ j = k + 2) := by
  constructor
  · rintro ⟨i, rfl, h⟩
    exact h
  · rintro (rfl | rfl | ⟨rfl, rfl⟩)
    · exact ⟨⟨k + 3, by omega⟩, rfl, Or.inl rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨⟨k + 2, by omega⟩, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem seesZ_edge {w : M} {a : Fin k} {j : ℕ} :
    SeesZ act ub (edge w a) j ↔ j = k + 3 ∨ j = a.val + 2 := by
  constructor
  · rintro ⟨i, rfl, h⟩
    exact h
  · have ha := a.isLt
    rintro (rfl | rfl)
    · exact ⟨⟨k + 3, by omega⟩, rfl, Or.inl rfl⟩
    · exact ⟨⟨a.val + 2, by omega⟩, rfl, Or.inr rfl⟩

theorem seesZ_chain {i : Fin (k + 4)} {j : ℕ} : SeesZ act ub (chain i) j ↔ i.val = j + 1 := by
  constructor
  · rintro ⟨i', rfl, h⟩
    exact h
  · intro h
    have hi := i.isLt
    exact ⟨⟨j, by omega⟩, rfl, h⟩

/-! #### Where the formulas `β_j` and `μ_j` are true -/

/-- The paths from `z_i`. -/
theorem pathN_chain : ∀ (n : ℕ) (i : Fin (k + 4)) (y : CWorld M k),
    pathN (rel act ub) n (chain i) y ↔ ∃ j : Fin (k + 4), n + j.val = i.val ∧ y = chain j
  | 0, i, y => by
      rw [pathN_zero]
      constructor
      · rintro rfl
        exact ⟨i, by simp, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rw [show j = i from Fin.ext (by omega)]
  | n + 1, i, y => by
      rw [pathN_succ]
      constructor
      · rintro ⟨z, hz, hp⟩
        obtain ⟨j, hij, rfl⟩ := rel_chain_iff.1 hz
        obtain ⟨j', hj', rfl⟩ := (pathN_chain n j y).1 hp
        exact ⟨j', by omega, rfl⟩
      · rintro ⟨j', hj', rfl⟩
        have hi := i.isLt
        refine ⟨chain ⟨n + j'.val, by omega⟩,
          rel_chain_iff.2 ⟨⟨n + j'.val, by omega⟩, by simp only; omega, rfl⟩, ?_⟩
        exact (pathN_chain n _ _).2 ⟨j', rfl, rfl⟩

theorem exists_pathN_chain {n : ℕ} {i : Fin (k + 4)} :
    (∃ y, pathN (rel act ub) n (chain i) y) ↔ n ≤ i.val := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨j, hj, -⟩ := (pathN_chain n i y).1 hy
    omega
  · intro h
    have hi := i.isLt
    exact ⟨chain ⟨i.val - n, by omega⟩,
      (pathN_chain n i _).2 ⟨⟨i.val - n, by omega⟩, by simp only; omega, rfl⟩⟩

/-- The worlds outside the path lie on cycles: paths of every length start at them. -/
theorem pathN_main : ∀ (n : ℕ) (x : CWorld M k), (∀ i, x ≠ chain i) →
    ∃ y, pathN (rel act ub) n x y
  | 0, x, _ => ⟨x, rfl⟩
  | n + 1, x, hx => by
      cases x with
      | hub =>
          obtain ⟨y, hy⟩ := pathN_main n (elem ub) (by simp)
          exact ⟨y, elem ub, rel_hub_elem, hy⟩
      | elem w =>
          obtain ⟨y, hy⟩ := pathN_main n hub (by simp)
          exact ⟨y, hub, rel_elem_hub, hy⟩
      | edge w a =>
          obtain ⟨y, hy⟩ := pathN_main n (elem (act w a)) (by simp)
          exact ⟨y, elem (act w a), rel_edge_elem.2 rfl, hy⟩
      | chain i => exact absurd rfl (hx i)

/-- `β_j` is true exactly at `z_j`. -/
theorem sat_beta_iff {x : CWorld M k} {j : ℕ} :
    Sat (rel act ub) V x (beta j) ↔ ∃ i : Fin (k + 4), i.val = j ∧ x = chain i := by
  simp only [beta, sat_and, sat_neg, sat_diaIt_top]
  by_cases hx : ∃ i, x = chain i
  · obtain ⟨i, rfl⟩ := hx
    simp only [exists_pathN_chain, chain.injEq]
    constructor
    · intro h
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i', hi', rfl⟩
      omega
  · simp only [not_exists] at hx
    have h1 := pathN_main (act := act) (ub := ub) (j + 1) x hx
    constructor
    · rintro ⟨-, h⟩
      exact absurd h1 h
    · rintro ⟨i, -, rfl⟩
      exact absurd rfl (hx i)

/-- `◇β_j` is true exactly at the worlds that see `z_j`. -/
theorem sat_dia_beta {x : CWorld M k} {j : ℕ} :
    Sat (rel act ub) V x (dia (beta j)) ↔ SeesZ act ub x j := by
  rw [sat_dia]
  constructor
  · rintro ⟨y, hxy, hy⟩
    obtain ⟨i, hi, rfl⟩ := sat_beta_iff.1 hy
    exact ⟨i, hi, hxy⟩
  · rintro ⟨i, hi, hxi⟩
    exact ⟨chain i, hxi, sat_beta_iff.2 ⟨i, hi, rfl⟩⟩

theorem sat_mu_iff {x : CWorld M k} {j : ℕ} :
    Sat (rel act ub) V x (mu k j) ↔
      (∃ y, pathN (rel act ub) (k + 4) x y) ∧ SeesZ act ub x j ∧
        ∀ i < j, ¬ SeesZ act ub x i := by
  simp only [mu, sat_and, sat_diaIt_top, sat_dia_beta, sat_bigAnd, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, sat_neg]

theorem mu_hub {j : ℕ} : Sat (rel act ub) V hub (mu k j) ↔ j = 0 := by
  rw [sat_mu_iff, seesZ_hub]
  have hp := pathN_main (act := act) (ub := ub) (k + 4) hub (by simp)
  constructor
  · rintro ⟨-, h1, h2⟩
    by_contra hj
    exact h2 0 (by omega) (seesZ_hub.2 (Or.inr rfl))
  · rintro rfl
    exact ⟨hp, Or.inr rfl, fun i hi => absurd hi (by omega)⟩

theorem mu_elem {w : M} {j : ℕ} : Sat (rel act ub) V (elem w) (mu k j) ↔ j = 1 := by
  rw [sat_mu_iff, seesZ_elem]
  have hp := pathN_main (act := act) (ub := ub) (k + 4) (elem w) (by simp)
  constructor
  · rintro ⟨-, h1, h2⟩
    by_contra hj
    exact h2 1 (by rcases h1 with h | h | ⟨-, h⟩ <;> omega)
      (seesZ_elem.2 (Or.inr (Or.inl rfl)))
  · rintro rfl
    refine ⟨hp, Or.inr (Or.inl rfl), fun i hi h => ?_⟩
    rw [seesZ_elem] at h
    rcases h with h | h | ⟨-, h⟩ <;> omega

theorem mu_edge {w : M} {a : Fin k} {j : ℕ} :
    Sat (rel act ub) V (edge w a) (mu k j) ↔ j = a.val + 2 := by
  rw [sat_mu_iff, seesZ_edge]
  have hp := pathN_main (act := act) (ub := ub) (k + 4) (edge w a) (by simp)
  have ha := a.isLt
  constructor
  · rintro ⟨-, h1, h2⟩
    by_contra hj
    exact h2 (a.val + 2) (by rcases h1 with h | h <;> omega) (seesZ_edge.2 (Or.inr rfl))
  · rintro rfl
    refine ⟨hp, Or.inr rfl, fun i hi h => ?_⟩
    rw [seesZ_edge] at h
    rcases h with h | h <;> omega

/-- No `z_i` satisfies any `μ_j`: no path of length `m + 1` starts at `z_i`. -/
theorem not_sat_mu_chain {i : Fin (k + 4)} {j : ℕ} : ¬ Sat (rel act ub) V (chain i) (mu k j) := by
  intro h
  have h1 := exists_pathN_chain.1 (sat_mu_iff.1 h).1
  have h2 := i.isLt
  omega

/-- `μ₀` is true exactly at `h`. -/
theorem hubF_iff {x : CWorld M k} : Sat (rel act ub) V x (hubF k) ↔ x = hub := by
  rcases x with _ | w | ⟨w, a⟩ | i
  · simp [hubF, mu_hub]
  · simp [hubF, mu_elem]
  · constructor
    · intro h
      have := mu_edge.1 h
      omega
    · intro h
      cases h
  · simp only [reduceCtorEq, iff_false]
    exact not_sat_mu_chain

/-- `μ₁` is true exactly at the elements of `M`. -/
theorem cellF_iff {x : CWorld M k} : Sat (rel act ub) V x (cellF k) ↔ ∃ w, x = elem w := by
  rcases x with _ | w | ⟨w, a⟩ | i
  · simp [cellF, mu_hub]
  · simp [cellF, mu_elem]
  · constructor
    · intro h
      have := mu_edge.1 h
      omega
    · rintro ⟨_, h⟩
      cases h
  · simp only [reduceCtorEq, exists_false, iff_false]
    exact not_sat_mu_chain

/-- `δ = μ₁ ∧ ◇μ₀` is true exactly at the elements of `M`. -/
theorem deltaF_iff {x : CWorld M k} : Sat (rel act ub) V x (deltaF k) ↔ ∃ w, x = elem w := by
  simp only [deltaF, sat_and, sat_dia, cellF_iff, hubF_iff, exists_eq_right]
  constructor
  · exact fun h => h.1
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w, rfl⟩, rel_elem_hub⟩

/-- Among the successors of an element `w`, `μ_{a+2}` (`a < k`) is true exactly at `c(w,a)`. -/
theorem edgeF_succ {w : M} {a : ℕ} {x : CWorld M k} (ha : a < k) (hx : rel act ub (elem w) x) :
    Sat (rel act ub) V x (edgeF k a) ↔ x = edge w ⟨a, ha⟩ := by
  rcases x with _ | w' | ⟨w', b⟩ | i
  · constructor
    · intro h
      have := mu_hub.1 h
      omega
    · intro h
      cases h
  · exact absurd hx id
  · obtain rfl : w' = w := rel_elem_edge.1 hx
    rw [edgeF, mu_edge]
    constructor
    · intro h
      rw [show b = ⟨a, ha⟩ from Fin.ext (by simp only; omega)]
    · intro h
      simp only [edge.injEq, true_and] at h
      rw [h]
  · constructor
    · intro h
      exact absurd h not_sat_mu_chain
    · intro h
      cases h

/-- Among the elements, `χ = ◇β_{k+2}` is true exactly at `ū`. -/
theorem chiF_elem {w : M} : Sat (rel act ub) V (elem w) (chiF k) ↔ w = ub := by
  rw [chiF, sat_dia_beta, seesZ_elem]
  constructor
  · rintro (h | h | h)
    · omega
    · omega
    · exact h.1
  · rintro rfl
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-! #### The boxes `[w]` in the frame -/

/-- `h ⊨ □(δ → λ)` iff `x ⊨ λ` for every element `x` of `M`. -/
theorem tbox_hub {F : Formula} :
    Sat (rel act ub) V hub (tbox k F) ↔ ∀ w, Sat (rel act ub) V (elem w) F := by
  simp only [tbox, sat_box, sat_imp, deltaF_iff]
  constructor
  · intro h w
    exact h (elem w) rel_hub_elem ⟨w, rfl⟩
  · rintro h x - ⟨w, rfl⟩
    exact h w

/-- `x ⊨ [a]λ` iff `xā ⊨ λ`, for a letter `a < k`. -/
theorem lbox_elem {w : M} {a : ℕ} {F : Formula} (ha : a < k) :
    Sat (rel act ub) V (elem w) (lbox k a F) ↔
      Sat (rel act ub) V (elem (act w ⟨a, ha⟩)) F := by
  simp only [lbox, tbox, sat_box, sat_imp]
  constructor
  · intro h
    exact h (edge w ⟨a, ha⟩) (rel_elem_edge.2 rfl)
      ((edgeF_succ ha (rel_elem_edge.2 rfl)).2 rfl) (elem (act w ⟨a, ha⟩))
      (rel_edge_elem.2 rfl) (deltaF_iff.2 ⟨_, rfl⟩)
  · intro h x hx hE y hy hT
    obtain rfl := (edgeF_succ ha hx).1 hE
    obtain ⟨w', rfl⟩ := deltaF_iff.1 hT
    obtain rfl := rel_edge_elem.1 hy
    exact h

/-- `x ⊨ [r]λ` iff `x r̄ ⊨ λ`, for a word `r ∈ Σ*`. -/
theorem wbox_elem {F : Formula} :
    ∀ {r : List (Fin k)} {w : M},
      (Sat (rel act ub) V (elem w) (wbox k (r.map Fin.val) F) ↔
        Sat (rel act ub) V (elem (r.foldl act w)) F)
  | [], w => by simp [wbox]
  | a :: r, w => by
      change Sat _ _ _ (lbox k a.val (wbox k (r.map Fin.val) F)) ↔ _
      rw [lbox_elem a.isLt, wbox_elem]
      rfl

/-- `Φ_{u,v}` is false at `h` under every valuation, provided the defining relations hold in
the action and `u`, `v` act differently on `one`. -/
theorem not_sat_phiFin (one : M) {P : List (List (Fin k) × List (Fin k))} {u v : List (Fin k)}
    (heq : ∀ e ∈ P, ∀ w : M, e.1.foldl act w = e.2.foldl act w)
    (hne : v.foldl act one ≠ u.foldl act one) (V : ℕ → Set (CWorld M k)) :
    ¬ Sat (rel act (u.foldl act one)) V hub (phiFin P u v) := by
  simp only [phiFin, phiF, thetaF, sat_imp, sat_and, not_imp]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `Γ(p)`
    rw [sat_gammaF]
    simp only [hubF_iff]
    refine ⟨trivial, ?_, ?_⟩
    · rintro h r - - y - rfl
      exact h
    · rintro h r - - y - rfl
      exact h
  · -- `A_M(p)`
    simp only [axiomA, sat_and, sat_bigAnd, List.mem_map, List.mem_range]
    constructor
    · rintro φ ⟨e, he, rfl⟩
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      dsimp only
      rw [tbox_hub]
      intro w
      rw [sat_iff, wbox_elem, wbox_elem, heq e' he' w]
    · rintro φ ⟨a, ha, rfl⟩
      rw [sat_imp, tbox_hub, tbox_hub]
      intro h w
      rw [lbox_elem ha]
      exact h _
  · -- `D_{u,v}` fails at the element `one`
    simp only [targetD, tbox_hub, not_forall]
    refine ⟨one, ?_⟩
    rw [sat_iff, wbox_elem, wbox_elem, chiF_elem, chiF_elem]
    simpa using hne

end CWorld

/-! ### Lemma 3.4 -/

/-- **Lemma 3.4** (countermodel), for a presentation `⟨Σ | P⟩` with `Σ = Fin k`: if `u ≉_P v`,
then `Φ_{u,v}` is not unifiable. The frame is the frame of Definition 3.3 for `M = Σ*/≈_P`. -/
theorem not_unifiable_of_not_wordEq_fin {k : ℕ} (P : List (List (Fin k) × List (Fin k)))
    (u v : List (Fin k)) (h : ¬ WordEq P u v) : ¬ Unifiable (phiFin P u v) := by
  rw [unifiable_iff]
  rintro ⟨s, hs⟩
  have heq : ∀ e ∈ P, ∀ w : Quotient (wordSetoid P),
      e.1.foldl (mAct P) w = e.2.foldl (mAct P) w := by
    intro e he w
    induction w using Quotient.inductionOn with
    | h x =>
      rw [foldl_mAct, foldl_mAct]
      exact Quotient.sound (Relation.ReflTransGen.single (Or.inl ⟨x, [], e, he, by simp, by simp⟩))
  have hne : v.foldl (mAct P) (Quotient.mk (wordSetoid P) []) ≠
      u.foldl (mAct P) (Quotient.mk (wordSetoid P) []) := by
    rw [foldl_mAct, foldl_mAct, List.nil_append, List.nil_append]
    intro hvu
    exact h (wordEq_symm (Quotient.exact hvu))
  have h1 := hs (CWorld (Quotient (wordSetoid P)) k)
    (CWorld.rel (mAct P) (u.foldl (mAct P) (Quotient.mk (wordSetoid P) []))) (fun _ => ∅)
    CWorld.hub
  rw [sat_subst] at h1
  exact CWorld.not_sat_phiFin _ heq hne _ h1

/-- **Lemma 3.4** (countermodel), for a presentation over the letters `0, …, k-1`: if
`u ≉_P v`, then `Φ_{u,v}` is not unifiable. -/
theorem not_unifiable_of_not_wordEq (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ)
    (hP : PresBelow k P) (hu : LettersBelow k u) (hv : LettersBelow k v)
    (h : ¬ WordEq P u v) : ¬ Unifiable (phiF k P u v) := by
  obtain ⟨P', rfl⟩ := exists_fin_pres hP
  obtain ⟨u', rfl⟩ := exists_fin_word hu
  obtain ⟨v', rfl⟩ := exists_fin_word hv
  exact not_unifiable_of_not_wordEq_fin P' u' v'
    (fun h' => h ((wordEq_map_iff Fin.val_injective).2 h'))

end KUnif
