module

public import KUnif.Defs

/-!
# Truth conditions of the defined connectives

Kripke truth conditions for the abbreviations of `KUnif/Defs.lean`: paths of a given length,
finite conjunctions and disjunctions, iterated boxes and diamonds, and `Γ`; ground formulas are
unchanged by substitutions and their truth value does not depend on the valuation.
-/

@[expose] public section

namespace KUnif

open Formula

/-! ### Paths -/

/-- `pathN R n x y`: there is an `R`-path of length `n` from `x` to `y`. -/
def pathN {W : Type*} (R : W → W → Prop) : ℕ → W → W → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, R x z ∧ pathN R n z y

theorem pathN_zero {W : Type*} {R : W → W → Prop} {x y : W} : pathN R 0 x y ↔ x = y := Iff.rfl

theorem pathN_succ {W : Type*} {R : W → W → Prop} {n : ℕ} {x y : W} :
    pathN R (n + 1) x y ↔ ∃ z, R x z ∧ pathN R n z y := Iff.rfl

theorem pathN_one {W : Type*} {R : W → W → Prop} {x y : W} : pathN R 1 x y ↔ R x y := by
  simp [pathN]

theorem pathN_add {W : Type*} {R : W → W → Prop} :
    ∀ (m n : ℕ) {x z : W}, pathN R (m + n) x z ↔ ∃ y, pathN R m x y ∧ pathN R n y z
  | 0, n, x, z => by simp [pathN]
  | m + 1, n, x, z => by
      rw [show m + 1 + n = (m + n) + 1 by omega]
      simp only [pathN_succ, pathN_add m n]
      constructor
      · rintro ⟨w, hxw, y, hwy, hyz⟩
        exact ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
      · rintro ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
        exact ⟨w, hxw, y, hwy, hyz⟩

/-- A path of length `n + 1` ends with an `R`-step. -/
theorem pathN_succ' {W : Type*} {R : W → W → Prop} {n : ℕ} {x z : W} :
    pathN R (n + 1) x z ↔ ∃ y, pathN R n x y ∧ R y z := by
  rw [pathN_add n 1]
  simp [pathN_one]

section Truth

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

@[simp] theorem sat_bigAnd (w : W) :
    ∀ l : List Formula, Sat R V w (bigAnd l) ↔ ∀ φ ∈ l, Sat R V w φ
  | [] => by simp [bigAnd]
  | [φ] => by simp [bigAnd]
  | φ :: ψ :: l => by
      rw [bigAnd, sat_and, sat_bigAnd w (ψ :: l)]
      simp

@[simp] theorem sat_bigOr (w : W) :
    ∀ l : List Formula, Sat R V w (bigOr l) ↔ ∃ φ ∈ l, Sat R V w φ
  | [] => by simp [bigOr]
  | [φ] => by simp [bigOr]
  | φ :: ψ :: l => by
      rw [bigOr, sat_or, sat_bigOr w (ψ :: l)]
      simp

theorem sat_diaIt (φ : Formula) :
    ∀ (n : ℕ) (w : W), Sat R V w (diaIt n φ) ↔ ∃ y, pathN R n w y ∧ Sat R V y φ
  | 0, w => by simp [diaIt, pathN]
  | n + 1, w => by
      simp only [diaIt, sat_dia, sat_diaIt φ n, pathN_succ]
      constructor
      · rintro ⟨z, hwz, y, hzy, hy⟩
        exact ⟨y, ⟨z, hwz, hzy⟩, hy⟩
      · rintro ⟨y, ⟨z, hwz, hzy⟩, hy⟩
        exact ⟨z, hwz, y, hzy, hy⟩

theorem sat_boxIt (φ : Formula) :
    ∀ (n : ℕ) (w : W), Sat R V w (boxIt n φ) ↔ ∀ y, pathN R n w y → Sat R V y φ
  | 0, w => by simp [boxIt, pathN]
  | n + 1, w => by
      simp only [boxIt, sat_box, sat_boxIt φ n, pathN_succ]
      constructor
      · rintro h y ⟨z, hwz, hzy⟩
        exact h z hwz y hzy
      · intro h z hwz y hzy
        exact h y ⟨z, hwz, hzy⟩

/-- Truth of `Γ`: `Γ(F)` holds at `w` iff `Uf` holds at `w` and every world satisfying `Uf` that is
reached from `w` in `1, …, 2d+2` steps agrees with `w` on `F`. -/
theorem sat_gammaF (Uf : Formula) (d : ℕ) (F : Formula) (w : W) :
    Sat R V w (gammaF Uf d F) ↔ Sat R V w Uf ∧
      (Sat R V w F → ∀ r, 1 ≤ r → r ≤ 2 * (d + 1) → ∀ y, pathN R r w y → Sat R V y Uf →
        Sat R V y F) ∧
      (¬ Sat R V w F → ∀ r, 1 ≤ r → r ≤ 2 * (d + 1) → ∀ y, pathN R r w y → Sat R V y Uf →
        ¬ Sat R V y F) := by
  simp only [gammaF, sat_and, sat_bigAnd, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨hU, h⟩
    refine ⟨hU, fun hp r hr1 hr2 y hy hUy => ?_, fun hp r hr1 hr2 y hy hUy => ?_⟩
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have := h _ ⟨r', by omega, rfl⟩
      simp only [sat_and, sat_imp, sat_neg, sat_boxIt] at this
      exact this.1 hp y hy hUy
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have := h _ ⟨r', by omega, rfl⟩
      simp only [sat_and, sat_imp, sat_neg, sat_boxIt] at this
      exact this.2 hp y hy hUy
  · rintro ⟨hU, h1, h2⟩
    refine ⟨hU, ?_⟩
    rintro φ ⟨r, hr, rfl⟩
    simp only [sat_and, sat_imp, sat_neg, sat_boxIt]
    exact ⟨fun hp y hy hUy => h1 hp (r + 1) (by omega) (by omega) y hy hUy,
      fun hp y hy hUy => h2 hp (r + 1) (by omega) (by omega) y hy hUy⟩

end Truth

/-! ### Ground formulas -/

theorem subst_of_hasVar_false (s : ℕ → Formula) :
    ∀ φ : Formula, hasVar φ = false → φ.subst s = φ
  | .var _, h => by simp [hasVar] at h
  | .top, _ => rfl
  | .bot, _ => rfl
  | .and φ ψ, h => by
      simp only [hasVar, Bool.or_eq_false_iff] at h
      simp [subst_of_hasVar_false s φ h.1, subst_of_hasVar_false s ψ h.2]
  | .or φ ψ, h => by
      simp only [hasVar, Bool.or_eq_false_iff] at h
      simp [subst_of_hasVar_false s φ h.1, subst_of_hasVar_false s ψ h.2]
  | .imp φ ψ, h => by
      simp only [hasVar, Bool.or_eq_false_iff] at h
      simp [subst_of_hasVar_false s φ h.1, subst_of_hasVar_false s ψ h.2]
  | .box φ, h => by
      simp only [hasVar] at h
      simp [subst_of_hasVar_false s φ h]

/-- A ground formula is unchanged by every substitution. -/
theorem Ground.subst_eq {φ : Formula} (h : Ground φ) (s : ℕ → Formula) : φ.subst s = φ :=
  subst_of_hasVar_false s φ h

theorem Ground.inst_eq {φ : Formula} (h : Ground φ) (σ : Formula) : inst φ σ = φ :=
  h.subst_eq _

/-- The truth value of a ground formula does not depend on the valuation. -/
theorem Ground.sat_iff {φ : Formula} (h : Ground φ) {W : Type*} {R : W → W → Prop}
    (V V' : ℕ → Set W) (w : W) : Sat R V w φ ↔ Sat R V' w φ := by
  induction φ generalizing w with
  | var n => simp [Ground, hasVar] at h
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ =>
      simp only [Ground, hasVar, Bool.or_eq_false_iff] at h
      exact and_congr (ihφ h.1 w) (ihψ h.2 w)
  | or φ ψ ihφ ihψ =>
      simp only [Ground, hasVar, Bool.or_eq_false_iff] at h
      exact or_congr (ihφ h.1 w) (ihψ h.2 w)
  | imp φ ψ ihφ ihψ =>
      simp only [Ground, hasVar, Bool.or_eq_false_iff] at h
      exact imp_congr (ihφ h.1 w) (ihψ h.2 w)
  | box φ ih =>
      simp only [Ground, hasVar] at h
      exact forall_congr' fun v => imp_congr_right fun _ => ih h v

@[simp] theorem ground_bot : Ground bot := rfl
@[simp] theorem ground_top : Ground top := rfl

@[simp] theorem ground_and {φ ψ : Formula} : Ground (and φ ψ) ↔ Ground φ ∧ Ground ψ := by
  simp [Ground, hasVar]
@[simp] theorem ground_or {φ ψ : Formula} : Ground (or φ ψ) ↔ Ground φ ∧ Ground ψ := by
  simp [Ground, hasVar]
@[simp] theorem ground_imp {φ ψ : Formula} : Ground (imp φ ψ) ↔ Ground φ ∧ Ground ψ := by
  simp [Ground, hasVar]
@[simp] theorem ground_box {φ : Formula} : Ground (box φ) ↔ Ground φ := by
  simp [Ground, hasVar]
@[simp] theorem ground_neg {φ : Formula} : Ground (neg φ) ↔ Ground φ := by
  simp [neg]
@[simp] theorem ground_dia {φ : Formula} : Ground (dia φ) ↔ Ground φ := by
  simp [dia]
@[simp] theorem ground_iff {φ ψ : Formula} : Ground (iff φ ψ) ↔ Ground φ ∧ Ground ψ := by
  simp [iff, and_comm]
@[simp] theorem not_ground_var (n : ℕ) : ¬ Ground (var n) := by simp [Ground, hasVar]

@[simp] theorem ground_bigAnd : ∀ {l : List Formula}, Ground (bigAnd l) ↔ ∀ φ ∈ l, Ground φ
  | [] => by simp [bigAnd]
  | [φ] => by simp [bigAnd]
  | φ :: ψ :: l => by
      rw [bigAnd, ground_and, ground_bigAnd (l := ψ :: l)]
      simp

@[simp] theorem ground_bigOr : ∀ {l : List Formula}, Ground (bigOr l) ↔ ∀ φ ∈ l, Ground φ
  | [] => by simp [bigOr]
  | [φ] => by simp [bigOr]
  | φ :: ψ :: l => by
      rw [bigOr, ground_or, ground_bigOr (l := ψ :: l)]
      simp

@[simp] theorem ground_diaIt {φ : Formula} : ∀ {n : ℕ}, Ground (diaIt n φ) ↔ Ground φ
  | 0 => by simp [diaIt]
  | n + 1 => by simp [diaIt, ground_diaIt]

@[simp] theorem ground_boxIt {φ : Formula} : ∀ {n : ℕ}, Ground (boxIt n φ) ↔ Ground φ
  | 0 => by simp [boxIt]
  | n + 1 => by simp [boxIt, ground_boxIt]

@[simp] theorem ground_beta (j : ℕ) : Ground (beta j) := by simp [beta]
@[simp] theorem ground_mu (k j : ℕ) : Ground (mu k j) := by simp [mu]
@[simp] theorem ground_hubF (k : ℕ) : Ground (hubF k) := ground_mu k 0
@[simp] theorem ground_cellF (k : ℕ) : Ground (cellF k) := ground_mu k 1
@[simp] theorem ground_edgeF (k a : ℕ) : Ground (edgeF k a) := ground_mu k (a + 2)
@[simp] theorem ground_chiF (k : ℕ) : Ground (chiF k) := by simp [chiF]
@[simp] theorem ground_deltaF (k : ℕ) : Ground (deltaF k) := by simp [deltaF]

@[simp] theorem ground_tbox {k : ℕ} {F : Formula} : Ground (tbox k F) ↔ Ground F := by
  simp [tbox]
@[simp] theorem ground_lbox {k a : ℕ} {F : Formula} : Ground (lbox k a F) ↔ Ground F := by
  simp [lbox]
@[simp] theorem ground_wbox {k : ℕ} {F : Formula} : ∀ {w : List ℕ}, Ground (wbox k w F) ↔ Ground F
  | [] => by simp [wbox]
  | a :: w => by
      have := ground_wbox (k := k) (F := F) (w := w)
      simp only [wbox, List.foldr_cons] at this ⊢
      simp [this]

@[simp] theorem ground_targetD (k : ℕ) (u v : List ℕ) : Ground (targetD k u v) := by
  simp [targetD]

/-! ### Instances and validity -/

@[simp] theorem inst_var (n : ℕ) (σ : Formula) : inst (var n) σ = σ := rfl

end KUnif
