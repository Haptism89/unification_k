module

public import KUnif.Statement

/-!
# Formulas and Kripke semantics: basic facts

* simp lemmas for substitution and truth;
* Fact 2.1 (substitution): `sat_subst`;
* `Valid φ`: validity in every frame `⟨W, R⟩` with `W : Type`, the empty type included;
  `mem_K_iff_valid`: `φ ∈ K ↔ Valid φ`, since every formula is valid in the empty frame;
* `unifiable_iff`: `φ` is unifiable iff some instance `φ.subst s` is valid;
* the variables of a substitution instance, and formulas in the single variable `p`.
-/

@[expose] public section

namespace KUnif

open Formula

namespace Formula

@[simp] theorem subst_var (s : ℕ → Formula) (n : ℕ) : (var n).subst s = s n := rfl
@[simp] theorem subst_top (s : ℕ → Formula) : top.subst s = top := rfl
@[simp] theorem subst_bot (s : ℕ → Formula) : bot.subst s = bot := rfl
@[simp] theorem subst_and (s : ℕ → Formula) (φ ψ : Formula) :
    (and φ ψ).subst s = and (φ.subst s) (ψ.subst s) := rfl
@[simp] theorem subst_or (s : ℕ → Formula) (φ ψ : Formula) :
    (or φ ψ).subst s = or (φ.subst s) (ψ.subst s) := rfl
@[simp] theorem subst_imp (s : ℕ → Formula) (φ ψ : Formula) :
    (imp φ ψ).subst s = imp (φ.subst s) (ψ.subst s) := rfl
@[simp] theorem subst_box (s : ℕ → Formula) (φ : Formula) :
    (box φ).subst s = box (φ.subst s) := rfl

/-- The variables of `σ(φ)` are the variables of the formulas `σ n` for the variables `pₙ`
of `φ`. -/
theorem mem_vars_subst (s : ℕ → Formula) (m : ℕ) :
    ∀ φ : Formula, m ∈ (φ.subst s).vars ↔ ∃ n ∈ φ.vars, m ∈ (s n).vars
  | var n => by simp [vars]
  | top => by simp [vars, subst]
  | bot => by simp [vars, subst]
  | and φ ψ => by
      simp only [subst, vars, Set.mem_union, mem_vars_subst s m φ, mem_vars_subst s m ψ]
      constructor
      · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
        · exact ⟨n, Or.inl hn, h⟩
        · exact ⟨n, Or.inr hn, h⟩
      · rintro ⟨n, hn | hn, h⟩
        · exact Or.inl ⟨n, hn, h⟩
        · exact Or.inr ⟨n, hn, h⟩
  | or φ ψ => by
      simp only [subst, vars, Set.mem_union, mem_vars_subst s m φ, mem_vars_subst s m ψ]
      constructor
      · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
        · exact ⟨n, Or.inl hn, h⟩
        · exact ⟨n, Or.inr hn, h⟩
      · rintro ⟨n, hn | hn, h⟩
        · exact Or.inl ⟨n, hn, h⟩
        · exact Or.inr ⟨n, hn, h⟩
  | imp φ ψ => by
      simp only [subst, vars, Set.mem_union, mem_vars_subst s m φ, mem_vars_subst s m ψ]
      constructor
      · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
        · exact ⟨n, Or.inl hn, h⟩
        · exact ⟨n, Or.inr hn, h⟩
      · rintro ⟨n, hn | hn, h⟩
        · exact Or.inl ⟨n, hn, h⟩
        · exact Or.inr ⟨n, hn, h⟩
  | box φ => by simp only [subst, vars, mem_vars_subst s m φ]

end Formula

/-! ### Formulas in the single variable `p` -/

theorem onlyP_var_zero : OnlyP (var 0) := by
  intro n hn
  simpa [vars] using hn

/-- A substitution instance by formulas in the variable `p` is a formula in the variable `p`. -/
theorem onlyP_subst {s : ℕ → Formula} (hs : ∀ n, OnlyP (s n)) (φ : Formula) :
    OnlyP (φ.subst s) := by
  intro m hm
  obtain ⟨n, -, h⟩ := (mem_vars_subst s m φ).1 hm
  exact hs n m h

/-- If replacing every variable by `p` does not change `φ`, then `φ` is a formula in `p`. -/
theorem onlyP_of_subst_eq {φ : Formula} (h : φ.subst (fun _ => var 0) = φ) : OnlyP φ := by
  rw [← h]
  exact onlyP_subst (fun _ => onlyP_var_zero) φ

/-! ### Truth -/

section Truth

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

@[simp] theorem sat_var (w : W) (n : ℕ) : Sat R V w (var n) ↔ w ∈ V n := Iff.rfl
@[simp] theorem sat_top (w : W) : Sat R V w top := trivial
@[simp] theorem sat_bot (w : W) : ¬ Sat R V w bot := id
@[simp] theorem sat_and (w : W) (φ ψ : Formula) :
    Sat R V w (and φ ψ) ↔ Sat R V w φ ∧ Sat R V w ψ := Iff.rfl
@[simp] theorem sat_or (w : W) (φ ψ : Formula) :
    Sat R V w (or φ ψ) ↔ Sat R V w φ ∨ Sat R V w ψ := Iff.rfl
@[simp] theorem sat_imp (w : W) (φ ψ : Formula) :
    Sat R V w (imp φ ψ) ↔ (Sat R V w φ → Sat R V w ψ) := Iff.rfl
@[simp] theorem sat_box (w : W) (φ : Formula) :
    Sat R V w (box φ) ↔ ∀ v, R w v → Sat R V v φ := Iff.rfl
@[simp] theorem sat_neg (w : W) (φ : Formula) :
    Sat R V w (neg φ) ↔ ¬ Sat R V w φ := Iff.rfl
@[simp] theorem sat_dia (w : W) (φ : Formula) :
    Sat R V w (dia φ) ↔ ∃ v, R w v ∧ Sat R V v φ := by
  simp [dia]
@[simp] theorem sat_iff (w : W) (φ ψ : Formula) :
    Sat R V w (iff φ ψ) ↔ (Sat R V w φ ↔ Sat R V w ψ) := by
  simp only [iff, sat_and, sat_imp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **Fact 2.1** (substitution). `x ⊨ σ(φ)` in `⟨W, R, V⟩` iff `x ⊨ φ` in `⟨W, R, V^σ⟩`, where
`V^σ(pₙ) = {y | y ⊨ σ(pₙ)}`. -/
theorem sat_subst (s : ℕ → Formula) :
    ∀ (φ : Formula) (w : W), Sat R V w (φ.subst s) ↔ Sat R (fun n => {v | Sat R V v (s n)}) w φ
  | .var _, _ => Iff.rfl
  | .top, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .and φ ψ, w => and_congr (sat_subst s φ w) (sat_subst s ψ w)
  | .or φ ψ, w => or_congr (sat_subst s φ w) (sat_subst s ψ w)
  | .imp φ ψ, w => imp_congr (sat_subst s φ w) (sat_subst s ψ w)
  | .box φ, _ => forall_congr' fun v => imp_congr_right fun _ => sat_subst s φ v

end Truth

/-! ### Validity -/

/-- `φ` is valid in every frame `⟨W, R⟩` with `W : Type`; the empty type is allowed. -/
def Valid (φ : Formula) : Prop := ∀ (W : Type) (R : W → W → Prop), ValidIn R φ

/-- `K` is the set of valid formulas: the empty frame adds nothing, since every formula is valid
in it. -/
theorem mem_K_iff_valid {φ : Formula} : φ ∈ K ↔ Valid φ := by
  constructor
  · intro h W R V x
    have : Nonempty W := ⟨x⟩
    exact h W R V x
  · intro h W _ R
    exact h W R

/-- `φ` is unifiable iff some substitution instance of `φ` is valid. -/
theorem unifiable_iff {φ : Formula} : Unifiable φ ↔ ∃ s : ℕ → Formula, Valid (φ.subst s) := by
  simp only [Unifiable, mem_K_iff_valid]

/-! ### The universe of the worlds does not matter

`K` quantifies over frames whose type of worlds lies in `Type`. Every universe gives the same
set of formulas: a frame in `Type` is lifted to any universe by `ULift`, and a model in any
universe is reduced to a model in `Type` whose worlds are the theories of its worlds
(`theoryModel`). -/

section Universe

universe u

/-- The theory of `w`: the set of formulas true at `w`. -/
def theory {W : Type*} (R : W → W → Prop) (V : ℕ → Set W) (w : W) : Set Formula :=
  {φ | Sat R V w φ}

/-- The worlds of the theory model: the theories of the worlds of `⟨W, R, V⟩`. -/
abbrev TheoryWorld {W : Type*} (R : W → W → Prop) (V : ℕ → Set W) : Type :=
  {Γ : Set Formula // ∃ w, theory R V w = Γ}

/-- `Γ R' Δ` iff `Γ` and `Δ` are the theories of worlds `w R w'`. -/
def theoryRel {W : Type*} (R : W → W → Prop) (V : ℕ → Set W) (Γ Δ : TheoryWorld R V) : Prop :=
  ∃ w w', theory R V w = Γ.1 ∧ theory R V w' = Δ.1 ∧ R w w'

/-- `pₙ` is true at `Γ` iff `pₙ ∈ Γ`. -/
def theoryVal {W : Type*} (R : W → W → Prop) (V : ℕ → Set W) (n : ℕ) : Set (TheoryWorld R V) :=
  {Γ | var n ∈ Γ.1}

/-- Truth lemma of the theory model: `Γ ⊨ φ` iff `φ ∈ Γ`. -/
theorem sat_theoryModel {W : Type*} (R : W → W → Prop) (V : ℕ → Set W) :
    ∀ (φ : Formula) (Γ : TheoryWorld R V), Sat (theoryRel R V) (theoryVal R V) Γ φ ↔ φ ∈ Γ.1
  | .var n, Γ => Iff.rfl
  | .top, ⟨_, w, rfl⟩ => Iff.rfl
  | .bot, ⟨_, w, rfl⟩ => Iff.rfl
  | .and φ ψ, ⟨_, w, rfl⟩ => by
      rw [sat_and, sat_theoryModel R V φ, sat_theoryModel R V ψ]
      simp [theory]
  | .or φ ψ, ⟨_, w, rfl⟩ => by
      rw [sat_or, sat_theoryModel R V φ, sat_theoryModel R V ψ]
      simp [theory]
  | .imp φ ψ, ⟨_, w, rfl⟩ => by
      rw [sat_imp, sat_theoryModel R V φ, sat_theoryModel R V ψ]
      simp [theory]
  | .box φ, ⟨_, w, rfl⟩ => by
      rw [sat_box]
      constructor
      · intro h
        change Sat R V w (box φ)
        intro w' hw'
        have := (sat_theoryModel R V φ ⟨theory R V w', w', rfl⟩).1
          (h ⟨theory R V w', w', rfl⟩ ⟨w, w', rfl, rfl, hw'⟩)
        exact this
      · rintro h ⟨_, w₁, rfl⟩ ⟨w₀, w₀', h₀, h₀', hR⟩
        rw [sat_theoryModel R V φ]
        have e₀ : theory R V w₀ = theory R V w := h₀
        have e₁ : theory R V w₀' = theory R V w₁ := h₀'
        have hw : Sat R V w₀ (box φ) := by
          change box φ ∈ theory R V w₀
          rw [e₀]
          exact h
        change φ ∈ theory R V w₁
        rw [← e₁]
        exact hw w₀' hR

/-- `K` does not depend on the universe of the worlds: `φ ∈ K` iff `φ` is valid in every frame
`⟨W, R⟩` with `W : Type u` non-empty. -/
theorem mem_K_iff_univ (φ : Formula) :
    φ ∈ K ↔ ∀ (W : Type u) [Nonempty W] (R : W → W → Prop), ValidIn R φ := by
  constructor
  · intro h W _ R V w
    by_contra hw
    have hne : Nonempty (TheoryWorld R V) := ⟨⟨theory R V w, w, rfl⟩⟩
    have := (sat_theoryModel R V φ ⟨theory R V w, w, rfl⟩).1
      (h (TheoryWorld R V) (theoryRel R V) (theoryVal R V) ⟨theory R V w, w, rfl⟩)
    exact hw this
  · intro h W _ R V w
    have hlift : ∀ (ψ : Formula) (x : ULift.{u} W),
        Sat (fun a b : ULift.{u} W => R a.down b.down) (fun n => {a | a.down ∈ V n}) x ψ ↔
          Sat R V x.down ψ := by
      intro ψ
      induction ψ with
      | var n => exact fun _ => Iff.rfl
      | top => exact fun _ => Iff.rfl
      | bot => exact fun _ => Iff.rfl
      | and φ ψ ihφ ihψ => exact fun x => and_congr (ihφ x) (ihψ x)
      | or φ ψ ihφ ihψ => exact fun x => or_congr (ihφ x) (ihψ x)
      | imp φ ψ ihφ ihψ => exact fun x => imp_congr (ihφ x) (ihψ x)
      | box φ ih =>
          intro x
          simp only [sat_box]
          constructor
          · intro hx y hy
            exact (ih ⟨y⟩).1 (hx ⟨y⟩ hy)
          · intro hx y hy
            exact (ih y).2 (hx y.down hy)
    exact (hlift φ ⟨w⟩).1 (h (ULift.{u} W) _ _ ⟨w⟩)

end Universe

end KUnif
