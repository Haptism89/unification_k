module

public import KCounter.SourceMachine
public import KUnif.Basic

/-!
# Bridge to the main development `KUnif`

The formulas of `KCounter` (falsum, variables, negation, conjunction, diamond) are translated
into the formulas of `KUnif` by `toKUnif`: `¬a` becomes `a → ⊥` and the diamond becomes the
defined diamond `KUnif.Formula.dia`.

* `sat_toKUnif`: the translation preserves truth in every Kripke model;
* `unifiable_iff_kunif`: unifiability in the sense of `KCounter` (a substitution instance is
  true at every world of every model whose worlds form a type `W : Type`, the empty type
  included) is unifiability in the sense of `KUnif` (a substitution instance belongs to `K`,
  frames with a non-empty type of worlds). For the direction from `KUnif` to `KCounter` the
  unifier is translated back by `ofKUnif`;
* `onlyP_inputOne`: the translation of the one-variable input is a formula in the single
  variable `p₀` in the sense of `KUnif.OnlyP`;
* the reductions of `KCounter` as reductions to unifiability in `KUnif`:
  `reach_iff_kunif_one`, `reach_iff_kunif_two`, `sourceReach_iff_kunif_one`,
  `sourceReach_iff_kunif_two`.
-/

@[expose] public section

namespace KCounter.Bridge

open Machine ReductionInput ReductionTheorem SourceMachine

/-- The translation of the formulas of `KCounter` into the formulas of `KUnif`. -/
def toKUnif : Formula → KUnif.Formula
  | .bot => .bot
  | .var n => .var n
  | .neg a => .imp (toKUnif a) .bot
  | .conj a b => .and (toKUnif a) (toKUnif b)
  | .dia a => KUnif.Formula.dia (toKUnif a)

/-- The translation back: the connectives of `KUnif` that `KCounter` does not have as
constructors are replaced by their definitions in `KCounter/ModalCore.lean`. -/
def ofKUnif : KUnif.Formula → Formula
  | .var n => .var n
  | .top => top
  | .bot => .bot
  | .and φ ψ => .conj (ofKUnif φ) (ofKUnif ψ)
  | .or φ ψ => disj (ofKUnif φ) (ofKUnif ψ)
  | .imp φ ψ => impl (ofKUnif φ) (ofKUnif ψ)
  | .box φ => box (ofKUnif φ)

/-- The translation commutes with substitution. -/
theorem toKUnif_subst (s : ℕ → Formula) (f : Formula) :
    toKUnif (subst s f) = (toKUnif f).subst (fun n => toKUnif (s n)) := by
  induction f with
  | bot => rfl
  | var n => rfl
  | neg a ih =>
    change KUnif.Formula.imp (toKUnif (subst s a)) .bot = .imp ((toKUnif a).subst _) .bot
    rw [ih]
  | conj a b iha ihb =>
    change KUnif.Formula.and (toKUnif (subst s a)) (toKUnif (subst s b)) =
      .and ((toKUnif a).subst _) ((toKUnif b).subst _)
    rw [iha, ihb]
  | dia a ih =>
    change KUnif.Formula.dia (toKUnif (subst s a)) = (KUnif.Formula.dia (toKUnif a)).subst _
    rw [ih]
    rfl

/-- The translation preserves truth: `x ⊨ toKUnif f` in `KUnif` iff `x ⊨ f` in `KCounter`,
for the same frame and the same valuation. -/
theorem sat_toKUnif {W : Type*} (R : W → W → Prop) (V : ℕ → Set W) (f : Formula) :
    ∀ x : W, KUnif.Sat R V x (toKUnif f) ↔ Sat R (fun n y => y ∈ V n) x f := by
  induction f with
  | bot => intro x; exact Iff.rfl
  | var n => intro x; exact Iff.rfl
  | neg a ih => intro x; exact not_congr (ih x)
  | conj a b iha ihb => intro x; exact and_congr (iha x) (ihb x)
  | dia a ih =>
    intro x
    change KUnif.Sat R V x (KUnif.Formula.dia (toKUnif a)) ↔
      ∃ y, R x y ∧ Sat R (fun n y => y ∈ V n) y a
    rw [KUnif.sat_dia]
    exact exists_congr fun y => and_congr Iff.rfl (ih y)

/-- The translation back preserves truth. -/
theorem sat_ofKUnif {W : Type*} (R : W → W → Prop) (v : ℕ → W → Prop) (φ : KUnif.Formula) :
    ∀ x : W, Sat R v x (ofKUnif φ) ↔ KUnif.Sat R (fun n => {y | v n y}) x φ := by
  induction φ with
  | var n => intro x; exact Iff.rfl
  | top => intro x; exact ⟨fun _ => trivial, fun _ => sat_top R v x⟩
  | bot => intro x; exact Iff.rfl
  | and φ ψ ih₁ ih₂ => intro x; exact and_congr (ih₁ x) (ih₂ x)
  | or φ ψ ih₁ ih₂ => intro x; exact (sat_disj R v x _ _).trans (or_congr (ih₁ x) (ih₂ x))
  | imp φ ψ ih₁ ih₂ => intro x; exact (sat_impl R v x _ _).trans (imp_congr (ih₁ x) (ih₂ x))
  | box φ ih =>
    intro x
    exact (sat_box R v x _).trans (forall_congr' fun y => imp_congr_right fun _ => ih y)

/-- Unifiability in `KCounter` (frames `W : Type`) is unifiability in `KUnif`. -/
theorem unifiable_iff_kunif (f : Formula) : Unifiable.{0} f ↔ KUnif.Unifiable (toKUnif f) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun n => toKUnif (s n), ?_⟩
    intro W _ R V x
    rw [← toKUnif_subst, sat_toKUnif]
    exact hs W R _ x
  · rintro ⟨σ, hσ⟩
    refine ⟨fun n => ofKUnif (σ n), ?_⟩
    intro W R v x
    have hx := KUnif.mem_K_iff_valid.mp hσ W R (fun n => {y | v n y}) x
    rw [KUnif.sat_subst, sat_toKUnif] at hx
    have hv : (fun n y => Sat R v y (ofKUnif (σ n))) =
        (fun n y => y ∈ {y | KUnif.Sat R (fun n => {y | v n y}) y (σ n)}) := by
      funext n y
      exact propext (sat_ofKUnif R v (σ n) y)
    rw [sat_subst, hv]
    exact hx

/-- The variables of the translation of a formula that uses only allowed variables are
allowed. -/
theorem vars_toKUnif (allowed : ℕ → Prop) (f : Formula) (h : UsesOnly allowed f) :
    ∀ n ∈ (toKUnif f).vars, allowed n := by
  induction f with
  | bot => intro n hn; simp [toKUnif, KUnif.Formula.vars] at hn
  | var m =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.vars, Set.mem_singleton_iff] at hn
    subst hn
    exact h
  | neg a ih =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.vars, Set.union_empty] at hn
    exact ih h n hn
  | conj a b iha ihb =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.vars, Set.mem_union] at hn
    rcases hn with hn | hn
    · exact iha h.1 n hn
    · exact ihb h.2 n hn
  | dia a ih =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.dia, KUnif.Formula.neg, KUnif.Formula.vars,
      Set.union_empty] at hn
    exact ih h n hn

/-- The translation of the one-variable input is a formula in the single variable `p₀`. -/
theorem onlyP_inputOne (P : Program) (a b : Config) :
    KUnif.OnlyP (toKUnif (inputOne P a b)) :=
  vars_toKUnif (fun n => n = 0) _ (reduction_uses_one ⟨P, a, b⟩)

/-- Reachability as unifiability in `KUnif`, one variable. -/
theorem reach_iff_kunif_one (P : Program) (a b : Config) :
    Reach P a b ↔ KUnif.Unifiable (toKUnif (inputOne P a b)) :=
  (reduction_one ⟨P, a, b⟩).trans (unifiable_iff_kunif _)

/-- Reachability as unifiability in `KUnif`, two variables. -/
theorem reach_iff_kunif_two (P : Program) (a b : Config) :
    Reach P a b ↔ KUnif.Unifiable (toKUnif (inputTwo P a b)) :=
  (reduction_two ⟨P, a, b⟩).trans (unifiable_iff_kunif _)

/-- Reachability for a program of commands as unifiability in `KUnif`, one variable. -/
theorem sourceReach_iff_kunif_one (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ KUnif.Unifiable (toKUnif (inputOne (compile P) a b)) :=
  (source_reduction_one P a b).trans (unifiable_iff_kunif _)

/-- Reachability for a program of commands as unifiability in `KUnif`, two variables. -/
theorem sourceReach_iff_kunif_two (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ KUnif.Unifiable (toKUnif (inputTwo (compile P) a b)) :=
  (source_reduction_two P a b).trans (unifiable_iff_kunif _)

end KCounter.Bridge
