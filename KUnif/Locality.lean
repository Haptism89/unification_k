module

public import KUnif.Semantics

/-!
# Locality (Fact 3.10)

* `sat_congr_local`: two valuations that agree at every world reached from `x` by a path of
  length at most `vdepth φ` give `φ` the same truth value at `x`;
* `sat_subst_congr_local` (Fact 3.10): the same for two substitutions `s, t`;
* `ground_subst`, `ground_inst`: substituting ground formulas gives a ground formula.
-/

@[expose] public section

namespace KUnif

open Formula

/-- Locality: if the valuations `V, V'` agree at every world reached from `x` in at most
`vdepth φ` steps, then `φ` has the same truth value at `x` under `V` and `V'`. Boxes over ground
subformulas do not count. -/
theorem sat_congr_local {W : Type*} {R : W → W → Prop} :
    ∀ (φ : Formula) (V V' : ℕ → Set W) (x : W),
      (∀ n r y, r ≤ vdepth φ → pathN R r x y → (y ∈ V n ↔ y ∈ V' n)) →
        (Sat R V x φ ↔ Sat R V' x φ)
  | .var n, V, V', x, h => h n 0 x le_rfl rfl
  | .top, _, _, _, _ => Iff.rfl
  | .bot, _, _, _, _ => Iff.rfl
  | .and φ ψ, V, V', x, h => by
      simp only [vdepth] at h
      exact and_congr
        (sat_congr_local φ V V' x fun n r y hr => h n r y (le_max_of_le_left hr))
        (sat_congr_local ψ V V' x fun n r y hr => h n r y (le_max_of_le_right hr))
  | .or φ ψ, V, V', x, h => by
      simp only [vdepth] at h
      exact or_congr
        (sat_congr_local φ V V' x fun n r y hr => h n r y (le_max_of_le_left hr))
        (sat_congr_local ψ V V' x fun n r y hr => h n r y (le_max_of_le_right hr))
  | .imp φ ψ, V, V', x, h => by
      simp only [vdepth] at h
      exact imp_congr
        (sat_congr_local φ V V' x fun n r y hr => h n r y (le_max_of_le_left hr))
        (sat_congr_local ψ V V' x fun n r y hr => h n r y (le_max_of_le_right hr))
  | .box φ, V, V', x, h => by
      simp only [sat_box]
      by_cases hv : hasVar φ
      · simp only [vdepth, hv, ite_true] at h
        refine forall_congr' fun v => imp_congr_right fun hxv => ?_
        exact sat_congr_local φ V V' v fun n r y hr hp =>
          h n (r + 1) y (by omega) ⟨v, hxv, hp⟩
      · have hg : Ground φ := by simpa [Ground] using hv
        exact forall_congr' fun v => imp_congr_right fun _ => hg.sat_iff V V' v

/-- **Fact 3.10** (locality). If `s n` and `t n` agree at every world reached from `x` in at most
`vdepth φ` steps, then `φ.subst s` and `φ.subst t` agree at `x`. -/
theorem sat_subst_congr_local {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}
    (φ : Formula) (s t : ℕ → Formula) (x : W)
    (h : ∀ n r y, r ≤ vdepth φ → pathN R r x y → (Sat R V y (s n) ↔ Sat R V y (t n))) :
    Sat R V x (φ.subst s) ↔ Sat R V x (φ.subst t) := by
  rw [sat_subst, sat_subst]
  exact sat_congr_local φ _ _ x h

/-- Substituting ground formulas gives a ground formula. -/
theorem ground_subst {s : ℕ → Formula} (hs : ∀ n, Ground (s n)) :
    ∀ φ : Formula, Ground (φ.subst s)
  | .var n => hs n
  | .top => ground_top
  | .bot => ground_bot
  | .and φ ψ => ground_and.2 ⟨ground_subst hs φ, ground_subst hs ψ⟩
  | .or φ ψ => ground_or.2 ⟨ground_subst hs φ, ground_subst hs ψ⟩
  | .imp φ ψ => ground_imp.2 ⟨ground_subst hs φ, ground_subst hs ψ⟩
  | .box φ => ground_box.2 (ground_subst hs φ)

theorem ground_inst (φ : Formula) {σ : Formula} (hσ : Ground σ) : Ground (inst φ σ) :=
  ground_subst (fun _ => hσ) φ

end KUnif
