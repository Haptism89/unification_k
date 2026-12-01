module

public import KUnif.Locality
public import KUnif.QuasiKernel
public import KUnif.Equations

/-!
# One substitution (Lemma 3.11)

For ground formulas `θ₁, …, θₙ` and a formula `A`:
* `instPairs A θs`: the pairs `(θ_j, C_j)`, where `C_j` (`= A(θ₁) ∧ (… ∧ (A(θ_{j-1}) ∧ ¬A(θ_j)))`)
  holds at the worlds whose first failed instance is the `j`-th, the paper's
  `C_j = ⋀_{i<j} A(θ_i) ∧ ¬A(θ_j)`;
* `instClasses A θs`: the classes `C₁, …, Cₙ, C_* = ⋀_j A(θ_j)`;
* `compSigma`: the formula `σ(p) = (μ₀ ∧ G) ∨ (δ ∧ ⋁_j (θ_j ∧ ◇(μ₀ ∧ C_j)))`, with `G` from
  Lemma 3.7;
* `compression`: Lemma 3.11 for an arbitrary formula `A` with the properties of `A_M` used in the
  proof (Lemma 3.9 and `δ → (¬μ₀ ∧ ◇μ₀)`);
* `lemma_3_11`: Lemma 3.11 for `Φ_{u,v}`.

The case `n = 0` needs no separate treatment: then `C_* = ⊤`.
-/

@[expose] public section

namespace KUnif

open Formula

/-- The pairs `(θ_j, C_j)`, `C_j = A(θ₁) ∧ (… ∧ (A(θ_{j-1}) ∧ ¬A(θ_j)))`. -/
def instPairs (A : Formula) : List Formula → List (Formula × Formula)
  | [] => []
  | θ :: rest => (θ, neg (inst A θ)) :: (instPairs A rest).map fun p => (p.1, and (inst A θ) p.2)

/-- The classes `C₁, …, Cₙ, C_*`: every world satisfies exactly one of them. -/
def instClasses (A : Formula) (θs : List Formula) : List Formula :=
  (instPairs A θs).map Prod.snd ++ [bigAnd (θs.map (inst A))]

/-- The formula `σ(p) = (μ₀ ∧ G) ∨ (δ ∧ ⋁_j (θ_j ∧ ◇(μ₀ ∧ C_j)))`, for `Uf = μ₀` and `Tf = δ`. -/
def compSigma (Uf Tf A : Formula) (d : ℕ) (θs : List Formula) : Formula :=
  or (and Uf (qkF Uf d (instClasses A θs)))
    (and Tf (bigOr ((instPairs A θs).map fun p => and p.1 (dia (and Uf p.2)))))

theorem instPairs_fst_mem (A : Formula) :
    ∀ {θs : List Formula} {p : Formula × Formula}, p ∈ instPairs A θs → p.1 ∈ θs
  | [], p, h => by simp [instPairs] at h
  | θ :: rest, p, h => by
      simp only [instPairs, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨q, hq, rfl⟩
      · simp
      · exact List.mem_cons_of_mem _ (instPairs_fst_mem A (p := q) hq)

theorem ground_instPairs (A : Formula) :
    ∀ {θs : List Formula}, (∀ θ ∈ θs, Ground θ) →
      ∀ p ∈ instPairs A θs, Ground p.1 ∧ Ground p.2
  | [], _, p, h => by simp [instPairs] at h
  | θ :: rest, hθ, p, h => by
      have hθ0 : Ground θ := hθ θ (by simp)
      have hrest : ∀ θ' ∈ rest, Ground θ' := fun θ' h' => hθ θ' (by simp [h'])
      simp only [instPairs, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨q, hq, rfl⟩
      · exact ⟨hθ0, ground_neg.2 (ground_inst A hθ0)⟩
      · have := ground_instPairs A hrest q hq
        exact ⟨this.1, ground_and.2 ⟨ground_inst A hθ0, this.2⟩⟩

theorem ground_instClasses {A : Formula} {θs : List Formula} (hθ : ∀ θ ∈ θs, Ground θ) :
    ∀ C ∈ instClasses A θs, Ground C := by
  intro C hC
  simp only [instClasses, List.mem_append, List.mem_map, List.mem_singleton] at hC
  rcases hC with ⟨p, hp, rfl⟩ | rfl
  · exact (ground_instPairs A hθ p hp).2
  · simp only [ground_bigAnd, List.mem_map]
    rintro φ ⟨θ, hθm, rfl⟩
    exact ground_inst A (hθ θ hθm)

section Semantics

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- `C_j → ¬A(θ_j)`. -/
theorem instPairs_snd (A : Formula) (w : W) :
    ∀ {θs : List Formula} {p : Formula × Formula}, p ∈ instPairs A θs →
      Sat R V w p.2 → ¬ Sat R V w (inst A p.1)
  | [], p, h => by simp [instPairs] at h
  | θ :: rest, p, h => by
      simp only [instPairs, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨q, hq, rfl⟩
      · simp
      · intro hw
        exact instPairs_snd A w (p := q) hq hw.2

/-- Two classes `C_i, C_j` that hold at the same world are the same pair. -/
theorem instPairs_excl (A : Formula) (w : W) :
    ∀ {θs : List Formula} {p q : Formula × Formula}, p ∈ instPairs A θs → q ∈ instPairs A θs →
      Sat R V w p.2 → Sat R V w q.2 → p = q
  | [], p, _, h, _ => by simp [instPairs] at h
  | θ :: rest, p, q, hp, hq => by
      simp only [instPairs, List.mem_cons, List.mem_map] at hp hq
      rcases hp with rfl | ⟨p', hp', rfl⟩ <;> rcases hq with rfl | ⟨q', hq', rfl⟩
      · intro _ _; rfl
      · intro h1 h2; exact absurd h2.1 h1
      · intro h1 h2; exact absurd h1.1 h2
      · intro h1 h2
        rw [instPairs_excl A w hp' hq' h1.2 h2.2]

/-- A world failing some instance lies in some class `C_j`. -/
theorem instPairs_cover (A : Formula) (w : W) :
    ∀ {θs : List Formula}, ¬ Sat R V w (bigAnd (θs.map (inst A))) →
      ∃ p ∈ instPairs A θs, Sat R V w p.2
  | [], h => by simp at h
  | θ :: rest, h => by
      by_cases hθ : Sat R V w (inst A θ)
      · have hrest : ¬ Sat R V w (bigAnd (rest.map (inst A))) := by
          intro h'
          rw [sat_bigAnd] at h'
          exact h ((sat_bigAnd w _).2 (by simpa [hθ] using h'))
        obtain ⟨p, hp, hw⟩ := instPairs_cover A w hrest
        exact ⟨(p.1, and (inst A θ) p.2), List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := fun p : Formula × Formula => (p.1, and (inst A θ) p.2)) hp),
          hθ, hw⟩
      · exact ⟨(θ, neg (inst A θ)), by simp [instPairs], hθ⟩

theorem instClasses_cover (A : Formula) (θs : List Formula) (w : W) :
    ∃ C ∈ instClasses A θs, Sat R V w C := by
  by_cases h : Sat R V w (bigAnd (θs.map (inst A)))
  · exact ⟨_, by simp [instClasses], h⟩
  · obtain ⟨p, hp, hw⟩ := instPairs_cover A w h
    exact ⟨p.2, List.mem_append_left _ (List.mem_map_of_mem hp), hw⟩

theorem instClasses_excl (A : Formula) (θs : List Formula) (w : W) :
    ∀ C ∈ instClasses A θs, ∀ C' ∈ instClasses A θs,
      Sat R V w C → Sat R V w C' → C = C' := by
  have hstar : ∀ p ∈ instPairs A θs, Sat R V w p.2 →
      ¬ Sat R V w (bigAnd (θs.map (inst A))) := by
    intro p hp hw hall
    rw [sat_bigAnd] at hall
    exact instPairs_snd A w hp hw (hall _ (List.mem_map_of_mem (instPairs_fst_mem A hp)))
  intro C hC C' hC' h h'
  simp only [instClasses, List.mem_append, List.mem_map, List.mem_singleton] at hC hC'
  rcases hC with ⟨p, hp, rfl⟩ | rfl <;> rcases hC' with ⟨q, hq, rfl⟩ | rfl
  · rw [instPairs_excl A w hp hq h h']
  · exact absurd h' (hstar p hp h)
  · exact absurd h (hstar q hq h')
  · rfl

end Semantics

/-- **Lemma 3.11** for an arbitrary `A`. Let `Uf` (for `μ₀`) and `Tf` (for `δ`) be ground with
`Tf → ¬Uf ∧ ◇Uf`, let `⊨ A(p) ↔ A(Tf ∧ p)`, and let every occurrence of a variable in `A` have
depth at most `d`. If `⊨ ⋀_j A(θ_j) → D` for ground `θ_j` and ground `D`, then
`(Γ(p) ∧ A(p)) → D` has a ground unifier. -/
theorem compression (Uf Tf Df A : Formula) (d : ℕ)
    (hU : Ground Uf) (hT : Ground Tf) (hD : Ground Df)
    (htag : ∀ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (w : W),
      Sat R V w Tf → ¬ Sat R V w Uf ∧ ∃ v, R w v ∧ Sat R V v Uf)
    (hrel : Valid (iff A (inst A (and Tf (var 0)))))
    (hd : vdepth A ≤ d)
    (θs : List Formula) (hθ : ∀ θ ∈ θs, Ground θ)
    (hfin : Valid (imp (bigAnd (θs.map (inst A))) Df)) :
    ∃ σ, Ground σ ∧ Valid (inst (imp (and (gammaF Uf d (var 0)) A) Df) σ) := by
  set Cs := instClasses A θs with hCs
  set G := qkF Uf d Cs with hG
  set σ := compSigma Uf Tf A d θs with hσ
  have hCsg : ∀ C ∈ Cs, Ground C := ground_instClasses hθ
  have hpg := ground_instPairs A hθ
  refine ⟨σ, ?_, ?_⟩
  · simp only [hσ, compSigma, ground_or, ground_and, ground_bigOr, List.mem_map]
    refine ⟨⟨hU, ground_qkF hU hCsg⟩, hT, ?_⟩
    rintro φ ⟨p, hp, rfl⟩
    simp [(hpg p hp).1, (hpg p hp).2, hU]
  intro W R V x
  rw [inst, sat_subst]
  set Vσ : ℕ → Set W := fun _ => {w | Sat R V w σ} with hVσ
  change Sat R Vσ x _
  simp only [sat_imp, sat_and]
  rintro ⟨hguard, hA⟩
  by_contra hDf
  rw [hD.sat_iff Vσ V] at hDf
  rw [sat_gammaF] at hguard
  obtain ⟨hUx, hpos, hneg⟩ := hguard
  rw [hU.sat_iff Vσ V] at hUx
  -- at a world satisfying `μ₀`, `σ(p)` has the value of `G`
  have hσU : ∀ w, Sat R V w Uf → (Sat R V w σ ↔ Sat R V w G) := by
    intro w hw
    simp only [hσ, compSigma, sat_or, sat_and]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact absurd hw (htag W R V w h.1).1
    · intro h
      exact Or.inl ⟨hw, h⟩
  -- `Γ(σ(p))`: agreement on `G` along paths of length `1, …, 2d+2` to worlds satisfying `μ₀`
  have hJ : ∀ r, 1 ≤ r → r ≤ 2 * (d + 1) → ∀ y, pathN R r x y → Sat R V y Uf →
      (Sat R V y G ↔ Sat R V x G) := by
    intro r h1 h2 y hy hUy
    have hUy' : Sat R Vσ y Uf := (hU.sat_iff Vσ V y).2 hUy
    rw [← hσU y hUy, ← hσU x hUx]
    constructor
    · intro hyσ
      by_contra hxσ
      exact hneg hxσ r h1 h2 y hy hUy' hyσ
    · intro hxσ
      exact hpos hxσ r h1 h2 y hy hUy'
  -- Lemma 3.7: every `H`-successor of `x` satisfies the same classes as `x`
  have hsame := qk_agreement (R := R) (V := V) (Uf := Uf) (d := d) (Cs := Cs)
    (instClasses_cover A θs) (instClasses_excl A θs) x
    (fun y ⟨r, h1, h2, hy, hUy⟩ => hJ r h1 (by omega) y hy hUy)
    (fun y z hxy hyz => by
      obtain ⟨r, h1, h2, hp, hUz⟩ := hRel_comp hxy hyz
      exact hJ r h1 h2 z hp hUz)
  -- the class `C_j` of `x`
  have hfail : ¬ Sat R V x (bigAnd (θs.map (inst A))) := fun h => hDf (hfin W R V x h)
  obtain ⟨p₀, hp₀, hxp₀⟩ := instPairs_cover A x hfail
  have hnA : ¬ Sat R V x (inst A p₀.1) := instPairs_snd A x hp₀ hxp₀
  have hpCs : ∀ p ∈ instPairs A θs, p.2 ∈ Cs := fun p hp =>
    List.mem_append_left _ (List.mem_map_of_mem hp)
  -- `σ(p)` and `θ_j` agree at the worlds satisfying `δ` reached in at most `d` steps
  have hloc : ∀ r y, r ≤ d → pathN R r x y → Sat R V y Tf →
      (Sat R V y σ ↔ Sat R V y p₀.1) := by
    intro r y hr hy hTy
    have hHz : ∀ z, R y z → Sat R V z Uf → hRel R V Uf d x z := fun z hyz hUz =>
      ⟨r + 1, by omega, by omega, pathN_succ'.2 ⟨y, hy, hyz⟩, hUz⟩
    simp only [hσ, compSigma, sat_or, sat_and, sat_bigOr, List.mem_map,
      exists_exists_and_eq_and, sat_dia]
    constructor
    · rintro (h | ⟨-, p, hp, hpy, z, hyz, hUz, hpz⟩)
      · exact absurd h.1 (htag W R V y hTy).1
      · have hpx : Sat R V x p.2 := (hsame z (hHz z hyz hUz) p.2 (hpCs p hp)).2 hpz
        rw [instPairs_excl A x hp hp₀ hpx hxp₀] at hpy
        exact hpy
    · intro hp₀y
      obtain ⟨z, hyz, hUz⟩ := (htag W R V y hTy).2
      exact Or.inr ⟨hTy, p₀, hp₀, hp₀y, z, hyz, hUz,
        (hsame z (hHz z hyz hUz) p₀.2 (hpCs p₀ hp₀)).1 hxp₀⟩
  -- `⊨ A(p) ↔ A(δ ∧ p)`, instantiated at `σ(p)` and at `θ_j`
  set Vθ : ℕ → Set W := fun _ => {w | Sat R V w p₀.1} with hVθ
  have hrelσ := (sat_iff (R := R) (V := Vσ) x _ _).1 (hrel W R Vσ x)
  have hrelθ := (sat_iff (R := R) (V := Vθ) x _ _).1 (hrel W R Vθ x)
  rw [inst, sat_subst] at hrelσ hrelθ
  have hAθ : Sat R Vθ x A ↔ Sat R V x (inst A p₀.1) := by
    rw [inst, sat_subst]
  apply hnA
  rw [← hAθ, hrelθ]
  rw [hrelσ] at hA
  refine (sat_congr_local A _ _ x ?_).1 hA
  intro n r y hr hy
  simp only [Set.mem_ofPred_eq, sat_and, sat_var, hT.sat_iff Vσ V, hT.sat_iff Vθ V]
  constructor
  · rintro ⟨hTy, h⟩
    exact ⟨hTy, (hloc r y (hr.trans hd) hy hTy).1 h⟩
  · rintro ⟨hTy, h⟩
    exact ⟨hTy, (hloc r y (hr.trans hd) hy hTy).2 h⟩

/-- **Lemma 3.11** (one substitution). Let `θ₁, …, θₙ` be ground formulas with
`⊨_K ⋀_j A_M(θ_j) → D_{u,v}`. Then `Φ_{u,v}` has a unifier `σ` with `σ(p)` ground. -/
theorem lemma_3_11 (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ) (θs : List Formula)
    (hθ : ∀ θ ∈ θs, Ground θ)
    (hfin : imp (bigAnd (θs.map (axiomA k P))) (targetD k u v) ∈ K) :
    ∃ σ : ℕ → Formula, Ground (σ 0) ∧ (phiF k P u v).subst σ ∈ K := by
  have hfin' : Valid (imp (bigAnd (θs.map (inst (axiomA k P (var 0))))) (targetD k u v)) := by
    have h : θs.map (inst (axiomA k P (var 0))) = θs.map (axiomA k P) :=
      List.map_congr_left fun θ _ => inst_axiomA k P θ
    rw [h]
    exact mem_K_iff_valid.1 hfin
  obtain ⟨σ, hσ, hval⟩ := compression (hubF k) (deltaF k) (targetD k u v) (axiomA k P (var 0))
    (depthBound P) (ground_hubF k) (ground_deltaF k) (ground_targetD k u v) (delta_hub k)
    (axiomA_relativized k P) (vdepth_axiomA_le k P) θs hθ hfin'
  exact ⟨fun _ => σ, hσ, mem_K_iff_valid.2 hval⟩

end KUnif
