module

public import KUnif.Semantics

/-!
# Finitely many instances (Lemma 3.5) and the properties of `A_M` (Lemma 3.9)

* `inst_axiomA`: the instance `A_M(σ)` of `A_M(p)` is `axiomA k P σ`;
* `delta_hub`: `⊨_K δ → (¬μ₀ ∧ ◇μ₀)`;
* `axiomA_relativized` (Lemma 3.9 (i)): `⊨_K A_M(p) ↔ A_M(δ ∧ p)`;
* `vdepth_axiomA_le` (Lemma 3.9 (ii)): every occurrence of `p` in `A_M(p)` has depth at most `d`;
* `equations` (Lemma 3.5): if `u ≈_P v`, then finitely many ground instances of `A_M` imply
  `D_{u,v}` in `K`.
-/

@[expose] public section

namespace KUnif

open Formula

/-! ### Instances of `A_M` -/

private theorem inst_imp (φ ψ σ : Formula) : inst (imp φ ψ) σ = imp (inst φ σ) (inst ψ σ) :=
  rfl

private theorem inst_and (φ ψ σ : Formula) : inst (and φ ψ) σ = and (inst φ σ) (inst ψ σ) :=
  rfl

private theorem inst_box (φ σ : Formula) : inst (box φ) σ = box (inst φ σ) := rfl

private theorem inst_iff (φ ψ σ : Formula) : inst (iff φ ψ) σ = iff (inst φ σ) (inst ψ σ) :=
  rfl

private theorem inst_tbox (k : ℕ) (F σ : Formula) : inst (tbox k F) σ = tbox k (inst F σ) := by
  simp only [tbox, inst_box, inst_imp, (ground_deltaF k).inst_eq]

private theorem inst_lbox (k a : ℕ) (F σ : Formula) :
    inst (lbox k a F) σ = lbox k a (inst F σ) := by
  simp only [lbox, inst_box, inst_imp, inst_tbox, (ground_edgeF k a).inst_eq]

private theorem inst_wbox (k : ℕ) (F σ : Formula) :
    ∀ w : List ℕ, inst (wbox k w F) σ = wbox k w (inst F σ)
  | [] => rfl
  | a :: w => (inst_lbox k a _ σ).trans (congrArg (lbox k a) (inst_wbox k F σ w))

private theorem inst_bigAnd (σ : Formula) :
    ∀ l : List Formula, inst (bigAnd l) σ = bigAnd (l.map fun φ => inst φ σ)
  | [] => rfl
  | [φ] => rfl
  | φ :: ψ :: l => by
      rw [bigAnd, inst_and, inst_bigAnd σ (ψ :: l)]
      rfl

/-- The instance `A_M(σ)` of `A_M(p)` is `axiomA k P σ`. -/
theorem inst_axiomA (k : ℕ) (P : List (List ℕ × List ℕ)) (σ : Formula) :
    inst (axiomA k P (var 0)) σ = axiomA k P σ := by
  simp only [axiomA, inst_and, inst_bigAnd, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro e _
    simp [inst_tbox, inst_iff, inst_wbox]
  · apply List.map_congr_left
    intro a _
    simp [inst_imp, inst_tbox, inst_lbox]

/-! ### `δ → (¬μ₀ ∧ ◇μ₀)` -/

/-- `⊨_K δ → (¬μ₀ ∧ ◇μ₀)`. -/
theorem delta_hub (k : ℕ) : ∀ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (w : W),
    Sat R V w (deltaF k) → ¬ Sat R V w (hubF k) ∧ ∃ v, R w v ∧ Sat R V v (hubF k) := by
  intro W R V w h
  simp only [deltaF, sat_and] at h
  refine ⟨fun hU => ?_, (sat_dia w _).1 h.2⟩
  have h1 := h.1
  simp only [cellF, mu, sat_and, sat_bigAnd, List.mem_map, List.mem_range] at h1
  have h0 := h1.2.2 _ ⟨0, by omega, rfl⟩
  simp only [hubF, mu, sat_and] at hU
  exact h0 hU.2.1

/-! ### Lemma 3.9 (i): relativization to the worlds satisfying `δ` -/

section Relativization

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

private theorem tbox_congr {k : ℕ} {F G : Formula}
    (h : ∀ y, Sat R V y (deltaF k) → (Sat R V y F ↔ Sat R V y G)) (x : W) :
    Sat R V x (tbox k F) ↔ Sat R V x (tbox k G) := by
  simp only [tbox, sat_box, sat_imp]
  exact forall_congr' fun y => imp_congr_right fun _ =>
    ⟨fun hF hT => (h y hT).1 (hF hT), fun hG hT => (h y hT).2 (hG hT)⟩

private theorem lbox_congr {k a : ℕ} {F G : Formula}
    (h : ∀ y, Sat R V y (deltaF k) → (Sat R V y F ↔ Sat R V y G)) (x : W) :
    Sat R V x (lbox k a F) ↔ Sat R V x (lbox k a G) := by
  simp only [lbox, sat_box, sat_imp]
  exact forall_congr' fun y => imp_congr_right fun _ => imp_congr_right fun _ =>
    tbox_congr h y

private theorem wbox_congr {k : ℕ} {F G : Formula}
    (h : ∀ y, Sat R V y (deltaF k) → (Sat R V y F ↔ Sat R V y G)) :
    ∀ (w : List ℕ) (x : W), Sat R V x (deltaF k) →
      (Sat R V x (wbox k w F) ↔ Sat R V x (wbox k w G))
  | [], x, hx => h x hx
  | a :: w, x, _ => by
      simp only [wbox, List.foldr_cons]
      exact lbox_congr (fun y hy => wbox_congr h w y hy) x

end Relativization

/-- **Lemma 3.9 (i).** `⊨_K A_M(p) ↔ A_M(δ ∧ p)`. -/
theorem axiomA_relativized (k : ℕ) (P : List (List ℕ × List ℕ)) :
    Valid (iff (axiomA k P (var 0)) (inst (axiomA k P (var 0)) (and (deltaF k) (var 0)))) := by
  intro W R V x
  rw [inst_axiomA]
  have h : ∀ y, Sat R V y (deltaF k) →
      (Sat R V y (var 0) ↔ Sat R V y (and (deltaF k) (var 0))) := by
    intro y hy
    simp [hy]
  simp only [sat_iff, axiomA, sat_and, sat_bigAnd, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine and_congr (forall_congr' fun e => imp_congr_right fun _ => ?_)
    (forall_congr' fun a => imp_congr_right fun _ => ?_)
  · refine tbox_congr (fun y hy => ?_) x
    simp only [sat_iff]
    rw [wbox_congr h e.1 y hy, wbox_congr h e.2 y hy]
  · simp only [sat_imp]
    rw [tbox_congr h x, tbox_congr (fun y _ => lbox_congr h y) x]

/-! ### Lemma 3.9 (ii): the depth of `p` in `A_M(p)` -/

private theorem vdepth_of_ground : ∀ {φ : Formula}, Ground φ → vdepth φ = 0
  | .var _, h => by simp at h
  | .top, _ => rfl
  | .bot, _ => rfl
  | .and φ ψ, h => by
      rw [ground_and] at h
      simp [vdepth, vdepth_of_ground h.1, vdepth_of_ground h.2]
  | .or φ ψ, h => by
      rw [ground_or] at h
      simp [vdepth, vdepth_of_ground h.1, vdepth_of_ground h.2]
  | .imp φ ψ, h => by
      rw [ground_imp] at h
      simp [vdepth, vdepth_of_ground h.1, vdepth_of_ground h.2]
  | .box φ, h => by
      rw [ground_box] at h
      simp [vdepth, show hasVar φ = false from h]

private theorem vdepth_tbox {k : ℕ} {F : Formula} (h : hasVar F = true) :
    vdepth (tbox k F) = vdepth F + 1 := by
  simp [tbox, vdepth, hasVar, h, vdepth_of_ground (ground_deltaF k)]

private theorem hasVar_tbox {k : ℕ} {F : Formula} (h : hasVar F = true) :
    hasVar (tbox k F) = true := by
  simp [tbox, hasVar, h]

private theorem vdepth_lbox {k a : ℕ} {F : Formula} (h : hasVar F = true) :
    vdepth (lbox k a F) = vdepth F + 2 := by
  simp [lbox, vdepth, hasVar, hasVar_tbox h, vdepth_tbox h, vdepth_of_ground (ground_edgeF k a)]

private theorem hasVar_lbox {k a : ℕ} {F : Formula} (h : hasVar F = true) :
    hasVar (lbox k a F) = true := by
  simp [lbox, hasVar, hasVar_tbox h]

private theorem wbox_var (k : ℕ) :
    ∀ w : List ℕ, hasVar (wbox k w (var 0)) = true ∧
      vdepth (wbox k w (var 0)) = 2 * w.length
  | [] => ⟨rfl, rfl⟩
  | a :: w => by
      have ih := wbox_var k w
      simp only [wbox, List.foldr_cons] at ih ⊢
      refine ⟨hasVar_lbox ih.1, ?_⟩
      rw [vdepth_lbox ih.1, ih.2, List.length_cons]
      omega

private theorem vdepth_bigAnd {n : ℕ} :
    ∀ {l : List Formula}, (∀ φ ∈ l, vdepth φ ≤ n) → vdepth (bigAnd l) ≤ n
  | [], _ => by simp [bigAnd, vdepth]
  | [φ], h => by simpa [bigAnd] using h
  | φ :: ψ :: l, h => by
      rw [bigAnd]
      simp only [vdepth, max_le_iff]
      exact ⟨h φ (by simp), vdepth_bigAnd fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)⟩

private theorem le_maxRelLen :
    ∀ {P : List (List ℕ × List ℕ)} {e : List ℕ × List ℕ}, e ∈ P →
      e.1.length ≤ maxRelLen P ∧ e.2.length ≤ maxRelLen P
  | [], _, h => by simp at h
  | e' :: P, e, h => by
      simp only [maxRelLen, List.foldr_cons] at *
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := le_maxRelLen h
        simp only [maxRelLen] at this
        omega

/-- **Lemma 3.9 (ii).** Every occurrence of `p` in `A_M(p)` has depth at most `d`. -/
theorem vdepth_axiomA_le (k : ℕ) (P : List (List ℕ × List ℕ)) :
    vdepth (axiomA k P (var 0)) ≤ depthBound P := by
  simp only [axiomA, vdepth, depthBound, max_le_iff]
  constructor
  · apply vdepth_bigAnd
    simp only [List.mem_map]
    rintro φ ⟨e, he, rfl⟩
    have h1 := wbox_var k e.1
    have h2 := wbox_var k e.2
    have hl := le_maxRelLen he
    rw [vdepth_tbox (by simp [iff, hasVar, h1.1])]
    simp only [iff, vdepth, h1.2, h2.2]
    omega
  · apply vdepth_bigAnd
    simp only [List.mem_map]
    rintro φ ⟨a, _, rfl⟩
    have hp : hasVar (var 0) = true := rfl
    simp only [vdepth, vdepth_tbox hp, vdepth_tbox (hasVar_lbox (a := a) (k := k) hp),
      vdepth_lbox (k := k) (a := a) hp]
    simp

/-! ### Lemma 3.5: finitely many instances -/

/-- The instances `A_M(θ)`, `θ ∈ θs`, imply `G` at every world of every Kripke model. -/
private def Ent (k : ℕ) (P : List (List ℕ × List ℕ)) (θs : List Formula) (G : Formula) :
    Prop :=
  ∀ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (w : W),
    (∀ θ ∈ θs, Sat R V w (axiomA k P θ)) → Sat R V w G

/-- Finitely many ground instances of `A_M` imply `□(δ → ([x]χ ↔ [y]χ))`. -/
private def Der (k : ℕ) (P : List (List ℕ × List ℕ)) (x y : List ℕ) : Prop :=
  ∃ θs : List Formula, (∀ θ ∈ θs, Ground θ) ∧
    Ent k P θs (tbox k (iff (wbox k x (chiF k)) (wbox k y (chiF k))))

private theorem wbox_append (k : ℕ) (x y : List ℕ) (F : Formula) :
    wbox k (x ++ y) F = wbox k x (wbox k y F) := by
  simp [wbox, List.foldr_append]

private theorem der_refl (k : ℕ) (P : List (List ℕ × List ℕ)) (x : List ℕ) : Der k P x x :=
  ⟨[], by simp, fun _ _ _ _ _ => by simp [tbox]⟩

private theorem der_symm {k : ℕ} {P : List (List ℕ × List ℕ)} {x y : List ℕ}
    (h : Der k P x y) : Der k P y x := by
  obtain ⟨θs, hg, he⟩ := h
  refine ⟨θs, hg, fun W R V w hw => ?_⟩
  have := he W R V w hw
  simp only [tbox, sat_box, sat_imp, sat_iff] at this ⊢
  exact fun v hv hT => (this v hv hT).symm

private theorem der_trans {k : ℕ} {P : List (List ℕ × List ℕ)} {x y z : List ℕ}
    (h1 : Der k P x y) (h2 : Der k P y z) : Der k P x z := by
  obtain ⟨θs, hg, he⟩ := h1
  obtain ⟨θs', hg', he'⟩ := h2
  refine ⟨θs ++ θs', fun θ hθ => ?_, fun W R V w hw => ?_⟩
  · rcases List.mem_append.1 hθ with h | h
    · exact hg θ h
    · exact hg' θ h
  have a1 := he W R V w fun θ hθ => hw θ (List.mem_append_left _ hθ)
  have a2 := he' W R V w fun θ hθ => hw θ (List.mem_append_right _ hθ)
  simp only [tbox, sat_box, sat_imp, sat_iff] at a1 a2 ⊢
  exact fun v hv hT => (a1 v hv hT).trans (a2 v hv hT)

/-- Adding a left context: from `□(δ → (λ ↔ λ'))` to `□(δ → ([α]λ ↔ [α]λ'))`, one instance of the
second part of `A_M` for each letter of `α` (case (ii) of the proof of Lemma 3.5). -/
private theorem ent_context {k : ℕ} {P : List (List ℕ × List ℕ)} {F G : Formula}
    (hF : Ground F) (hG : Ground G) :
    ∀ (α : List ℕ), LettersBelow k α → ∀ θs : List Formula, (∀ θ ∈ θs, Ground θ) →
      Ent k P θs (tbox k (iff F G)) →
      ∃ θs' : List Formula, (∀ θ ∈ θs', Ground θ) ∧
        Ent k P θs' (tbox k (iff (wbox k α F) (wbox k α G)))
  | [], _, θs, hg, he => ⟨θs, hg, he⟩
  | a :: α, hα, θs, hg, he => by
      obtain ⟨θs', hg', he'⟩ :=
        ent_context hF hG α (fun b hb => hα b (List.mem_cons_of_mem a hb)) θs hg he
      have ha : a < k := hα a List.mem_cons_self
      refine ⟨iff (wbox k α F) (wbox k α G) :: θs', ?_, fun W R V w hw => ?_⟩
      · intro θ hθ
        rcases List.mem_cons.1 hθ with rfl | h
        · simp [hF, hG]
        · exact hg' θ h
      have hT := he' W R V w fun θ hθ => hw θ (List.mem_cons_of_mem _ hθ)
      have hAx := hw _ List.mem_cons_self
      simp only [axiomA, sat_and, sat_bigAnd, List.mem_map, List.mem_range] at hAx
      have hcl := hAx.2 _ ⟨a, ha, rfl⟩
      simp only [sat_imp] at hcl
      have hl := hcl hT
      simp only [wbox, List.foldr_cons]
      simp only [tbox, lbox, sat_box, sat_imp, sat_iff] at hl ⊢
      intro y hy hTy
      constructor
      · intro h1 z hz hE t ht hTt
        exact (hl y hy hTy z hz hE t ht hTt).1 (h1 z hz hE t ht hTt)
      · intro h1 z hz hE t ht hTt
        exact (hl y hy hTy z hz hE t ht hTt).2 (h1 z hz hE t ht hTt)

private theorem der_step {k : ℕ} {P : List (List ℕ × List ℕ)} {α β : List ℕ}
    {e : List ℕ × List ℕ} (he : e ∈ P) (hα : LettersBelow k α) :
    Der k P (α ++ e.1 ++ β) (α ++ e.2 ++ β) := by
  have h0 : Ent k P [wbox k β (chiF k)]
      (tbox k (iff (wbox k e.1 (wbox k β (chiF k))) (wbox k e.2 (wbox k β (chiF k))))) := by
    intro W R V w hw
    have hAx := hw _ List.mem_cons_self
    simp only [axiomA, sat_and, sat_bigAnd, List.mem_map] at hAx
    exact hAx.1 _ ⟨e, he, rfl⟩
  obtain ⟨θs, hg, hent⟩ := ent_context (by simp) (by simp) α hα _ (by simp) h0
  refine ⟨θs, hg, ?_⟩
  simpa only [wbox_append] using hent

private theorem lettersBelow_append {k : ℕ} {x y : List ℕ} :
    LettersBelow k (x ++ y) ↔ LettersBelow k x ∧ LettersBelow k y := by
  simp only [LettersBelow, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

private theorem der_of_wordEq {k : ℕ} {P : List (List ℕ × List ℕ)} {u : List ℕ}
    (hP : PresBelow k P) (hu : LettersBelow k u) :
    ∀ {v : List ℕ}, WordEq P u v → LettersBelow k v ∧ Der k P u v := by
  intro v h
  induction h with
  | refl => exact ⟨hu, der_refl k P u⟩
  | tail _ hbc ih =>
      obtain ⟨hb, hder⟩ := ih
      rcases hbc with ⟨α, β, e, he, rfl, rfl⟩ | ⟨α, β, e, he, rfl, rfl⟩
      · simp only [lettersBelow_append] at hb ⊢
        exact ⟨⟨⟨hb.1.1, (hP e he).2⟩, hb.2⟩, der_trans hder (der_step he hb.1.1)⟩
      · simp only [lettersBelow_append] at hb ⊢
        exact ⟨⟨⟨hb.1.1, (hP e he).1⟩, hb.2⟩, der_trans hder (der_symm (der_step he hb.1.1))⟩

/-- **Lemma 3.5** (finitely many instances). If `u ≈_P v`, then there are ground formulas
`θ₁, …, θₙ` such that `⊨_K ⋀_j A_M(θ_j) → D_{u,v}`. -/
theorem equations (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ)
    (hP : PresBelow k P) (hu : LettersBelow k u) (h : WordEq P u v) :
    ∃ θs : List Formula, (∀ θ ∈ θs, Ground θ) ∧
      Valid (imp (bigAnd (θs.map (inst (axiomA k P (var 0))))) (targetD k u v)) := by
  obtain ⟨θs, hg, he⟩ := (der_of_wordEq hP hu h).2
  refine ⟨θs, hg, fun W R V w => ?_⟩
  simp only [sat_imp, sat_bigAnd, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, inst_axiomA]
  exact he W R V w

end KUnif
