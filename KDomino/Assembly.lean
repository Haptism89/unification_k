module

public import KDomino.Extraction
public import KDomino.Markers
public import KUnif.Compression

/-! # Reduction interfaces, V8 §§3–6.
The generic compression theorem is used in its general form. The raw feedback
variant is intentional. All remaining hypotheses are exposed in the theorem
statements rather than introduced as axioms or placeholder proof terms.
-/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

theorem empty_raw_unifiable (D : Tileset 0) : Unifiable (psiRaw D) := by
  rw [unifiable_iff]
  refine ⟨fun _ => top, ?_⟩
  intro W R V x
  simp [psiRaw]

/-- The finite obstruction really gives an ordinary ground substitution for
    the one-variable raw-feedback formula. -/
theorem obstruction_unifies {n : ℕ} (D : Tileset n) (h : FiniteObstruction D) :
    ∃ σ : Formula, Ground σ ∧ Valid (inst (psiRaw D) σ) := by
  by_cases hn : n = 0
  · refine ⟨top, ground_top, ?_⟩
    intro W R V x
    simp [psiRaw, hn, inst]
  · obtain ⟨θs, hθ, hfin⟩ := h
    have hmap : θs.map (inst (B D (var 0))) = θs.map (B D) :=
      List.map_congr_left fun θ _ => inst_B D θ
    have hfin' : Valid (imp (bigAnd (θs.map (inst (B D (var 0))))) bot) := by
      rw [hmap]
      exact hfin
    obtain ⟨σ, hσ, hv⟩ := compression (hubTag n) (tileTag n) bot (B D (var 0)) 3
      (ground_hubTag n) (ground_tileTag n) ground_bot
      (fun W R V x ht => tile_returns n x ht)
      (body_relativized (tileTag n) (localF D) (ground_tileTag n) (ground_localF D))
      (body_depth (tileTag n) (localF D) (ground_tileTag n) (ground_localF D))
      θs hθ hfin'
    refine ⟨σ, hσ, ?_⟩
    simpa only [psiRaw, ite_eq_right hn] using hv

theorem unifiable_of_obstruction {n : ℕ} (D : Tileset n) (h : FiniteObstruction D) :
    Unifiable (psiRaw D) := by
  obtain ⟨σ, _, hv⟩ := obstruction_unifies D h
  exact ⟨fun _ => σ, mem_K_iff_valid.2 hv⟩

private theorem subst_listAnd (s : ℕ → Formula) :
    ∀ l : List Formula, (bigAnd l).subst s = bigAnd (l.map (Formula.subst s))
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
      rw [bigAnd, subst_and, subst_listAnd s (b :: l)]
      rfl

private theorem subst_rawBoxIt (s : ℕ → Formula) (a : Formula) :
    ∀ k, (boxIt k a).subst s = boxIt k (a.subst s)
  | 0 => rfl
  | k + 1 => by simp [boxIt, subst_rawBoxIt s a k]

/-- Syntactic one-variable support in exactly the existing OnlyP definition. -/
theorem onlyP_psiRaw {n : ℕ} (D : Tileset n) : OnlyP (psiRaw D) := by
  apply onlyP_of_subst_eq
  by_cases hn : n = 0
  · simp [psiRaw, hn]
  · have hB : (B D (var 0)).subst (fun _ => var 0) = B D (var 0) :=
      inst_B D (var 0)
    have hU := (ground_hubTag n).subst_eq (fun _ => var 0)
    simp only [psiRaw, ite_eq_right hn, gammaF, subst_imp, subst_and, subst_listAnd,
      List.map_map, Function.comp_def, subst_rawBoxIt, hB, hU, subst_var, Formula.neg, subst_bot]

/-- A fixed pointed frame falsifying a formula under every valuation.
    Worlds are Type, exactly as in KUnif.K. -/
def UniformRefuter (a : Formula) : Prop :=
  ∃ (W : Type) (R : W → W → Prop) (x : W), ∀ V : ℕ → Set W, ¬ Sat R V x a

/-- The substitution lemma eliminates *all* substitutions, not just ground ones. -/
theorem not_unifiable_of_uniform {a : Formula} (h : UniformRefuter a) : ¬ Unifiable a := by
  rintro ⟨s, hs⟩
  obtain ⟨W, R, x, hx⟩ := h
  let V : ℕ → Set W := fun _ => ∅
  have hv := mem_K_iff_valid.1 hs W R V x
  exact hx _ ((sat_subst s a x).1 hv)

/-- Structural sufficient conditions for universal truth of B(a) at a hub.
    These conditions will be established by the marked grid construction. -/
theorem body_of_graph {W : Type} {R : W → W → Prop} {V : ℕ → Set W}
    (T L a : Formula) (x : W)
    (hne : ∃ y, targetRel R V T x y)
    (hL : ∀ y, targetRel R V T x y → Sat R V y L)
    (hclosed : ∀ y z, targetRel R V T x y → targetRel R V T y z → targetRel R V T x z)
    (hcr : ∀ v y z, targetRel R V T x v → targetRel R V T v y → targetRel R V T v z →
      ∃ w, targetRel R V T y w ∧ targetRel R V T z w) : Sat R V x (bodyF T L a) := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨(sat_gdia_rel T top x).2 ⟨y, hy, trivial⟩, ?_, ?_⟩
  · apply (sat_gbox_rel T (and L (crF T a)) x).2
    intro v hv
    refine ⟨hL v hv, ?_⟩
    intro h
    obtain ⟨y', hvy, hya⟩ := (sat_gdia_rel T (gbox T a) v).1 h
    apply (sat_gbox_rel T (gdia T a) v).2
    intro z hvz
    obtain ⟨w, hyw, hzw⟩ := hcr v y' z hv hvy hvz
    exact (sat_gdia_rel T a z).2 ⟨w, hzw, (sat_gbox_rel T a y').1 hya w hyw⟩
  · intro h
    apply (sat_gbox_rel T (gbox T a) x).2
    intro y' hy'
    apply (sat_gbox_rel T a y').2
    intro z hyz
    exact (sat_gbox_rel T a x).1 h z (hclosed y' z hy' hyz)

/-- In a frame with a unique U-world the raw feedback guard holds at it,
    irrespective of the argument formula and of path length. -/
theorem gamma_at_unique_hub {W : Type} {R : W → W → Prop} {V : ℕ → Set W}
    (U a : Formula) (d : ℕ) (x : W)
    (hx : Sat R V x U) (hu : ∀ y, Sat R V y U → y = x) :
    Sat R V x (gammaF U d a) := by
  apply (sat_gammaF U d a x).2
  refine ⟨hx, ?_, ?_⟩
  · intro ha r _ _ y _ hy
    rw [hu y hy]
    exact ha
  · intro ha r _ _ y _ hy
    rw [hu y hy]
    exact ha

/-- This is an intermediate two-obligation interface for the raw reduction.
    No unconditional undecidability declaration is introduced here. -/
theorem reduction_from_obligations {n : ℕ} (D : Tileset n)
    (hpos : ¬ D.Tileable → FiniteObstruction D)
    (hneg : D.Tileable → UniformRefuter (psiRaw D)) : MainReduction D := by
  constructor
  · intro h
    exact unifiable_of_obstruction D (hpos h)
  · intro h ht
    exact not_unifiable_of_uniform (hneg ht) h

end KDomino
