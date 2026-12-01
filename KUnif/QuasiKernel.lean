module

public import KUnif.Semantics

/-!
# Quasi-kernels and agreement (Definition 3.6, Lemma 3.7)

`Cs` is a list of class formulas (the paper's `C₁, …, C_N`); in a model they form a partition if
every world satisfies one of them (`hcov`) and two of them that hold at the same world are equal
(`hexcl`). `H` is the relation `hRel` (`x H y` iff `y ⊨ μ₀` and `x R^l y` for some
`1 ≤ l ≤ d+1`, with an arbitrary formula `Uf` in place of `μ₀`), and `E` (`eRel`) is `H`
restricted to pairs of worlds in different classes, with the modal operator
`⟨E⟩λ = ⋁_{C ∈ Cs} (C ∧ ⋁_{l=1}^{d+1} ◇^l(μ₀ ∧ ¬C ∧ λ))` (`ediaF`). In a partition, `x E y` iff
`x H y` and no class holds at both `x` and `y`, as in the paper.

* `IsQuasiKernel` (Definition 3.6);
* `qkF`: the ground formula `G` of the proof of Lemma 3.7 (`Q_i`, `S_i`, `G_i` are `qkDom`,
  `D ∧ C` and `qkRec`);
* `qkRec_spec`, `qkF_isQuasiKernel`: `G` defines a quasi-kernel of `E` in every model where the
  classes form a partition;
* `qk_agreement`, `lemma_3_7` (Lemma 3.7): if `G` has the same truth value at `x` and at every
  `y` with `x H y` or `x H² y`, then every `H`-successor of `x` satisfies the same classes as `x`.
-/

@[expose] public section

namespace KUnif

open Formula

/-! ### Definition 3.6: quasi-kernels -/

/-- `G` is independent for `E`: there are no `x, y ∈ G` with `x E y`. -/
def Independent {W : Type*} (E : W → W → Prop) (G : Set W) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ¬ E x y

/-- **Definition 3.6.** A quasi-kernel of `E` is an independent set `G` such that every
`x ∉ G` reaches `G` in one or two `E`-steps. -/
def IsQuasiKernel {W : Type*} (E : W → W → Prop) (G : Set W) : Prop :=
  Independent E G ∧ ∀ x ∉ G, ∃ z ∈ G, E x z ∨ ∃ y, E x y ∧ E y z

/-! ### The formula `G` -/

/-- `⋁_{l=1}^{d+1} ◇^l(Uf ∧ F)`: some `y` with `x H y` satisfies `F`. -/
def hdia (Uf : Formula) (d : ℕ) (F : Formula) : Formula :=
  bigOr ((List.range (d + 1)).map fun r => diaIt (r + 1) (and Uf F))

/-- `⟨E⟩F = ⋁_{C ∈ Cs} (C ∧ ⋁_{l=1}^{d+1} ◇^l(Uf ∧ ¬C ∧ F))`. -/
def ediaF (Uf : Formula) (d : ℕ) (Cs : List Formula) (F : Formula) : Formula :=
  bigOr (Cs.map fun C => and C (hdia Uf d (and (neg C) F)))

/-- `Q_i = Q_{i-1} ∧ ¬S_i ∧ ¬⟨E⟩S_i`, for `D = Q_{i-1}`, `C = C_i` and `S_i = Q_{i-1} ∧ C_i`. -/
def qkDom (Uf : Formula) (d : ℕ) (Cs : List Formula) (D C : Formula) : Formula :=
  and D (and (neg (and D C)) (neg (ediaF Uf d Cs (and D C))))

/-- The recursion of the proof of Lemma 3.7, for the domain `D = Q_{i-1}` and the remaining
classes `C_i, …, C_N`: `G_{i-1} = G_i ∨ (S_i ∧ ¬⟨E⟩G_i)` and `G_N = ⊥`. -/
def qkRec (Uf : Formula) (d : ℕ) (Cs : List Formula) : Formula → List Formula → Formula
  | _, [] => bot
  | D, C :: rest =>
      or (qkRec Uf d Cs (qkDom Uf d Cs D C) rest)
        (and (and D C) (neg (ediaF Uf d Cs (qkRec Uf d Cs (qkDom Uf d Cs D C) rest))))

/-- The formula `G = G₀` of Lemma 3.7, with `Q₀ = ⊤`. -/
def qkF (Uf : Formula) (d : ℕ) (Cs : List Formula) : Formula := qkRec Uf d Cs top Cs

theorem ground_hdia {Uf F : Formula} (hU : Ground Uf) (hF : Ground F) (d : ℕ) :
    Ground (hdia Uf d F) := by
  simp only [hdia, ground_bigOr, List.mem_map, List.mem_range]
  rintro φ ⟨r, -, rfl⟩
  simp [hU, hF]

theorem ground_ediaF {Uf F : Formula} {d : ℕ} {Cs : List Formula} (hU : Ground Uf)
    (hC : ∀ C ∈ Cs, Ground C) (hF : Ground F) : Ground (ediaF Uf d Cs F) := by
  simp only [ediaF, ground_bigOr, List.mem_map]
  rintro φ ⟨C, hCm, rfl⟩
  have := hC C hCm
  simp [this, ground_hdia hU (ground_and.2 ⟨ground_neg.2 this, hF⟩)]

theorem ground_qkRec {Uf : Formula} {d : ℕ} {Cs : List Formula} (hU : Ground Uf)
    (hC : ∀ C ∈ Cs, Ground C) :
    ∀ (rest : List Formula) (D : Formula), (∀ C ∈ rest, Ground C) → Ground D →
      Ground (qkRec Uf d Cs D rest)
  | [], _, _, _ => ground_bot
  | C :: rest, D, hr, hD => by
      have hC0 : Ground C := hr C (by simp)
      have hDom : Ground (qkDom Uf d Cs D C) := by
        simp [qkDom, hD, hC0, ground_ediaF hU hC (ground_and.2 ⟨hD, hC0⟩)]
      have hG := ground_qkRec (d := d) hU hC rest _ (fun C' h => hr C' (by simp [h])) hDom
      simp [qkRec, hG, hD, hC0, ground_ediaF hU hC hG]

theorem ground_qkF {Uf : Formula} {d : ℕ} {Cs : List Formula} (hU : Ground Uf)
    (hC : ∀ C ∈ Cs, Ground C) : Ground (qkF Uf d Cs) :=
  ground_qkRec hU hC Cs top hC ground_top

section Semantics

variable {W : Type*} (R : W → W → Prop) (V : ℕ → Set W) (Uf : Formula) (d : ℕ)
  (Cs : List Formula)

/-- The relation `H`: `y` satisfies `Uf` (the paper's `μ₀`) and is reached from `x` in `1, …, d+1`
steps. -/
def hRel (x y : W) : Prop :=
  ∃ r, 1 ≤ r ∧ r ≤ d + 1 ∧ pathN R r x y ∧ Sat R V y Uf

/-- The relation `E` of `⟨E⟩`: `x H y` and some class holds at `x` but not at `y`. -/
def eRel (x y : W) : Prop :=
  hRel R V Uf d x y ∧ ∃ C ∈ Cs, Sat R V x C ∧ ¬ Sat R V y C

theorem sat_hdia_iff (F : Formula) (w : W) :
    Sat R V w (hdia Uf d F) ↔ ∃ y, hRel R V Uf d w y ∧ Sat R V y F := by
  simp only [hdia, sat_bigOr, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨φ, ⟨r, hr, rfl⟩, h⟩
    rw [sat_diaIt] at h
    obtain ⟨y, hy, hU, hF⟩ := h
    exact ⟨y, ⟨r + 1, by omega, by omega, hy, hU⟩, hF⟩
  · rintro ⟨y, ⟨r, h1, h2, hy, hU⟩, hF⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact ⟨_, ⟨r', by omega, rfl⟩, (sat_diaIt _ _ _).2 ⟨y, hy, hU, hF⟩⟩

theorem sat_ediaF (F : Formula) (w : W) :
    Sat R V w (ediaF Uf d Cs F) ↔ ∃ y, eRel R V Uf d Cs w y ∧ Sat R V y F := by
  simp only [ediaF, sat_bigOr, List.mem_map, exists_exists_and_eq_and, sat_and,
    sat_hdia_iff, sat_neg]
  constructor
  · rintro ⟨C, hC, hCw, y, hy, hnC, hF⟩
    exact ⟨y, ⟨hy, C, hC, hCw, hnC⟩, hF⟩
  · rintro ⟨y, ⟨hy, C, hC, hCw, hnC⟩, hF⟩
    exact ⟨C, hC, hCw, y, hy, hnC, hF⟩

variable {R V Uf d Cs}

/-- The induction of the proof of Lemma 3.7: `G_{i-1} ⊆ Q_{i-1}`, `G_{i-1}` is independent for
`E`, and every world of `Q_{i-1}` outside `G_{i-1}` reaches `G_{i-1}` in one or two
`E`-steps. -/
theorem qkRec_spec
    (hexcl : ∀ w, ∀ C ∈ Cs, ∀ C' ∈ Cs, Sat R V w C → Sat R V w C' → C = C') :
    ∀ (rest : List Formula) (D : Formula), (∀ C ∈ rest, C ∈ Cs) →
      (∀ w, Sat R V w D → ∃ C ∈ rest, Sat R V w C) →
      (∀ w, Sat R V w (qkRec Uf d Cs D rest) → Sat R V w D) ∧
      (∀ x y, Sat R V x (qkRec Uf d Cs D rest) → Sat R V y (qkRec Uf d Cs D rest) →
        ¬ eRel R V Uf d Cs x y) ∧
      (∀ x, Sat R V x D → ¬ Sat R V x (qkRec Uf d Cs D rest) →
        ∃ y, eRel R V Uf d Cs x y ∧ (Sat R V y (qkRec Uf d Cs D rest) ∨
          ∃ z, eRel R V Uf d Cs y z ∧ Sat R V z (qkRec Uf d Cs D rest)))
  | [], D, _, hcov => by
      refine ⟨fun w h => by simp [qkRec] at h, fun x y h => by simp [qkRec] at h, ?_⟩
      intro x hx
      obtain ⟨C, hC, -⟩ := hcov x hx
      simp at hC
  | C :: rest, D, hsub, hcov => by
      set D' := qkDom Uf d Cs D C with hD'
      have hsub' : ∀ C' ∈ rest, C' ∈ Cs := fun C' h => hsub C' (by simp [h])
      have hCmem : C ∈ Cs := hsub C (by simp)
      have hcov' : ∀ w, Sat R V w D' → ∃ C' ∈ rest, Sat R V w C' := by
        intro w hw
        simp only [hD', qkDom, sat_and, sat_neg] at hw
        obtain ⟨C', hC', hw'⟩ := hcov w hw.1
        rcases List.mem_cons.1 hC' with rfl | hC'
        · exact absurd ⟨hw.1, hw'⟩ hw.2.1
        · exact ⟨C', hC', hw'⟩
      obtain ⟨ih1, ih2, ih3⟩ := qkRec_spec hexcl rest D' hsub' hcov'
      set G' := qkRec Uf d Cs D' rest with hG'
      have hG : ∀ w, Sat R V w (qkRec Uf d Cs D (C :: rest)) ↔
          Sat R V w G' ∨ ((Sat R V w D ∧ Sat R V w C) ∧
            ¬ ∃ y, eRel R V Uf d Cs w y ∧ Sat R V y G') := by
        intro w
        simp only [qkRec, ← hD', ← hG', sat_or, sat_and, sat_neg, sat_ediaF]
      have hD'iff : ∀ w, Sat R V w D' ↔ Sat R V w D ∧ ¬ (Sat R V w D ∧ Sat R V w C) ∧
          ¬ ∃ y, eRel R V Uf d Cs w y ∧ Sat R V y D ∧ Sat R V y C := by
        intro w
        simp only [hD', qkDom, sat_and, sat_neg, sat_ediaF]
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rcases (hG w).1 hw with h | h
        · exact ((hD'iff w).1 (ih1 w h)).1
        · exact h.1.1
      · intro x y hx hy hxy
        rcases (hG x).1 hx with hx | hx <;> rcases (hG y).1 hy with hy | hy
        · exact ih2 x y hx hy hxy
        · exact ((hD'iff x).1 (ih1 x hx)).2.2 ⟨y, hxy, hy.1⟩
        · exact hx.2 ⟨y, hxy, hy⟩
        · obtain ⟨-, C', hC', hxC', hyC'⟩ := hxy
          have := hexcl x C hCmem C' hC' hx.1.2 hxC'
          subst this
          exact hyC' hy.1.2
      · intro x hxD hxG
        have hxG' : ¬ Sat R V x G' := fun h => hxG ((hG x).2 (Or.inl h))
        by_cases hxC : Sat R V x C
        · -- `x ∈ V \ G`: it has an `E`-successor in `G'`
          have : ∃ y, eRel R V Uf d Cs x y ∧ Sat R V y G' := by
            by_contra hn
            exact hxG ((hG x).2 (Or.inr ⟨⟨hxD, hxC⟩, hn⟩))
          obtain ⟨y, hxy, hy⟩ := this
          exact ⟨y, hxy, Or.inl ((hG y).2 (Or.inl hy))⟩
        · by_cases hx' : Sat R V x D'
          · obtain ⟨y, hxy, hy⟩ := ih3 x hx' hxG'
            refine ⟨y, hxy, ?_⟩
            rcases hy with hy | ⟨z, hyz, hz⟩
            · exact Or.inl ((hG y).2 (Or.inl hy))
            · exact Or.inr ⟨z, hyz, (hG z).2 (Or.inl hz)⟩
          · -- `x` is an `E`-predecessor of some `v ∈ V`
            have : ∃ v, eRel R V Uf d Cs x v ∧ Sat R V v D ∧ Sat R V v C := by
              by_contra hn
              exact hx' ((hD'iff x).2 ⟨hxD, fun h => hxC h.2, hn⟩)
            obtain ⟨v, hxv, hvD, hvC⟩ := this
            refine ⟨v, hxv, ?_⟩
            by_cases hvG : Sat R V v (qkRec Uf d Cs D (C :: rest))
            · exact Or.inl hvG
            · right
              have : ∃ z, eRel R V Uf d Cs v z ∧ Sat R V z G' := by
                by_contra hn
                exact hvG ((hG v).2 (Or.inr ⟨⟨hvD, hvC⟩, hn⟩))
              obtain ⟨z, hvz, hz⟩ := this
              exact ⟨z, hvz, (hG z).2 (Or.inl hz)⟩

/-- In a model where the classes `Cs` form a partition, `G = qkF Uf d Cs` defines a
quasi-kernel of `E`. -/
theorem qkF_isQuasiKernel (hcov : ∀ w, ∃ C ∈ Cs, Sat R V w C)
    (hexcl : ∀ w, ∀ C ∈ Cs, ∀ C' ∈ Cs, Sat R V w C → Sat R V w C' → C = C') :
    IsQuasiKernel (eRel R V Uf d Cs) {w | Sat R V w (qkF Uf d Cs)} := by
  obtain ⟨-, hind, habs⟩ := qkRec_spec (Uf := Uf) (d := d) hexcl Cs top (fun _ h => h)
    (fun w _ => hcov w)
  refine ⟨fun x hx y hy => hind x y hx hy, fun x hx => ?_⟩
  obtain ⟨y, hxy, hy | ⟨z, hyz, hz⟩⟩ := habs x (sat_top x) hx
  · exact ⟨y, hy, Or.inl hxy⟩
  · exact ⟨z, hz, Or.inr ⟨y, hxy, hyz⟩⟩

/-- `x H² z` gives a path of length `2, …, 2d+2` from `x` to a world satisfying `Uf`. -/
theorem hRel_comp {x y z : W} (hxy : hRel R V Uf d x y) (hyz : hRel R V Uf d y z) :
    ∃ r, 1 ≤ r ∧ r ≤ 2 * (d + 1) ∧ pathN R r x z ∧ Sat R V z Uf := by
  obtain ⟨r, h1, h2, hp, -⟩ := hxy
  obtain ⟨s, h3, h4, hq, hU⟩ := hyz
  exact ⟨r + s, by omega, by omega, (pathN_add r s).2 ⟨y, hp, hq⟩, hU⟩

/-- Lemma 3.7 in one model: let the class formulas `Cs` partition the model. If `G = qkF Uf d Cs`
has the same truth value at `x` and at every `y` with `x H y` or `x H² y`, then every
`H`-successor of `x` satisfies the same classes as `x`. -/
theorem qk_agreement
    (hcov : ∀ w, ∃ C ∈ Cs, Sat R V w C)
    (hexcl : ∀ w, ∀ C ∈ Cs, ∀ C' ∈ Cs, Sat R V w C → Sat R V w C' → C = C')
    (x : W)
    (h1 : ∀ y, hRel R V Uf d x y → (Sat R V y (qkF Uf d Cs) ↔ Sat R V x (qkF Uf d Cs)))
    (h2 : ∀ y z, hRel R V Uf d x y → hRel R V Uf d y z →
      (Sat R V z (qkF Uf d Cs) ↔ Sat R V x (qkF Uf d Cs))) :
    ∀ y, hRel R V Uf d x y → ∀ C ∈ Cs, (Sat R V x C ↔ Sat R V y C) := by
  obtain ⟨-, hind, habs⟩ := qkRec_spec (Uf := Uf) (d := d) hexcl Cs top (fun _ h => h)
    (fun w _ => hcov w)
  intro y hxy
  by_contra hne
  -- `x E y`
  have hE : eRel R V Uf d Cs x y := by
    refine ⟨hxy, ?_⟩
    obtain ⟨C, hC, hCne⟩ := not_forall₂.1 hne
    by_cases hxC : Sat R V x C
    · exact ⟨C, hC, hxC, fun h => hCne ⟨fun _ => h, fun _ => hxC⟩⟩
    · have hyC : Sat R V y C := by tauto
      obtain ⟨C₀, hC₀, hxC₀⟩ := hcov x
      refine ⟨C₀, hC₀, hxC₀, fun hyC₀ => ?_⟩
      have := hexcl y C hC C₀ hC₀ hyC hyC₀
      subst this
      exact hxC hxC₀
  by_cases hxG : Sat R V x (qkF Uf d Cs)
  · exact hind x y hxG ((h1 y hxy).2 hxG) hE
  · obtain ⟨y', hxy', hy'⟩ := habs x (sat_top x) hxG
    rcases hy' with hy' | ⟨z, hy'z, hz⟩
    · exact hxG ((h1 y' hxy'.1).1 hy')
    · exact hxG ((h2 y' z hxy'.1 hy'z.1).1 hz)

end Semantics

/-- **Lemma 3.7** (agreement). Let `C₁, …, C_N` be ground formulas such that every world of
every Kripke model satisfies exactly one of them. Then there is a ground formula `G` with the
following property in every Kripke model: if `G` has the same truth value at `x` as at every `y`
with `x H y` or `x H² y`, then `y ⊨ C_i` whenever `x H y` and `x ⊨ C_i`. -/
theorem lemma_3_7 (Uf : Formula) (hU : Ground Uf) (d : ℕ) (Cs : List Formula)
    (hC : ∀ C ∈ Cs, Ground C)
    (hcov : ∀ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (w : W), ∃ C ∈ Cs, Sat R V w C)
    (hexcl : ∀ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (w : W), ∀ C ∈ Cs, ∀ C' ∈ Cs,
      Sat R V w C → Sat R V w C' → C = C') :
    ∃ G, Ground G ∧ ∀ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (x : W),
      (∀ y, (hRel R V Uf d x y ∨ ∃ z, hRel R V Uf d x z ∧ hRel R V Uf d z y) →
        (Sat R V x G ↔ Sat R V y G)) →
      ∀ y, hRel R V Uf d x y → ∀ C ∈ Cs, Sat R V x C → Sat R V y C := by
  refine ⟨qkF Uf d Cs, ground_qkF hU hC, fun W R V x hG y hxy C hC hxC => ?_⟩
  exact (qk_agreement (hcov W R V) (hexcl W R V) x
    (fun y hy => (hG y (Or.inl hy)).symm)
    (fun y z hy hz => (hG z (Or.inr ⟨y, hy, hz⟩)).symm) y hxy C hC).1 hxC

end KUnif
