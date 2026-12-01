module

public import KDomino.Defs
public import Mathlib.Tactic.FinCases

/-! # Ground tags, guarded modalities, and the compression prerequisites.
All semantics is KUnif.Sat, including all valuation quantifiers. -/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

@[simp] theorem ground_bitF (j : ℕ) : Ground (bitF j) := by simp [bitF]
@[simp] theorem ground_highF (m : ℕ) : Ground (highF m) := by simp [highF]
@[simp] theorem ground_b (n : ℕ) : Ground (phaseBitB n) := by simp [phaseBitB]
@[simp] theorem ground_c (n : ℕ) : Ground (phaseBitC n) := by simp [phaseBitC]
@[simp] theorem ground_hubTag (n : ℕ) : Ground (hubTag n) := by simp [hubTag]
@[simp] theorem ground_tileTag (n : ℕ) : Ground (tileTag n) := by simp [tileTag]
@[simp] theorem ground_phaseF (n : ℕ) (i : Fin 3) : Ground (phaseF n i) := by
  unfold phaseF
  split
  · simp
  · split <;> simp
@[simp] theorem ground_literalF (c j : ℕ) : Ground (literalF c j) := by
  unfold literalF
  split <;> simp
@[simp] theorem ground_patternF (k c : ℕ) : Ground (patternF k c) := by
  apply ground_bigAnd.2
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
  exact ground_literalF c j
@[simp] theorem ground_labelF (n : ℕ) (t : Fin n) : Ground (labelF n t) := by
  apply ground_bigOr.2
  intro a ha
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
  exact ground_patternF (bitWidth n) c

theorem ground_allF {n : ℕ} {f : Fin n → Formula} (h : ∀ i, Ground (f i)) :
    Ground (allF f) := by
  apply ground_bigAnd.2
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact h i

theorem ground_someF {n : ℕ} {f : Fin n → Formula} (h : ∀ i, Ground (f i)) :
    Ground (someF f) := by
  apply ground_bigOr.2
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact h i

@[simp] theorem ground_gbox {T a : Formula} : Ground (gbox T a) ↔ Ground T ∧ Ground a := by
  simp [gbox]
@[simp] theorem ground_gdia {T a : Formula} : Ground (gdia T a) ↔ Ground T ∧ Ground a := by
  simp [gdia]

@[simp] theorem ground_allowedF {n : ℕ} (R : Fin n → Fin n → Bool) (t : Fin n) :
    Ground (allowedF R t) := by
  unfold allowedF
  apply ground_someF
  intro u
  split <;> simp

@[simp] theorem ground_localF {n : ℕ} (D : Tileset n) : Ground (localF D) := by
  unfold localF
  apply ground_and.2
  constructor
  · apply ground_allF
    intro i
    simp
  · apply ground_allF
    intro i
    apply ground_allF
    intro t
    simp

section Truth
variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

@[simp] theorem sat_gbox (T a : Formula) (x : W) :
    Sat R V x (gbox T a) ↔ ∀ y, R x y → Sat R V y T → Sat R V y a := by
  simp [gbox]

@[simp] theorem sat_gdia (T a : Formula) (x : W) :
    Sat R V x (gdia T a) ↔ ∃ y, R x y ∧ Sat R V y T ∧ Sat R V y a := by
  simp [gdia]

/-- S is a relation on worlds, not a primitive modality or a frame restriction. -/
def targetRel (R : W → W → Prop) (V : ℕ → Set W) (T : Formula) (x y : W) : Prop :=
  R x y ∧ Sat R V y T

theorem sat_gbox_rel (T a : Formula) (x : W) :
    Sat R V x (gbox T a) ↔ ∀ y, targetRel R V T x y → Sat R V y a := by
  constructor
  · intro h y hy
    exact (sat_gbox T a x).1 h y hy.1 hy.2
  · intro h
    exact (sat_gbox T a x).2 fun y hxy hT => h y ⟨hxy, hT⟩

theorem sat_gdia_rel (T a : Formula) (x : W) :
    Sat R V x (gdia T a) ↔ ∃ y, targetRel R V T x y ∧ Sat R V y a := by
  rw [sat_gdia]
  simp only [targetRel, and_assoc]

theorem sat_gboxIt (T a : Formula) : ∀ (k : ℕ) (x : W),
    Sat R V x (gboxIt T k a) ↔ ∀ y, pathN (targetRel R V T) k x y → Sat R V y a
  | 0, x => by simp [gboxIt, pathN]
  | k + 1, x => by
      simp only [gboxIt, sat_gbox_rel, sat_gboxIt T a k, pathN_succ]
      constructor
      · rintro h y ⟨z, hxz, hzy⟩
        exact h z hxz y hzy
      · intro h z hxz y hzy
        exact h y ⟨z, hxz, hzy⟩

theorem tile_returns (n : ℕ) (x : W) (h : Sat R V x (tileTag n)) :
    ¬ Sat R V x (hubTag n) ∧ ∃ y, R x y ∧ Sat R V y (hubTag n) := by
  simpa only [tileTag, sat_and, sat_neg, sat_dia] using h.2

/-- T-worlds never have phase bits 11, because their high marker is true. -/
theorem phase_bits_not_both (n : ℕ) (x : W) (hT : Sat R V x (tileTag n)) :
    ¬ (Sat R V x (phaseBitB n) ∧ Sat R V x (phaseBitC n)) := by
  intro hbc
  exact hT.2.1 (show Sat R V x (hubTag n) from ⟨hT.1, hbc⟩)

/-- At every T-world, precisely one of the three phase formulas is true. -/
theorem phase_partition (n : ℕ) (x : W) (hT : Sat R V x (tileTag n)) :
    ∃! i : Fin 3, Sat R V x (phaseF n i) := by
  classical
  have hno := phase_bits_not_both n x hT
  by_cases hb : Sat R V x (phaseBitB n)
  · have hc : ¬ Sat R V x (phaseBitC n) := fun hc => hno ⟨hb, hc⟩
    refine ⟨1, ?_, ?_⟩
    · simp [phaseF, hb, hc]
    · intro i hi
      fin_cases i <;> simp_all [phaseF]
  · by_cases hc : Sat R V x (phaseBitC n)
    · refine ⟨2, ?_, ?_⟩
      · simp [phaseF, hb, hc]
      · intro i hi
        fin_cases i <;> simp_all [phaseF]
    · refine ⟨0, ?_, ?_⟩
      · simp [phaseF, hb, hc]
      · intro i hi
        fin_cases i <;> simp_all [phaseF]

/-- Fully arbitrary valuations; agreement is needed only at T-worlds. -/
theorem gbox_congr (T a b : Formula) (x : W)
    (h : ∀ y, Sat R V y T → (Sat R V y a ↔ Sat R V y b)) :
    Sat R V x (gbox T a) ↔ Sat R V x (gbox T b) := by
  simp only [sat_gbox]
  exact ⟨fun ha y hr ht => (h y ht).1 (ha y hr ht),
    fun hb y hr ht => (h y ht).2 (hb y hr ht)⟩

theorem gdia_congr (T a b : Formula) (x : W)
    (h : ∀ y, Sat R V y T → (Sat R V y a ↔ Sat R V y b)) :
    Sat R V x (gdia T a) ↔ Sat R V x (gdia T b) := by
  simp only [sat_gdia]
  constructor
  · rintro ⟨y, hr, ht, ha⟩
    exact ⟨y, hr, ht, (h y ht).1 ha⟩
  · rintro ⟨y, hr, ht, hb⟩
    exact ⟨y, hr, ht, (h y ht).2 hb⟩

/-- All occurrences of a in B(a) are evaluated at T-worlds. -/
theorem body_congr (T L a b : Formula) (x : W)
    (h : ∀ y, Sat R V y T → (Sat R V y a ↔ Sat R V y b)) :
    Sat R V x (bodyF T L a) ↔ Sat R V x (bodyF T L b) := by
  have hb (y : W) : Sat R V y (gbox T a) ↔ Sat R V y (gbox T b) :=
    gbox_congr T a b y h
  have hd (y : W) : Sat R V y (gdia T a) ↔ Sat R V y (gdia T b) :=
    gdia_congr T a b y h
  have hc (y : W) : Sat R V y (crF T a) ↔ Sat R V y (crF T b) := by
    simp only [crF, sat_imp]
    exact imp_congr (gdia_congr T (gbox T a) (gbox T b) y (fun z _ => hb z))
      (gbox_congr T (gdia T a) (gdia T b) y (fun z _ => hd z))
  have hcl : Sat R V x (clF T a) ↔ Sat R V x (clF T b) := by
    simp only [clF, sat_imp]
    exact imp_congr (hb x)
      (gbox_congr T (gbox T a) (gbox T b) x (fun y _ => hb y))
  simp only [bodyF, sat_and]
  exact and_congr Iff.rfl (and_congr
    (gbox_congr T (and L (crF T a)) (and L (crF T b)) x
      (fun y _ => and_congr Iff.rfl (hc y))) hcl)

end Truth

/-- Syntactic substitution distributes through B, since T,L are ground. -/
theorem inst_body (T L a θ : Formula) (hT : Ground T) (hL : Ground L) :
    inst (bodyF T L a) θ = bodyF T L (inst a θ) := by
  simp [inst, bodyF, crF, clF, gbox, gdia, dia, neg, hT.subst_eq, hL.subst_eq]

theorem inst_B {n : ℕ} (D : Tileset n) (θ : Formula) :
    inst (B D (var 0)) θ = B D θ := by
  exact inst_body (tileTag n) (localF D) (var 0) θ (ground_tileTag n) (ground_localF D)

/-- Relativization premise of the existing KUnif.compression theorem. -/
theorem body_relativized (T L : Formula) (hT : Ground T) (hL : Ground L) :
    Valid (iff (bodyF T L (var 0)) (inst (bodyF T L (var 0)) (and T (var 0)))) := by
  intro W R V x
  rw [sat_iff, inst_body T L _ _ hT hL]
  change Sat R V x (bodyF T L (var 0)) ↔ Sat R V x (bodyF T L (and T (var 0)))
  apply body_congr
  intro y ht
  exact ⟨fun hp => ⟨ht, hp⟩, fun h => h.2⟩

theorem ground_depth_zero {a : Formula} (h : Ground a) : vdepth a = 0 := by
  induction a with
  | var i => exact False.elim (not_ground_var i h)
  | top => rfl
  | bot => rfl
  | and a b ha hb =>
      obtain ⟨h₁, h₂⟩ := ground_and.1 h
      simp [vdepth, ha h₁, hb h₂]
  | or a b ha hb =>
      obtain ⟨h₁, h₂⟩ := ground_or.1 h
      simp [vdepth, ha h₁, hb h₂]
  | imp a b ha hb =>
      obtain ⟨h₁, h₂⟩ := ground_imp.1 h
      simp [vdepth, ha h₁, hb h₂]
  | box a _ => simp [vdepth, show hasVar a = false from ground_box.1 h]

/-- Counts occurrences of variables only, not the depth of the ground tags. -/
theorem body_depth (T L : Formula) (hT : Ground T) (hL : Ground L) :
    vdepth (bodyF T L (var 0)) ≤ 3 := by
  have hTv : hasVar T = false := hT
  have hLv : hasVar L = false := hL
  simp [bodyF, crF, clF, gbox, gdia, dia, neg, vdepth, hasVar,
    hTv, hLv, ground_depth_zero hT, ground_depth_zero hL]

end KDomino
