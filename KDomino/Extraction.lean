module

public import KDomino.Semantics
public import KDomino.Geometry

/-! # V8 §4: structural part of canonical extraction.
The canonical model construction itself is deliberately an explicit outstanding
obligation. Here we prove that the *two ground saturation properties* imply
closure and confluence. No inference from ground truth to arbitrary valuations
on the original frame is made. The binary label partition is also a separate
obligation, not an axiom in this file.
-/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

section Semantics
variable {W : Type} {R : W → W → Prop} {V : ℕ → Set W}

@[simp] theorem sat_allF {n : ℕ} (f : Fin n → Formula) (x : W) :
    Sat R V x (allF f) ↔ ∀ i, Sat R V x (f i) := by
  rw [allF, sat_bigAnd]
  constructor
  · intro h i
    exact h (f i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  · intro h a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact h i

@[simp] theorem sat_someF {n : ℕ} (f : Fin n → Formula) (x : W) :
    Sat R V x (someF f) ↔ ∃ i, Sat R V x (f i) := by
  rw [someF, sat_bigOr]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact ⟨i, h⟩
  · rintro ⟨i, hi⟩
    exact ⟨f i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩

theorem sat_allowedF {n : ℕ} (r : Fin n → Fin n → Bool) (t : Fin n) (x : W) :
    Sat R V x (allowedF r t) ↔ ∃ u, r t u = true ∧ Sat R V x (labelF n u) := by
  rw [allowedF, sat_someF]
  constructor
  · rintro ⟨u, hu⟩
    cases h : r t u with
    | false => simp [h] at hu
    | true => exact ⟨u, h, by simpa [h] using hu⟩
  · rintro ⟨u, h, hu⟩
    exact ⟨u, by simpa [h] using hu⟩

theorem local_serial {n : ℕ} (D : Tileset n) (x : W) (i : Fin 3)
    (hL : Sat R V x (localF D)) (hi : Sat R V x (phaseF n i)) :
    (∃ y, targetRel R V (tileTag n) x y ∧ Sat R V y (phaseF n (i + 1))) ∧
    (∃ y, targetRel R V (tileTag n) x y ∧ Sat R V y (phaseF n (i + 2))) := by
  have h := (sat_allF _ x).1 hL.1 i hi
  exact ⟨(sat_gdia_rel _ _ x).1 h.1, (sat_gdia_rel _ _ x).1 h.2⟩

theorem local_compatible {n : ℕ} (D : Tileset n) {x y : W} {i : Fin 3} {t : Fin n}
    (hL : Sat R V x (localF D)) (hi : Sat R V x (phaseF n i))
    (ht : Sat R V x (labelF n t)) (hxy : targetRel R V (tileTag n) x y) :
    (Sat R V y (phaseF n (i + 1)) ∧ ∃ u, D.horizontal t u = true ∧ Sat R V y (labelF n u)) ∨
    (Sat R V y (phaseF n (i + 2)) ∧ ∃ u, D.vertical t u = true ∧ Sat R V y (labelF n u)) := by
  have h := (sat_allF _ x).1 hL.2 i
  have hbox := (sat_allF _ x).1 h t ⟨hi, ht⟩
  have hy := (sat_gbox_rel _ _ x).1 hbox y hxy
  rcases hy with hh | hv
  · exact Or.inl ⟨hh.1, (sat_allowedF D.horizontal t y).1 hh.2⟩
  · exact Or.inr ⟨hv.1, (sat_allowedF D.vertical t y).1 hv.2⟩

end Semantics

/-- The properties of the ground canonical frame needed in the proof.
`edge_of_tests` is the canonical relation identity (V8 (1)); `common_of_tests`
is the finite consistency separation argument. These are explicit hypotheses
until the canonical model existence and saturation are proved. -/
structure GroundSaturation {W : Type} (R : W → W → Prop) (V : ℕ → Set W)
    (T : Formula) : Prop where
  edge_of_tests : ∀ x y,
    (∀ a, Ground a → Sat R V x (gbox T a) → Sat R V y a) → targetRel R V T x y
  common_of_tests : ∀ y z,
    (∀ a, Ground a → Sat R V y (gbox T a) → ¬ Sat R V z (gbox T (neg a))) →
      ∃ w, targetRel R V T y w ∧ targetRel R V T z w

section Extract
variable {W : Type} {R : W → W → Prop} {V : ℕ → Set W} {T L : Formula} {x : W}

/-- Actual closure, derived only in a frame with the canonical accessibility property. -/
theorem visible_closed (hs : GroundSaturation R V T)
    (hB : ∀ a, Ground a → Sat R V x (bodyF T L a))
    {y z : W} (hxy : targetRel R V T x y) (hyz : targetRel R V T y z) :
    targetRel R V T x z := by
  apply hs.edge_of_tests
  intro a ha hx
  have hcl : Sat R V x (clF T a) := (hB a ha).2.2
  have hbox : Sat R V x (gbox T (gbox T a)) := hcl hx
  exact (sat_gbox_rel T a y).1 ((sat_gbox_rel T (gbox T a) x).1 hbox y hxy) z hyz

/-- Ground cuts exclude two successors with inconsistent combined box theories. -/
theorem visible_confluent (hs : GroundSaturation R V T)
    (hB : ∀ a, Ground a → Sat R V x (bodyF T L a))
    {v y z : W} (hv : targetRel R V T x v) (hy : targetRel R V T v y)
    (hz : targetRel R V T v z) : ∃ w, targetRel R V T y w ∧ targetRel R V T z w := by
  apply hs.common_of_tests
  intro a ha hya hzna
  have houter : Sat R V x (gbox T (and L (crF T a))) := (hB a ha).2.1
  have hcr := ((sat_gbox_rel T (and L (crF T a)) x).1 houter v hv).2
  have hd : Sat R V v (gdia T (gbox T a)) :=
    (sat_gdia_rel T (gbox T a) v).2 ⟨y, hy, hya⟩
  have hb : Sat R V v (gbox T (gdia T a)) := hcr hd
  have hzd := (sat_gbox_rel T (gdia T a) v).1 hb z hz
  obtain ⟨w, hzw, hwa⟩ := (sat_gdia_rel T a z).1 hzd
  exact (sat_gbox_rel T (neg a) z).1 hzna w hzw hwa

end Extract

/-- The result of §4.2, conditional only on the two explicit saturation properties
and the exact partition theorem for the binary tile codes. -/
theorem tileable_of_all_ground_tests {n : ℕ} (D : Tileset n)
    {W : Type} {R : W → W → Prop} {V : ℕ → Set W} (x : W)
    (hs : GroundSaturation R V (tileTag n))
    (hlabels : ∀ w, Sat R V w (tileTag n) → ∃! t : Fin n, Sat R V w (labelF n t))
    (hB : ∀ a, Ground a → Sat R V x (B D a)) : D.Tileable := by
  classical
  let X := {w : W // targetRel R V (tileTag n) x w}
  let phase : X → Fin 3 := fun w => Classical.choose (phase_partition n w.val w.property.2)
  let tile : X → Fin n := fun w => Classical.choose (hlabels w.val w.property.2)
  have hp (w : X) : Sat R V w.val (phaseF n (phase w)) :=
    (Classical.choose_spec (phase_partition n w.val w.property.2)).1
  have hpu (w : X) (i : Fin 3) (hi : Sat R V w.val (phaseF n i)) : i = phase w :=
    (Classical.choose_spec (phase_partition n w.val w.property.2)).2 i hi
  have ht (w : X) : Sat R V w.val (labelF n (tile w)) :=
    (Classical.choose_spec (hlabels w.val w.property.2)).1
  have htu (w : X) (t : Fin n) (ht' : Sat R V w.val (labelF n t)) : t = tile w :=
    (Classical.choose_spec (hlabels w.val w.property.2)).2 t ht'
  have hL (w : X) : Sat R V w.val (localF D) :=
    ((sat_gbox_rel (tileTag n) (and (localF D) (crF (tileTag n) bot)) x).1
      (hB bot ground_bot).2.1 w.val w.property).1
  have hclosed {y z : W} (hy : targetRel R V (tileTag n) x y)
      (hz : targetRel R V (tileTag n) y z) : targetRel R V (tileTag n) x z :=
    visible_closed (T := tileTag n) (L := localF D) hs hB hy hz
  have hcompat (a b : X) (hab : targetRel R V (tileTag n) a.val b.val) :
      (phase b = phase a + 1 ∧ D.horizontal (tile a) (tile b) = true) ∨
      (phase b = phase a + 2 ∧ D.vertical (tile a) (tile b) = true) := by
    rcases local_compatible D (hL a) (hp a) (ht a) hab with h | h
    · obtain ⟨hph, u, hok, hu⟩ := h
      rw [htu b u hu] at hok
      exact Or.inl ⟨(hpu b _ hph).symm, hok⟩
    · obtain ⟨hph, u, hok, hu⟩ := h
      rw [htu b u hu] at hok
      exact Or.inr ⟨(hpu b _ hph).symm, hok⟩
  have hneq : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i := by decide
  let G : PhaseGraph X D := {
    step := fun a b => targetRel R V (tileTag n) a.val b.val
    phase := phase
    tile := tile
    eastSerial := by
      intro a
      obtain ⟨y, hay, hy⟩ := (local_serial D a.val (phase a) (hL a) (hp a)).1
      let b : X := ⟨y, hclosed a.property hay⟩
      exact ⟨b, hay, (hpu b _ hy).symm⟩
    northSerial := by
      intro a
      obtain ⟨y, hay, hy⟩ := (local_serial D a.val (phase a) (hL a) (hp a)).2
      let b : X := ⟨y, hclosed a.property hay⟩
      exact ⟨b, hay, (hpu b _ hy).symm⟩
    proper := by
      intro a b hab heq
      rcases hcompat a b hab with h | h
      · exact (hneq (phase a)).1 (h.1.symm.trans heq)
      · exact (hneq (phase a)).2 (h.1.symm.trans heq)
    confluent := by
      intro a b c hab hac
      obtain ⟨w, hbw, hcw⟩ := visible_confluent (T := tileTag n) (L := localF D) hs hB a.property hab hac
      exact ⟨⟨w, hclosed b.property hbw⟩, hbw, hcw⟩
    horizontalOK := by
      intro a b hab hph
      rcases hcompat a b hab with h | h
      · exact h.2
      · exact False.elim (phases_distinct (phase a) (hph.symm.trans h.1))
    verticalOK := by
      intro a b hab hph
      rcases hcompat a b hab with h | h
      · exact False.elim (phases_distinct (phase a) (h.1.symm.trans hph))
      · exact h.2 }
  obtain ⟨w, hw, _⟩ := (sat_gdia_rel (tileTag n) top x).1 (hB bot ground_bot).1
  exact G.tileable ⟨w, hw⟩

end KDomino
