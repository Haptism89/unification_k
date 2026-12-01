module

public import KDomino.Defs

/-! # V8 §4.2: extraction of an infinite quadrant from local squares.
No modal compactness or equality of endpoints of paths is assumed here.
The recursive row construction avoids a separate appeal to König's lemma.
-/

@[expose] public section

namespace KDomino

/-- The arithmetic fact responsible for using three, not four, phases. -/
theorem third_phase : ∀ i w : Fin 3, w ≠ i + 1 → w ≠ i + 2 → w = i := by decide

theorem phase_steps : ∀ i : Fin 3, (i + 1) + 2 = i ∧ (i + 2) + 1 = i := by decide

theorem phases_distinct : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide

/-- The geometric hypotheses are precisely those extracted from L and the
    Church–Rosser test in the canonical model. W represents the visible set. -/
structure PhaseGraph (W : Type) {n : ℕ} (D : Tileset n) where
  step : W → W → Prop
  phase : W → Fin 3
  tile : W → Fin n
  eastSerial : ∀ x, ∃ y, step x y ∧ phase y = phase x + 1
  northSerial : ∀ x, ∃ y, step x y ∧ phase y = phase x + 2
  proper : ∀ x y, step x y → phase y ≠ phase x
  confluent : ∀ x y z, step x y → step x z → ∃ w, step y w ∧ step z w
  horizontalOK : ∀ x y, step x y → phase y = phase x + 1 →
    D.horizontal (tile x) (tile y) = true
  verticalOK : ∀ x y, step x y → phase y = phase x + 2 →
    D.vertical (tile x) (tile y) = true

namespace PhaseGraph

variable {W : Type} {n : ℕ} {D : Tileset n}

def East (G : PhaseGraph W D) (x y : W) : Prop := G.step x y ∧ G.phase y = G.phase x + 1

def North (G : PhaseGraph W D) (x y : W) : Prop := G.step x y ∧ G.phase y = G.phase x + 2

theorem square (G : PhaseGraph W D) {x y z : W} (he : G.East x y) (hn : G.North x z) :
    ∃ w, G.North y w ∧ G.East z w := by
  obtain ⟨w, hyw, hzw⟩ := G.confluent x y z he.1 hn.1
  have hy : G.phase w ≠ G.phase x + 1 := by
    rw [← he.2]
    exact G.proper y w hyw
  have hz : G.phase w ≠ G.phase x + 2 := by
    rw [← hn.2]
    exact G.proper z w hzw
  have hw := third_phase (G.phase x) (G.phase w) hy hz
  refine ⟨w, ⟨hyw, ?_⟩, ⟨hzw, ?_⟩⟩
  · rw [he.2, (phase_steps (G.phase x)).1, hw]
  · rw [hn.2, (phase_steps (G.phase x)).2, hw]

noncomputable def eastNext (G : PhaseGraph W D) (x : W) : W :=
  Classical.choose (G.eastSerial x)

theorem eastNext_spec (G : PhaseGraph W D) (x : W) : G.East x (G.eastNext x) :=
  Classical.choose_spec (G.eastSerial x)

noncomputable def northNext (G : PhaseGraph W D) (x : W) : W :=
  Classical.choose (G.northSerial x)

theorem northNext_spec (G : PhaseGraph W D) (x : W) : G.North x (G.northNext x) :=
  Classical.choose_spec (G.northSerial x)

noncomputable def firstRow (G : PhaseGraph W D) (start : W) : ℕ → W
  | 0 => start
  | k + 1 => G.eastNext (firstRow G start k)

theorem firstRow_east (G : PhaseGraph W D) (start : W) (k : ℕ) :
    G.East (G.firstRow start k) (G.firstRow start (k + 1)) :=
  G.eastNext_spec (G.firstRow start k)

/-- Build the next row by recursion. The subtype carries the vertical edge
    needed for the next square; no choice of a globally commuting pair of
    successor functions is made. -/
noncomputable def liftRow (G : PhaseGraph W D) (a : ℕ → W)
    (ha : ∀ i, G.East (a i) (a (i + 1))) : (i : ℕ) → {w : W // G.North (a i) w}
  | 0 => ⟨G.northNext (a 0), G.northNext_spec (a 0)⟩
  | i + 1 =>
      let prev := liftRow G a ha i
      let h := G.square (ha i) prev.property
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem liftRow_north (G : PhaseGraph W D) (a : ℕ → W)
    (ha : ∀ i, G.East (a i) (a (i + 1))) (i : ℕ) :
    G.North (a i) (G.liftRow a ha i).val := (G.liftRow a ha i).property

theorem liftRow_east (G : PhaseGraph W D) (a : ℕ → W)
    (ha : ∀ i, G.East (a i) (a (i + 1))) (i : ℕ) :
    G.East (G.liftRow a ha i).val (G.liftRow a ha (i + 1)).val := by
  change G.East (G.liftRow a ha i).val
    (Classical.choose (G.square (ha i) (G.liftRow a ha i).property))
  exact (Classical.choose_spec (G.square (ha i) (G.liftRow a ha i).property)).2

/-- Every row stores its horizontal edge property. Recursion on j preserves
    the choices made in earlier rows. -/
noncomputable def rows (G : PhaseGraph W D) (start : W) :
    ℕ → {a : ℕ → W // ∀ i, G.East (a i) (a (i + 1))}
  | 0 => ⟨G.firstRow start, G.firstRow_east start⟩
  | j + 1 =>
      let a := rows G start j
      ⟨fun i => (G.liftRow a.val a.property i).val,
        G.liftRow_east a.val a.property⟩

noncomputable def grid (G : PhaseGraph W D) (start : W) (i j : ℕ) : W :=
  (G.rows start j).val i

theorem grid_east (G : PhaseGraph W D) (start : W) (i j : ℕ) :
    G.East (G.grid start i j) (G.grid start (i + 1) j) :=
  (G.rows start j).property i

theorem grid_north (G : PhaseGraph W D) (start : W) (i j : ℕ) :
    G.North (G.grid start i j) (G.grid start i (j + 1)) := by
  change G.North ((G.rows start j).val i)
    (G.liftRow (G.rows start j).val (G.rows start j).property i).val
  exact G.liftRow_north _ _ i

/-- Extraction of a genuine tiling on N², with no injectivity condition. -/
theorem tileable (G : PhaseGraph W D) (start : W) : D.Tileable := by
  refine ⟨fun i j => G.tile (G.grid start i j), ?_, ?_⟩
  · intro i j
    have he := G.grid_east start i j
    exact G.horizontalOK _ _ he.1 he.2
  · intro i j
    have hn := G.grid_north start i j
    exact G.verticalOK _ _ hn.1 hn.2

end PhaseGraph
end KDomino
