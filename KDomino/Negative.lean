module

public import KDomino.Labels
public import KDomino.Assembly

/-! # A genuine tiling gives one uniform refuter (V8 §3).
The construction uses the very same binary ground tags as Defs. The relation
is a single ordinary Kripke relation. Every valuation is covered, including
ones which do not arise from ground substitutions. -/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

/-- `none` is the hub; `some (i,j)` is the grid point (i,j). -/
abbrev GridMain := Option (ℕ × ℕ)

def gridBase : GridMain → GridMain → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some (i,j), some (u,v) => (u = i + 1 ∧ v = j) ∨ (u = i ∧ v = j + 1)

/-- i-j modulo 3, implemented without integer subtraction. -/
def gridPhase (i j : ℕ) : Fin 3 := ⟨(i + 2*j) % 3, Nat.mod_lt _ (by decide)⟩

theorem gridPhase_east (i j : ℕ) : gridPhase (i+1) j = gridPhase i j + 1 := by
  apply Fin.ext
  change (i+1+2*j)%3 = ((i+2*j)%3+1)%3
  omega

theorem gridPhase_north (i j : ℕ) : gridPhase i (j+1) = gridPhase i j + 2 := by
  apply Fin.ext
  change (i+2*(j+1))%3 = ((i+2*j)%3+2)%3
  omega

private theorem phase_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

def gridBits {n : ℕ} (f : ℕ → ℕ → Fin n) : GridMain → ℕ → Bool
  | none, r => decide (r = bitWidth n ∨ r = bitWidth n + 1)
  | some (i,j), r =>
      if r < bitWidth n then (f i j).val.testBit r
      else if r = bitWidth n then decide (gridPhase i j = 1)
      else if r = bitWidth n + 1 then decide (gridPhase i j = 2)
      else false

abbrev GridWorld (n : ℕ) := MarkWorld GridMain (markerDepth n)

def gridR {n : ℕ} (f : ℕ → ℕ → Fin n) : GridWorld n → GridWorld n → Prop :=
  markRel gridBase (gridBits f)

def hubWorld (n : ℕ) : GridWorld n := Sum.inl none

def tileWorld (n i j : ℕ) : GridWorld n := Sum.inl (some (i,j))

section Model
variable {n : ℕ} (f : ℕ → ℕ → Fin n) (V : ℕ → Set (GridWorld n))
local notation "R" => gridR f
local notation "U" => hubTag n
local notation "T" => tileTag n
local notation "h" => hubWorld n
local notation "g" => tileWorld n

private theorem bit_at_main (x : GridMain) (r : ℕ) (hr : r < markerDepth n) :
    Sat R V (Sum.inl x) (bitF r) ↔ gridBits f x r = true :=
  realize_bit (base := gridBase) (bits := gridBits f) V x r hr

private theorem high_at_main (x : GridMain) : Sat R V (Sum.inl x) (highF (markerDepth n)) :=
  main_high (base := gridBase) (bits := gridBits f) V x

private theorem high_not_marker (i : Fin (markerDepth n + 1)) :
    ¬ Sat R V (Sum.inr i) (highF (markerDepth n)) :=
  marker_not_high (base := gridBase) (bits := gridBits f) V i

private theorem b_main (x : GridMain) :
    Sat R V (Sum.inl x) (phaseBitB n) ↔ gridBits f x (bitWidth n) = true :=
  bit_at_main f V x _ (by unfold markerDepth; omega)

private theorem c_main (x : GridMain) :
    Sat R V (Sum.inl x) (phaseBitC n) ↔ gridBits f x (bitWidth n + 1) = true :=
  bit_at_main f V x _ (by unfold markerDepth; omega)

private theorem b_tile (i j : ℕ) : Sat R V (g i j) (phaseBitB n) ↔ gridPhase i j = 1 := by
  rw [tileWorld, b_main f V]
  simp [gridBits]

private theorem c_tile (i j : ℕ) : Sat R V (g i j) (phaseBitC n) ↔ gridPhase i j = 2 := by
  rw [tileWorld, c_main f V]
  have h₁ : ¬ bitWidth n + 1 < bitWidth n := by omega
  simp [gridBits, h₁]

/-- No marker or tile world is a hub, for any valuation. -/
theorem grid_hub_iff (x : GridWorld n) : Sat R V x U ↔ x = h := by
  cases x with
  | inr i =>
      constructor
      · intro hx
        exact False.elim (high_not_marker f V i hx.1)
      · intro hx
        cases hx
  | inl x =>
      cases x with
      | none =>
          constructor
          · intro _
            rfl
          · intro _
            exact ⟨high_at_main f V none,
              (b_main f V none).2 (by simp [gridBits]),
              (c_main f V none).2 (by simp [gridBits])⟩
      | some ij =>
          obtain ⟨i,j⟩ := ij
          constructor
          · intro hx
            have hb := (b_tile f V i j).1 hx.2.1
            have hc := (c_tile f V i j).1 hx.2.2
            exact False.elim ((by decide : (1 : Fin 3) ≠ 2) (hb.symm.trans hc))
          · intro hx
            cases hx

private theorem hub_true : Sat R V h U := (grid_hub_iff f V h).2 rfl

/-- T holds exactly at the grid worlds. -/
theorem grid_tile_iff (x : GridWorld n) : Sat R V x T ↔ ∃ i j, x = g i j := by
  cases x with
  | inr k =>
      constructor
      · intro hx
        exact False.elim (high_not_marker f V k hx.1)
      · rintro ⟨i,j,hi⟩
        cases hi
  | inl x =>
      cases x with
      | none =>
          constructor
          · intro hx
            exact False.elim (hx.2.1 (hub_true f V))
          · rintro ⟨i,j,hi⟩
            cases hi
      | some ij =>
          obtain ⟨i,j⟩ := ij
          constructor
          · intro _
            exact ⟨i,j,rfl⟩
          · intro _
            refine ⟨high_at_main f V (some (i,j)), ?_, ?_⟩
            · intro hu
              have he := (grid_hub_iff f V (g i j)).1 hu
              cases he
            · exact (sat_dia (g i j) U).2 ⟨h, trivial, hub_true f V⟩

private theorem tile_true (i j : ℕ) : Sat R V (g i j) T :=
  (grid_tile_iff f V (g i j)).2 ⟨i,j,rfl⟩

/-- Phase and tile numbers really are the intended ground observations. -/
theorem grid_phase_true (i j : ℕ) : Sat R V (g i j) (phaseF n (gridPhase i j)) := by
  rcases phase_cases (gridPhase i j) with hp | hp | hp <;>
    simp [phaseF, b_tile f V i j, c_tile f V i j, hp]

theorem grid_label_true (i j : ℕ) : Sat R V (g i j) (labelF n (f i j)) := by
  apply label_of_prescribed_bits
  intro r hr
  have hr' : r < markerDepth n := by unfold markerDepth; omega
  rw [tileWorld, bit_at_main f V _ r hr']
  simp [gridBits, hr]

private theorem phase_unique (i j : ℕ) (a : Fin 3) (ha : Sat R V (g i j) (phaseF n a)) :
    a = gridPhase i j := by
  obtain ⟨q, _, hq⟩ := phase_partition n (g i j) (tile_true f V i j)
  exact (hq a ha).trans (hq _ (grid_phase_true f V i j)).symm

private theorem label_unique (i j : ℕ) (t : Fin n) (ht : Sat R V (g i j) (labelF n t)) :
    t = f i j := by
  obtain ⟨q, _, hq⟩ := label_partition n (Nat.zero_lt_of_lt (f i j).isLt) (g i j)
  exact (hq t ht).trans (hq _ (grid_label_true f V i j)).symm

/-- The guarded S-successors of the hub are exactly the whole grid. -/
theorem grid_hub_targets (x : GridWorld n) : targetRel R V T h x ↔ ∃ i j, x = g i j := by
  constructor
  · intro hx
    exact (grid_tile_iff f V x).1 hx.2
  · rintro ⟨i,j,rfl⟩
    exact ⟨trivial, tile_true f V i j⟩

/-- The guarded S-successors of a grid point are exactly east and north. -/
theorem grid_tile_targets (i j : ℕ) (x : GridWorld n) :
    targetRel R V T (g i j) x ↔ x = g (i+1) j ∨ x = g i (j+1) := by
  constructor
  · intro hx
    obtain ⟨u,v,rfl⟩ := (grid_tile_iff f V x).1 hx.2
    have hb : (u = i+1 ∧ v = j) ∨ (u = i ∧ v = j+1) := hx.1
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨rfl,rfl⟩, tile_true f V _ _⟩
    · exact ⟨Or.inr ⟨rfl,rfl⟩, tile_true f V _ _⟩

theorem grid_local {D : Tileset n} (hf : D.IsTiling f) (i j : ℕ) :
    Sat R V (g i j) (localF D) := by
  change Sat R V (g i j) (and _ _)
  rw [sat_and]
  constructor
  · apply (sat_allF _ _).2
    intro a ha
    have he := phase_unique f V i j a ha
    subst a
    refine ⟨(sat_gdia_rel _ _ _).2 ⟨g (i+1) j,
      (grid_tile_targets f V i j _).2 (Or.inl rfl), ?_⟩,
      (sat_gdia_rel _ _ _).2 ⟨g i (j+1),
      (grid_tile_targets f V i j _).2 (Or.inr rfl), ?_⟩⟩
    · rw [← gridPhase_east]
      exact grid_phase_true f V _ _
    · rw [← gridPhase_north]
      exact grid_phase_true f V _ _
  · apply (sat_allF _ _).2
    intro a
    apply (sat_allF _ _).2
    intro t ht
    have he := phase_unique f V i j a ht.1
    have ht' := label_unique f V i j t ht.2
    subst a
    subst t
    apply (sat_gbox_rel _ _ _).2
    intro y hy
    rcases (grid_tile_targets f V i j y).1 hy with rfl | rfl
    · apply Or.inl
      refine ⟨?_, (sat_allowedF D.horizontal (f i j) _).2
        ⟨f (i+1) j, hf.1 i j, grid_label_true f V _ _⟩⟩
      rw [← gridPhase_east]
      exact grid_phase_true f V _ _
    · apply Or.inr
      refine ⟨?_, (sat_allowedF D.vertical (f i j) _).2
        ⟨f i (j+1), hf.2 i j, grid_label_true f V _ _⟩⟩
      rw [← gridPhase_north]
      exact grid_phase_true f V _ _

/-- The actual local square property, including two identical successors. -/
theorem grid_confluent (i j : ℕ) {y z : GridWorld n}
    (hy : targetRel R V T (g i j) y) (hz : targetRel R V T (g i j) z) :
    ∃ w, targetRel R V T y w ∧ targetRel R V T z w := by
  rcases (grid_tile_targets f V i j y).1 hy with rfl | rfl <;>
    rcases (grid_tile_targets f V i j z).1 hz with rfl | rfl
  · exact ⟨g (i+1+1) j, (grid_tile_targets f V _ _ _).2 (Or.inl rfl),
      (grid_tile_targets f V _ _ _).2 (Or.inl rfl)⟩
  · exact ⟨g (i+1) (j+1), (grid_tile_targets f V _ _ _).2 (Or.inr rfl),
      (grid_tile_targets f V _ _ _).2 (Or.inl rfl)⟩
  · exact ⟨g (i+1) (j+1), (grid_tile_targets f V _ _ _).2 (Or.inl rfl),
      (grid_tile_targets f V _ _ _).2 (Or.inr rfl)⟩
  · exact ⟨g i (j+1+1), (grid_tile_targets f V _ _ _).2 (Or.inr rfl),
      (grid_tile_targets f V _ _ _).2 (Or.inr rfl)⟩

theorem grid_body {D : Tileset n} (hf : D.IsTiling f) (a : Formula) :
    Sat R V h (B D a) := by
  apply body_of_graph T (localF D) a h
  · exact ⟨g 0 0, (grid_hub_targets f V _).2 ⟨0,0,rfl⟩⟩
  · intro y hy
    obtain ⟨i,j,rfl⟩ := (grid_hub_targets f V y).1 hy
    exact grid_local f V hf i j
  · intro y z hy hz
    obtain ⟨i,j,rfl⟩ := (grid_hub_targets f V y).1 hy
    rcases (grid_tile_targets f V i j z).1 hz with rfl | rfl
    · exact (grid_hub_targets f V _).2 ⟨_,_,rfl⟩
    · exact (grid_hub_targets f V _).2 ⟨_,_,rfl⟩
  · intro v y z hv hy hz
    obtain ⟨i,j,rfl⟩ := (grid_hub_targets f V v).1 hv
    exact grid_confluent f V i j hy hz

end Model

/-- Discharges the negative obligation in Batch 01, using the exact definition
    of unification over all ordinary K frames. -/
theorem uniform_of_tiling {n : ℕ} (D : Tileset n) (ht : D.Tileable) :
    UniformRefuter (psiRaw D) := by
  obtain ⟨f, hf⟩ := ht
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (f 0 0).isLt)
  refine ⟨GridWorld n, gridR f, hubWorld n, ?_⟩
  intro V hsat
  have hU := (grid_hub_iff f V (hubWorld n)).2 rfl
  have hguard := gamma_at_unique_hub (hubTag n) (var 0) 3 (hubWorld n) hU
    (fun y hy => (grid_hub_iff f V y).1 hy)
  have hB := grid_body f V hf (var 0)
  rw [psiRaw, ite_eq_right hn, sat_imp] at hsat
  exact hsat ⟨hguard,hB⟩

theorem not_unifiable_of_tileable {n : ℕ} (D : Tileset n) (h : D.Tileable) :
    ¬ Unifiable (psiRaw D) := not_unifiable_of_uniform (uniform_of_tiling D h)

end KDomino
