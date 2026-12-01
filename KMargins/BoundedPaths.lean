module

public import KMargins.Syntax

/-! Exact-length paths on arbitrary relations, including infinite graphs.
The proofs use bounded natural-number maxima, never finite branching. -/

@[expose] public section

set_option autoImplicit false

namespace KMargins

universe u

variable {W : Type u}

/-- A path of exactly n edges starting at x. The path of length 0 is trivial. -/
def Path (R : W → W → Prop) : Nat → W → Prop
  | 0, _ => True
  | n + 1, x => ∃ y, R x y ∧ Path R n y

/-- A path can be truncated to any smaller length. -/
theorem path_prefix (R : W → W → Prop) (k : Nat) :
    ∀ (n : Nat) (x : W), n ≤ k → Path R k x → Path R n x := by
  induction k with
  | zero =>
    intro n x hn _
    have he : n = 0 := by omega
    subst n
    exact True.intro
  | succ k ih =>
    intro n x hn hp
    cases n with
    | zero => exact True.intro
    | succ n =>
      rcases hp with ⟨y, hxy, hy⟩
      exact ⟨y, hxy, ih n y (by omega) hy⟩

/-- The maximum path length, represented relationally without choice. -/
def Peak (R : W → W → Prop) (x : W) (n : Nat) : Prop :=
  Path R n x ∧ ∀ k, Path R k x → k ≤ n

/-- Boundedness suffices for existence of a maximal path length. -/
theorem exists_peak (R : W → W → Prop) (x : W) (cap : Nat)
    (hb : ∀ n, Path R n x → n ≤ cap) : ∃ n, Peak R x n := by
  classical
  revert hb
  induction cap with
  | zero =>
    intro hb
    exact ⟨0, True.intro, hb⟩
  | succ cap ih =>
    intro hb
    by_cases hp : Path R (cap + 1) x
    · exact ⟨cap + 1, hp, hb⟩
    · apply ih
      intro n hn
      have hl := hb n hn
      have hne : n ≠ cap + 1 := by
        intro he
        subst n
        exact hp hn
      omega

theorem peak_unique (R : W → W → Prop) (x : W) {n k : Nat}
    (hn : Peak R x n) (hk : Peak R x k) : n = k := by
  have hnk := hk.2 n hn.1
  have hkn := hn.2 k hk.1
  omega

/-- A first edge on a maximal path leads to a maximal suffix of length n. -/
theorem peak_succ (R : W → W → Prop) (x : W) (n : Nat)
    (h : Peak R x (n + 1)) : ∃ y, R x y ∧ Peak R y n := by
  rcases h with ⟨hp, hm⟩
  rcases hp with ⟨y, hxy, hy⟩
  refine ⟨y, hxy, hy, ?_⟩
  intro k hk
  have he : Path R (k + 1) x := ⟨y, hxy, hk⟩
  have hl := hm (k + 1) he
  omega

/-- Exact modal height: existence at n and failure at n+1. -/
theorem peak_iff_exact (R : W → W → Prop) (x : W) (n : Nat) :
    Peak R x n ↔ Path R n x ∧ ¬ Path R (n + 1) x := by
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp, ?_⟩
    intro hn
    have hl := hm (n + 1) hn
    omega
  · rintro ⟨hp, hn⟩
    refine ⟨hp, ?_⟩
    intro k hk
    apply Classical.byContradiction
    intro h
    exact hn (path_prefix R k (n + 1) x (by omega) hk)

/-- If every edge strictly increases a bounded rank, path length plus the
initial rank stays below the bound. -/
theorem path_increasing_bound (R : W → W → Prop) (c : W → Nat) (m : Nat)
    (hc : ∀ x, c x < m) (he : ∀ x y, R x y → c x < c y) :
    ∀ (n : Nat) (x : W), Path R n x → n + c x < m := by
  intro n
  induction n with
  | zero =>
    intro x _
    simpa using hc x
  | succ n ih =>
    intro x hp
    rcases hp with ⟨y, hxy, hy⟩
    have h1 := ih y hy
    have h2 := he x y hxy
    omega

/-- If every edge strictly decreases a natural rank, it bounds path length. -/
theorem path_decreasing_bound (R : W → W → Prop) (c : W → Nat)
    (he : ∀ x y, R x y → c y < c x) :
    ∀ (n : Nat) (x : W), Path R n x → n ≤ c x := by
  intro n
  induction n with
  | zero => intro x _; exact Nat.zero_le _
  | succ n ih =>
    intro x hp
    rcases hp with ⟨y, hxy, hy⟩
    have h1 := ih y hy
    have h2 := he x y hxy
    omega

/-- Boolean parity test for maximum path length. -/
def OddPeak (R : W → W → Prop) (x : W) : Prop :=
  ∃ n, Peak R x n ∧ n % 2 = 1

theorem oddPeak_at (R : W → W → Prop) (x : W) (n : Nat)
    (h : Peak R x n) : OddPeak R x ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨k, hk, ho⟩
    have he := peak_unique R x h hk
    simpa [he] using ho
  · intro ho
    exact ⟨n, h, ho⟩

/-- The finitary description of parity needed for modal definability. -/
theorem oddPeak_bounded (R : W → W → Prop) (x : W) (m : Nat)
    (hb : ∀ n, Path R n x → n < m) :
    OddPeak R x ↔ ∃ n, n < m ∧ n % 2 = 1 ∧
      Path R n x ∧ ¬ Path R (n + 1) x := by
  constructor
  · rintro ⟨n, hn, ho⟩
    exact ⟨n, hb n hn.1, ho, (peak_iff_exact R x n).mp hn⟩
  · rintro ⟨n, _, ho, hp⟩
    exact ⟨n, (peak_iff_exact R x n).mpr hp, ho⟩

theorem adjacent_parity (n : Nat) :
    ¬ (((n + 1) % 2 = 1) ↔ (n % 2 = 1)) := by
  intro h
  by_cases hodd : n % 2 = 1
  · have hnext := h.mpr hodd
    omega
  · have hnext : (n + 1) % 2 = 1 := by omega
    exact hodd (h.mp hnext)

end KMargins
