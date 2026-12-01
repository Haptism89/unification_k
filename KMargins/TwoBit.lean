module

public import KMargins.BoundedPaths

/-! Semantic core of manuscript v2, Lemma 2.
The resulting bits need not preserve every differently colored edge.
They preserve the existence of an outgoing disagreement at every vertex. -/

@[expose] public section

set_option autoImplicit false

namespace KMargins

universe u

variable {W : Type u}

/-- Outgoing disagreement for an arbitrary propositional truth set. -/
def Disagrees (D : W → W → Prop) (P : W → Prop) (x : W) : Prop :=
  ∃ y, D x y ∧ ¬ (P x ↔ P y)

def ColorDiff (D : W → W → Prop) (c : W → Nat) (x : W) : Prop :=
  ∃ y, D x y ∧ c x ≠ c y

def Inc (D : W → W → Prop) (c : W → Nat) (x y : W) : Prop :=
  D x y ∧ c x < c y

def Up (D : W → W → Prop) (c : W → Nat) (x : W) : Prop :=
  ∃ y, Inc D c x y

def Dec (D : W → W → Prop) (c : W → Nat) (x y : W) : Prop :=
  D x y ∧ c y < c x ∧ ¬ Up D c x ∧ ¬ Up D c y

def Second (D : W → W → Prop) (c : W → Nat) (x : W) : Prop :=
  (Up D c x ∧ OddPeak (Inc D c) x) ∨
    (¬ Up D c x ∧ OddPeak (Dec D c) x)

/-- Both restricted path relations are strictly bounded, independently of
cardinality or branching of the ambient graph. -/
theorem inc_bound (D : W → W → Prop) (c : W → Nat) (m : Nat)
    (hc : ∀ x, c x < m) (n : Nat) (x : W)
    (hp : Path (Inc D c) n x) : n < m := by
  have h := path_increasing_bound (Inc D c) c m hc
    (fun _ _ hxy => hxy.2) n x hp
  omega

theorem dec_bound (D : W → W → Prop) (c : W → Nat) (m : Nat)
    (hc : ∀ x, c x < m) (n : Nat) (x : W)
    (hp : Path (Dec D c) n x) : n < m := by
  have h := path_decreasing_bound (Dec D c) c
    (fun _ _ hxy => hxy.2.1) n x hp
  have hx := hc x
  omega

/-- A positive first bit guarantees an increasing edge and thus a nonzero
maximal increasing path. -/
theorem up_path_one (D : W → W → Prop) (c : W → Nat) (x : W)
    (h : Up D c x) : Path (Inc D c) 1 x := by
  rcases h with ⟨y, hxy⟩
  exact ⟨y, hxy, True.intro⟩

theorem second_up (D : W → W → Prop) (c : W → Nat) (x : W)
    (h : Up D c x) (n : Nat) (hp : Peak (Inc D c) x n) :
    Second D c x ↔ n % 2 = 1 := by
  simp [Second, h, oddPeak_at (Inc D c) x n hp]

theorem second_down (D : W → W → Prop) (c : W → Nat) (x : W)
    (h : ¬ Up D c x) (n : Nat) (hp : Peak (Dec D c) x n) :
    Second D c x ↔ n % 2 = 1 := by
  simp [Second, h, oddPeak_at (Dec D c) x n hp]

/-- Manuscript v2, Lemma 2: two definable bits suffice on every directed
relation and for every finite ordered coloring. No finiteness of W is used. -/
theorem twoBit_disagreement (D : W → W → Prop) (c : W → Nat) (m : Nat)
    (hc : ∀ x, c x < m) (x : W) (hDiff : ColorDiff D c x) :
    Disagrees D (Up D c) x ∨ Disagrees D (Second D c) x := by
  classical
  by_cases hx : Up D c x
  · obtain ⟨n, hp⟩ := exists_peak (Inc D c) x m
      (fun k hk => Nat.le_of_lt (inc_bound D c m hc k x hk))
    have hpos := hp.2 1 (up_path_one D c x hx)
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y, hxy, hy⟩ := peak_succ (Inc D c) x n hp
      by_cases huy : Up D c y
      · right
        refine ⟨y, hxy.1, ?_⟩
        intro he
        have hpar : ((n + 1) % 2 = 1) ↔ (n % 2 = 1) :=
          (second_up D c x hx (n + 1) hp).symm.trans
            (he.trans (second_up D c y huy n hy))
        exact adjacent_parity n hpar
      · left
        exact ⟨y, hxy.1, fun he => huy (he.mp hx)⟩
  · by_cases hAny : ∃ y, D x y ∧ Up D c y
    · rcases hAny with ⟨y, hxy, hy⟩
      left
      exact ⟨y, hxy, fun he => hx (he.mpr hy)⟩
    · have hOne : Path (Dec D c) 1 x := by
        rcases hDiff with ⟨y, hxy, hne⟩
        have hNoInc : ¬ c x < c y := fun hlt => hx ⟨y, hxy, hlt⟩
        have hlt : c y < c x := by omega
        have hy : ¬ Up D c y := fun hu => hAny ⟨y, hxy, hu⟩
        exact ⟨y, ⟨hxy, hlt, hx, hy⟩, True.intro⟩
      obtain ⟨n, hp⟩ := exists_peak (Dec D c) x m
        (fun k hk => Nat.le_of_lt (dec_bound D c m hc k x hk))
      have hpos := hp.2 1 hOne
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨y, hxy, hy⟩ := peak_succ (Dec D c) x n hp
        right
        refine ⟨y, hxy.1, ?_⟩
        intro he
        have hpar : ((n + 1) % 2 = 1) ↔ (n % 2 = 1) :=
          (second_down D c x hx (n + 1) hp).symm.trans
            (he.trans (second_down D c y hxy.2.2.2 n hy))
        exact adjacent_parity n hpar

/-- A directed triangle refutes the corresponding one-bit claim. -/
theorem triangle_one_bit_impossible (P : Fin 3 → Prop) :
    ¬ (¬ (P 0 ↔ P 1) ∧ ¬ (P 1 ↔ P 2) ∧ ¬ (P 2 ↔ P 0)) := by
  classical
  rintro ⟨h01, h12, h20⟩
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;>
    simp_all

end KMargins
