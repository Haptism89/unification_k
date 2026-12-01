module

public import KMargins.Modal

/-! Syntactic realization of the monotone-path lemma. Every operator below is
finite syntax, even on infinite frames. No choice enters the formula code. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins
open Formula

def edgeTerm (L : Nat → F) (cmp : Nat → Nat → Bool) (G X : F) (i j : Nat) : F :=
  if cmp i j then .conj (L i) (dDia (.conj G (.conj (L j) X))) else .bot

def edgeOp (m : Nat) (L : Nat → F) (cmp : Nat → Nat → Bool) (G X : F) : F :=
  .conj G (bigOr m (fun i => bigOr m (fun j => edgeTerm L cmp G X i j)))

def incForm (m : Nat) (L : Nat → F) (X : F) : F :=
  edgeOp m L (fun i j => decide (i < j)) top X

def upForm (m : Nat) (L : Nat → F) : F := incForm m L top

def decForm (m : Nat) (L : Nat → F) (X : F) : F :=
  edgeOp m L (fun i j => decide (j < i)) (.neg (upForm m L)) X

def iterForm (O : F → F) : Nat → F
  | 0 => top
  | n+1 => O (iterForm O n)

def oddForm (m : Nat) (O : F → F) : F :=
  bigOr m (fun n => if n % 2 = 1 then
    .conj (iterForm O n) (.neg (iterForm O (n+1))) else .bot)

def secondForm (m : Nat) (L : Nat → F) : F :=
  .disj (.conj (upForm m L) (oddForm m (incForm m L)))
    (.conj (.neg (upForm m L)) (oddForm m (decForm m L)))

section Sat
variable {W : Type} (R : Rel W) (e : Val W)

theorem sat_edgeTerm (L : Nat → F) (cmp : Nat → Nat → Bool) (G X : F)
    (i j : Nat) (x : W) :
    Sat R e (edgeTerm L cmp G X i j) x ↔ cmp i j = true ∧ Sat R e (L i) x ∧
      ∃ y, D R x y ∧ Sat R e G y ∧ Sat R e (L j) y ∧ Sat R e X y := by
  by_cases h : cmp i j = true
  · rw [edgeTerm, ite_eq_left h]
    change (Sat R e (L i) x ∧ Sat R e (dDia (.conj G (.conj (L j) X))) x) ↔ _
    rw [sat_dDia]
    simp only [Sat,h,true_and]
  · rw [edgeTerm, ite_eq_right h]
    exact ⟨False.elim,fun hh => h hh.1⟩

variable (m : Nat) (L : Nat → F) (col : W → Nat)
-- These assumptions must occur in theorem headers. Since Lean 4.11,
-- proof-only uses of section variables do not add them to a theorem.
-- Keep them explicit, in the order used by all existing callers.

theorem sat_edgeOp
    (hBound : ∀ x, col x < m)
    (hColor : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i))
    (cmp : Nat → Nat → Bool) (G X : F) (x : W) :
    Sat R e (edgeOp m L cmp G X) x ↔ ∃ y, D R x y ∧
      cmp (col x) (col y) = true ∧ Sat R e G x ∧ Sat R e G y ∧ Sat R e X y := by
  change (Sat R e G x ∧ Sat R e (bigOr m _) x) ↔ _
  rw [sat_bigOr]
  constructor
  · rintro ⟨hg, i, hi, hI⟩
    obtain ⟨j,hj,hJ⟩ := (sat_bigOr R e m _ x).mp hI
    obtain ⟨hc, hLi, y, hd, hgy, hLj, hX⟩ := (sat_edgeTerm R e L cmp G X i j x).mp hJ
    have ex := (hColor i x hi).mp hLi
    have ey := (hColor j y hj).mp hLj
    exact ⟨y, hd, by simpa [ex,ey] using hc, hg,hgy,hX⟩
  · rintro ⟨y,hd,hc,hg,hgy,hX⟩
    refine ⟨hg,col x,hBound x,(sat_bigOr R e m _ x).mpr ?_⟩
    refine ⟨col y,hBound y,(sat_edgeTerm R e L cmp G X _ _ x).mpr ?_⟩
    exact ⟨hc,(hColor _ x (hBound x)).mpr rfl,y,hd,hgy,
      (hColor _ y (hBound y)).mpr rfl,hX⟩

theorem sat_incForm
    (hBound : ∀ x, col x < m)
    (hColor : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i))
    (X : F) (x : W) :
    Sat R e (incForm m L X) x ↔ ∃ y, Inc (D R) col x y ∧ Sat R e X y := by
  rw [incForm, sat_edgeOp R e m L col hBound hColor]
  simp [Inc, and_assoc]

theorem sat_upForm
    (hBound : ∀ x, col x < m)
    (hColor : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i))
    (x : W) : Sat R e (upForm m L) x ↔ Up (D R) col x := by
  rw [upForm, sat_incForm R e m L col hBound hColor]
  simp [Up]

theorem sat_decForm
    (hBound : ∀ x, col x < m)
    (hColor : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i))
    (X : F) (x : W) :
    Sat R e (decForm m L X) x ↔ ∃ y, Dec (D R) col x y ∧ Sat R e X y := by
  rw [decForm, sat_edgeOp R e m L col hBound hColor]
  simp only [Sat, decide_eq_true_eq, sat_upForm R e m L col hBound hColor, Dec, and_assoc]

theorem sat_iterForm (O : F → F) (K : W → W → Prop)
    (hO : ∀ X x, Sat R e (O X) x ↔ ∃ y, K x y ∧ Sat R e X y)
    (n : Nat) (x : W) : Sat R e (iterForm O n) x ↔ Path K n x := by
  induction n generalizing x with
  | zero => simp [iterForm, Path]
  | succ n ih => simp only [iterForm, hO, Path, ih]

theorem sat_oddForm (O : F → F) (K : W → W → Prop)
    (hO : ∀ X x, Sat R e (O X) x ↔ ∃ y, K x y ∧ Sat R e X y)
    (x : W) (hb : ∀ n, Path K n x → n < m) :
    Sat R e (oddForm m O) x ↔ OddPeak K x := by
  rw [oddPeak_bounded K x m hb, oddForm, sat_bigOr]
  constructor
  · rintro ⟨n,hn,hs⟩
    by_cases hpar : n % 2 = 1
    · simp only [ite_eq_left hpar, Sat, sat_iterForm R e O K hO] at hs
      exact ⟨n,hn,hpar,hs⟩
    · simp [hpar, Sat] at hs
  · rintro ⟨n,hn,hpar,hp⟩
    refine ⟨n,hn,?_⟩
    simpa only [ite_eq_left hpar, Sat, sat_iterForm R e O K hO] using hp

theorem sat_secondForm
    (hBound : ∀ x, col x < m)
    (hColor : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i))
    (x : W) : Sat R e (secondForm m L) x ↔ Second (D R) col x := by
  have hI := sat_incForm R e m L col hBound hColor
  have hJ := sat_decForm R e m L col hBound hColor
  have hi := sat_oddForm R e m (incForm m L) (Inc (D R) col) hI x
    (fun n hp => inc_bound (D R) col m hBound n x hp)
  have hj := sat_oddForm R e m (decForm m L) (Dec (D R) col) hJ x
    (fun n hp => dec_bound (D R) col m hBound n x hp)
  simp only [secondForm, Sat, hi, hj, sat_upForm R e m L col hBound hColor, Second]

theorem bits_disagree
    (hBound : ∀ x, col x < m)
    (hColor : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i))
    (x : W) (h : ColorDiff (D R) col x) :
    Disagrees (D R) (Sat R e (upForm m L)) x ∨
    Disagrees (D R) (Sat R e (secondForm m L)) x := by
  rcases twoBit_disagreement (D R) col m hBound x h with hU | hV
  · left
    simpa only [Disagrees, sat_upForm R e m L col hBound hColor] using hU
  · right
    simpa only [Disagrees, sat_secondForm R e m L col hBound hColor] using hV
end Sat

-- All bits are ground when the finite partition is ground.
theorem ground_edgeOp (m : Nat) (L : Nat → F) (cmp : Nat → Nat → Bool) (G X : F)
    (hL : ∀ i, i < m → Ground (L i)) (hG : Ground G) (hX : Ground X) :
    Ground (edgeOp m L cmp G X) := by
  refine ⟨hG,ground_bigOr _ _ ?_⟩
  intro i hi
  apply ground_bigOr
  intro j hj
  by_cases hc : cmp i j = true
  · rw [edgeTerm, ite_eq_left hc]
    exact ⟨hL i hi,ground_dDia _ ⟨hG,hL j hj,hX⟩⟩
  · rw [edgeTerm, ite_eq_right hc]
    exact True.intro

theorem ground_upForm (m : Nat) (L : Nat → F) (hL : ∀ i, i < m → Ground (L i)) :
    Ground (upForm m L) := ground_edgeOp _ _ _ _ _ hL True.intro True.intro

theorem ground_iterForm (O : F → F) (hO : ∀ X, Ground X → Ground (O X)) (n : Nat) :
    Ground (iterForm O n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact hO _ ih

theorem ground_oddForm (m : Nat) (O : F → F) (hO : ∀ X, Ground X → Ground (O X)) :
    Ground (oddForm m O) := by
  apply ground_bigOr
  intro n _
  by_cases h : n % 2 = 1
  · rw [ite_eq_left h]
    exact ⟨ground_iterForm O hO n, ground_iterForm O hO (n+1)⟩
  · rw [ite_eq_right h]
    exact True.intro

theorem ground_secondForm (m : Nat) (L : Nat → F) (hL : ∀ i, i < m → Ground (L i)) :
    Ground (secondForm m L) := by
  have hu := ground_upForm m L hL
  have hi : ∀ X, Ground X → Ground (incForm m L X) :=
    fun X hx => ground_edgeOp _ _ _ _ X hL True.intro hx
  have hj : ∀ X, Ground X → Ground (decForm m L X) :=
    fun X hx => ground_edgeOp _ _ _ _ X hL hu hx
  exact ⟨⟨hu,ground_oddForm m _ hi⟩,⟨hu,ground_oddForm m _ hj⟩⟩
end KMargins
