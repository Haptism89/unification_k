module

public import KUnif.Semantics

/-! # V8 §1–2: the ordinary monomodal domino input

Uses KUnif's actual Formula, Sat, Ground, substitution, Valid, Unifiable and vdepth.
A positive alphabet has n tiles. Horizontal increases the phase by one; vertical
increases it by two in Fin 3. All guards are derived unary formula operators.
The zero-alphabet case is separated at the outermost input formula.
-/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

structure Tileset (n : ℕ) where
  horizontal : Fin n → Fin n → Bool
  vertical : Fin n → Fin n → Bool

/-- An unseeded tiling of the quadrant. Horizontal is the first coordinate. -/
def Tileset.IsTiling {n : ℕ} (D : Tileset n) (f : ℕ → ℕ → Fin n) : Prop :=
  (∀ i j, D.horizontal (f i j) (f (i + 1) j) = true) ∧
  (∀ i j, D.vertical (f i j) (f i (j + 1)) = true)

def Tileset.Tileable {n : ℕ} (D : Tileset n) : Prop :=
  ∃ f : ℕ → ℕ → Fin n, D.IsTiling f

theorem not_tileable_empty (D : Tileset 0) : ¬ D.Tileable := by
  rintro ⟨f, _⟩
  exact Fin.elim0 (f 0 0)

/-- ceil(log₂ n), with the convention k=0 for n=0 or 1. -/
def bitWidth (n : ℕ) : ℕ := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def markerDepth (n : ℕ) : ℕ := bitWidth n + 2

/-- γ_j = ◇β_j, where beta is the exact definition from KUnif.Defs. -/
def bitF (j : ℕ) : Formula := dia (beta j)

def highF (m : ℕ) : Formula := diaIt (m + 1) top

def phaseBitB (n : ℕ) : Formula := bitF (bitWidth n)
def phaseBitC (n : ℕ) : Formula := bitF (bitWidth n + 1)

def hubTag (n : ℕ) : Formula :=
  and (highF (markerDepth n)) (and (phaseBitB n) (phaseBitC n))

def tileTag (n : ℕ) : Formula :=
  and (highF (markerDepth n)) (and (neg (hubTag n)) (dia (hubTag n)))

/-- C₀=00, C₁=10, C₂=01. These are not new primitive proposition letters. -/
def phaseF (n : ℕ) (i : Fin 3) : Formula :=
  if i = 0 then and (neg (phaseBitB n)) (neg (phaseBitC n))
  else if i = 1 then and (phaseBitB n) (neg (phaseBitC n))
  else and (neg (phaseBitB n)) (phaseBitC n)

/-- The j-th bit of the syntactic number c, expressed using a ground marker. -/
def literalF (c j : ℕ) : Formula :=
  if c.testBit j then bitF j else neg (bitF j)

def patternF (k c : ℕ) : Formula :=
  bigAnd ((List.range k).map (literalF c))

/-- The exact residue coding Q_t of V8 §2.1; no protected parameters. -/
def labelF (n : ℕ) (t : Fin n) : Formula :=
  bigOr (((List.range (2 ^ bitWidth n)).filter (fun c => decide (c % n = t.val))).map
    (patternF (bitWidth n)))

/-- Finite quantification is compiled into the existing list connectives. -/
def allF {n : ℕ} (f : Fin n → Formula) : Formula := bigAnd (List.ofFn f)
def someF {n : ℕ} (f : Fin n → Formula) : Formula := bigOr (List.ofFn f)

/-- [S]a, where S=R restricted to targets satisfying T. -/
def gbox (T a : Formula) : Formula := box (imp T a)
/-- ⟨S⟩a, the dual of gbox. -/
def gdia (T a : Formula) : Formula := dia (and T a)

def gboxIt (T : Formula) : ℕ → Formula → Formula
  | 0, a => a
  | k + 1, a => gbox T (gboxIt T k a)

/-- A^h_t and A^v_t in §2.2. The bot branches implement the allowed-pair filter. -/
def allowedF {n : ℕ} (rel : Fin n → Fin n → Bool) (t : Fin n) : Formula :=
  someF (fun u => if rel t u then labelF n u else bot)

/-- L: both successor phases, and only the appropriate compatible targets. -/
def localF {n : ℕ} (D : Tileset n) : Formula :=
  and
    (allF (fun i : Fin 3 => imp (phaseF n i)
      (and (gdia (tileTag n) (phaseF n (i + 1)))
           (gdia (tileTag n) (phaseF n (i + 2))))))
    (allF (fun i : Fin 3 => allF (fun t : Fin n =>
      imp (and (phaseF n i) (labelF n t))
        (gbox (tileTag n)
          (or (and (phaseF n (i + 1)) (allowedF D.horizontal t))
              (and (phaseF n (i + 2)) (allowedF D.vertical t)))))))

/-- Church–Rosser and closure, with one formula argument. -/
def crF (T a : Formula) : Formula := imp (gdia T (gbox T a)) (gbox T (gdia T a))
def clF (T a : Formula) : Formula := imp (gbox T a) (gbox T (gbox T a))

/-- Generic version of B(a); this allows separate syntax-level lemmas. -/
def bodyF (T L a : Formula) : Formula :=
  and (gdia T top) (and (gbox T (and L (crF T a))) (clF T a))

def B {n : ℕ} (D : Tileset n) (a : Formula) : Formula :=
  bodyF (tileTag n) (localF D) a

/-- A slightly stronger raw-path guard, used by the existing KUnif.compression
    theorem with d=3 and D=⊥. It checks all raw paths of length 1,…,8 ending at
    a hub, not only H∪H². This strengthens the antecedent and is still harmless
    in the negative model with a unique hub. This is the stronger raw-feedback variant of V8, not a framewise-equivalent rewriting of its other guards. -/
def psiRaw {n : ℕ} (D : Tileset n) : Formula :=
  if n = 0 then top else imp (and (gammaF (hubTag n) 3 (var 0)) (B D (var 0))) bot

/-- Finite obstruction exactly as needed by the generic compression theorem. -/
def FiniteObstruction {n : ℕ} (D : Tileset n) : Prop :=
  ∃ θs : List Formula, (∀ θ ∈ θs, Ground θ) ∧
    Valid (imp (bigAnd (θs.map (B D))) bot)

/-- Target for the stronger raw-guard variant; not assumed as an axiom. -/
def MainReduction {n : ℕ} (D : Tileset n) : Prop :=
  (¬ D.Tileable) ↔ Unifiable (psiRaw D)

end KDomino
