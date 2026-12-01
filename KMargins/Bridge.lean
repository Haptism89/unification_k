module

public import KMargins.Main
public import KUnif.Basic

/-!
# Bridge to the main development `KUnif`

The download works with formulas `Formula I V` over a type `I` of box indices and a type `V` of
variables, and with validity `Valid` over all frames `W : Type`, the empty type included. The
main development `KUnif` has one box, the variables `p₀, p₁, …`, and the logic `KUnif.K` of the
formulas valid in every frame with a non-empty type of worlds.

* `toKUnif`: the translation of the monomodal formulas `Mono = Formula Unit Bool` of the download
  into `KUnif.Formula`; the variable `p = atom false` goes to `var 0`, the variable
  `z = atom true` goes to `var 1`, and `neg A` goes to `A → ⊥`.
* `ofKUnif`: the translation back, into `Formula Unit ℕ` (the variable `pₙ` goes to `atom n`).
* `unifiable_iff_kUnif_unifiable`: `A` is unifiable in the sense of the download iff its
  translation is unifiable in the sense of `KUnif`. The substitutions of the download take values
  in `Formula Unit Bool`, those of `KUnif` in formulas with the variables `p₀, p₁, …`; the two are
  connected by `unifiable_alphabet_iff`. Validity over all frames and over non-empty frames agree,
  since a formula is true at a world `x : W` only if `W` is non-empty.
* `vars_toKUnif`: the translation contains at most the variables `p₀` and `p₁`.
* `halts_iff_kUnif_unifiable`: the end-to-end statement
  `M.Halts ↔ KUnif.Unifiable (toKUnif (reduction M))`.
-/

@[expose] public section

set_option autoImplicit false

namespace KMargins
open Formula

/-- The index of the variable `atom b`: `p = atom false` is `p₀`, `z = atom true` is `p₁`. -/
def varIndex (b : Bool) : ℕ := if b then 1 else 0

/-- The translation of the monomodal formulas of the download into the formulas of `KUnif`. -/
def toKUnif : Mono → KUnif.Formula
  | .bot => .bot
  | .atom b => .var (varIndex b)
  | .neg A => KUnif.Formula.neg (toKUnif A)
  | .conj A B => .and (toKUnif A) (toKUnif B)
  | .disj A B => .or (toKUnif A) (toKUnif B)
  | .impl A B => .imp (toKUnif A) (toKUnif B)
  | .box _ A => .box (toKUnif A)

/-- The translation back: formulas of `KUnif` as monomodal formulas over the variables `ℕ`. -/
def ofKUnif : KUnif.Formula → Formula Unit ℕ
  | .var n => .atom n
  | .top => top
  | .bot => .bot
  | .and φ ψ => .conj (ofKUnif φ) (ofKUnif ψ)
  | .or φ ψ => .disj (ofKUnif φ) (ofKUnif ψ)
  | .imp φ ψ => .impl (ofKUnif φ) (ofKUnif ψ)
  | .box φ => .box () (ofKUnif φ)

section Truth
variable {W : Type} (R : Unit → W → W → Prop)

/-- Truth is preserved by `toKUnif`. -/
theorem sat_toKUnif (V : ℕ → Set W) (A : Mono) (x : W) :
    KUnif.Sat (R ()) V x (toKUnif A) ↔ Sat R (fun b w => w ∈ V (varIndex b)) A x := by
  induction A generalizing x with
  | bot => exact Iff.rfl
  | atom b => exact Iff.rfl
  | neg A ih => exact not_congr (ih x)
  | conj A B ihA ihB => exact and_congr (ihA x) (ihB x)
  | disj A B ihA ihB => exact or_congr (ihA x) (ihB x)
  | impl A B ihA ihB => exact imp_congr (ihA x) (ihB x)
  | box i A ih => cases i; exact forall_congr' fun y => imp_congr_right fun _ => ih y

/-- Truth is preserved by `ofKUnif`. -/
theorem sat_ofKUnif (e : ℕ → W → Prop) (φ : KUnif.Formula) (x : W) :
    Sat R e (ofKUnif φ) x ↔ KUnif.Sat (R ()) (fun n => {w | e n w}) x φ := by
  induction φ generalizing x with
  | var n => exact Iff.rfl
  | top => exact iff_of_true (sat_top R e x) trivial
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ x) (ihψ x)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ x) (ihψ x)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ x) (ihψ x)
  | box φ ih => exact forall_congr' fun y => imp_congr_right fun _ => ih y

end Truth

/-- `toKUnif` commutes with substitution. -/
theorem toKUnif_subst (s : Bool → Mono) (σ : ℕ → KUnif.Formula)
    (hσ : ∀ b, σ (varIndex b) = toKUnif (s b)) (A : Mono) :
    toKUnif (subst s A) = (toKUnif A).subst σ := by
  induction A with
  | bot => rfl
  | atom b => exact (hσ b).symm
  | neg A ih => simp only [subst, toKUnif, KUnif.Formula.neg, KUnif.Formula.subst, ih]
  | conj A B ihA ihB => simp only [subst, toKUnif, KUnif.Formula.subst, ihA, ihB]
  | disj A B ihA ihB => simp only [subst, toKUnif, KUnif.Formula.subst, ihA, ihB]
  | impl A B ihA ihB => simp only [subst, toKUnif, KUnif.Formula.subst, ihA, ihB]
  | box i A ih => simp only [subst, toKUnif, KUnif.Formula.subst, ih]

/-- The translation of a monomodal formula contains at most the variables `p₀` and `p₁`. -/
theorem vars_toKUnif (A : Mono) : ∀ n ∈ (toKUnif A).vars, n ≤ 1 := by
  induction A with
  | bot => intro n hn; simp [toKUnif, KUnif.Formula.vars] at hn
  | atom b =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.vars, Set.mem_singleton_iff] at hn
    subst hn
    cases b <;> simp [varIndex]
  | neg A ih =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.neg, KUnif.Formula.vars, Set.mem_union,
      Set.mem_empty_iff_false, or_false] at hn
    exact ih n hn
  | conj A B ihA ihB =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.vars, Set.mem_union] at hn
    exact hn.elim (ihA n) (ihB n)
  | disj A B ihA ihB =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.vars, Set.mem_union] at hn
    exact hn.elim (ihA n) (ihB n)
  | impl A B ihA ihB =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.vars, Set.mem_union] at hn
    exact hn.elim (ihA n) (ihB n)
  | box i A ih =>
    intro n hn
    simp only [toKUnif, KUnif.Formula.vars] at hn
    exact ih n hn

/-- A monomodal formula is valid in the sense of the download (all frames `W : Type`, the empty
one included) iff its translation belongs to `KUnif.K` (all frames with a non-empty type of
worlds). -/
theorem valid_iff_mem_K (A : Mono) : Valid A ↔ toKUnif A ∈ KUnif.K := by
  constructor
  · intro h W _ R V x
    exact (sat_toKUnif (fun _ => R) V A x).mpr (h W (fun _ => R) _ x)
  · intro h W R e x
    have : Nonempty W := ⟨x⟩
    have hx := (sat_toKUnif R (fun n => {w | e (n == 1) w}) A x).mp (h W (R ()) _ x)
    have hval : (fun b w => w ∈ {w | e (varIndex b == 1) w}) = e := by
      funext b w
      cases b <;> rfl
    rw [hval] at hx
    exact hx

/-- **Bridge.** A monomodal formula of the download is unifiable in the sense of the download
iff its translation is unifiable in the sense of `KUnif`. -/
theorem unifiable_iff_kUnif_unifiable (A : Mono) :
    Unifiable A ↔ KUnif.Unifiable (toKUnif A) := by
  constructor
  · rintro ⟨s, hs⟩
    let σ : ℕ → KUnif.Formula := fun n => if n = 0 then toKUnif (s false) else toKUnif (s true)
    refine ⟨σ, ?_⟩
    rw [← toKUnif_subst s σ (fun b => by cases b <;> rfl) A]
    exact (valid_iff_mem_K _).mp hs
  · rintro ⟨σ, hσ⟩
    refine (unifiable_alphabet_iff (V' := ℕ) A).mpr ⟨fun b => ofKUnif (σ (varIndex b)), ?_⟩
    intro W R e x
    have : Nonempty W := ⟨x⟩
    have h := hσ W (R ()) (fun n => {w | e n w}) x
    rw [KUnif.sat_subst, sat_toKUnif] at h
    apply (sat_subst R e _ A x).mpr
    have hval : (fun b y => Sat R e (ofKUnif (σ (varIndex b))) y) =
        (fun b w => w ∈ {v | KUnif.Sat (R ()) (fun n => {w | e n w}) v (σ (varIndex b))}) := by
      funext b y
      exact propext (sat_ofKUnif R e _ y)
    rw [hval]
    exact h

/-- **End-to-end statement.** A two-counter machine halts iff the translation of its reduction
instance is unifiable in the sense of `KUnif`. -/
theorem halts_iff_kUnif_unifiable (M : Machine) :
    M.Halts ↔ KUnif.Unifiable (toKUnif (reduction M)) :=
  (halts_iff_K_unifiable M).trans (unifiable_iff_kUnif_unifiable (reduction M))

end KMargins
