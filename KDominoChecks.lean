import KDomino

open Lean Elab Command KUnif KDomino

/-! The download's `Check.lean`, ported (not part of the library). Run with
`lake env lean KDominoChecks.lean` after `lake build`. -/

/-! Independent statement checks. These are elaborated by Lean, not merely
printed descriptions of the intended theorem. No assumptions of admissibility,
finite models, ground-only substitutions, or an undecidable monoid problem. -/
example : Unifiable = (fun A : Formula => ∃ s : ℕ → Formula, A.subst s ∈ K) := rfl
example : K = {A : Formula | ∀ (W : Type) [Nonempty W] (R : W → W → Prop), ValidIn R A} := rfl
example : OnlyP = (fun A : Formula => ∀ n ∈ A.vars, n = 0) := rfl
example : gnum = (fun A : Formula => Encodable.encode (code A)) := rfl
example : MainTheorem = (¬ ComputablePred (fun n : ℕ =>
    ∃ A : Formula, gnum A = n ∧ OnlyP A ∧ Unifiable A)) := rfl
example : MainTheoremAllFormulas = (¬ ComputablePred (fun n : ℕ =>
    ∃ A : Formula, gnum A = n ∧ Unifiable A)) := rfl
example : MainTheoremPromise = (¬ ∃ f : ℕ → Bool, Computable f ∧
    ∀ A : Formula, OnlyP A → (f (gnum A) = true ↔ Unifiable A)) := rfl
example (n : ℕ) (D : Tileset n) :
    (∃ f : ℕ → ℕ → Fin n,
      (∀ i j, D.horizontal (f i j) (f (i+1) j) = true) ∧
      (∀ i j, D.vertical (f i j) (f i (j+1)) = true)) ↔ D.Tileable := Iff.rfl
example (n : ℕ) (D : Tileset n) : OnlyP (psiRaw D) ∧
    ((¬ D.Tileable) ↔ ∃ s : ℕ → Formula, (psiRaw D).subst s ∈ K) :=
  domino_reduction_one_variable D
example : Computable reductionCode := computable_reductionCode

-- Additional independent contracts. These check literal definitions and
-- theorem signatures, not just names or equivalent informal statements.
section Representation
open Formula
variable {W : Type} (R : W → W → Prop) (V : ℕ → Set W)
variable (x y : W) (a b : Formula) (s : ℕ → Formula) (i : ℕ)
example : Sat R V x (var i) ↔ x ∈ V i := Iff.rfl
example : Sat R V x (imp a b) ↔ (Sat R V x a → Sat R V x b) := Iff.rfl
example : Sat R V x (box a) ↔ ∀ z, R x z → Sat R V z a := Iff.rfl
example : (var i).subst s = s i := rfl
example : (box a).subst s = box (a.subst s) := rfl
example : (imp a b).subst s = imp (a.subst s) (b.subst s) := rfl
example : Sat R V x (a.subst s) ↔ Sat R (fun j => {z | Sat R V z (s j)}) x a :=
  sat_subst s a x
example : targetRel R V b x y ↔ R x y ∧ Sat R V y b := Iff.rfl
example : gbox b a = box (imp b a) := rfl
example : gdia b a = neg (box (neg (and b a))) := rfl
example : crF b a = imp (gdia b (gbox b a)) (gbox b (gdia b a)) := rfl
example : clF b a = imp (gbox b a) (gbox b (gbox b a)) := rfl
example (L : Formula) : bodyF b L a =
    and (gdia b top) (and (gbox b (and L (crF b a))) (clF b a)) := rfl
example : gammaF b 3 a = and b (bigAnd ((List.range 8).map (fun r =>
    and (imp a (boxIt (r + 1) (imp b a)))
      (imp (neg a) (boxIt (r + 1) (imp b (neg a))))))) := rfl
example (n : ℕ) (D : Tileset n) : psiRaw D =
    if n = 0 then top else imp (and (gammaF (hubTag n) 3 (var 0)) (B D (var 0))) bot := rfl
example (c : TilesetCode) (t u : Fin c.1) :
    (decodeTileset c).horizontal t u = decide ((t.val,u.val) ∈ c.2.1) := rfl
example (c : TilesetCode) (t u : Fin c.1) :
    (decodeTileset c).vertical t u = decide ((t.val,u.val) ∈ c.2.2) := rfl
example (c : TilesetCode) : code (psiRaw (decodeTileset c)) = cDomino c := code_domino c
example (c : TilesetCode) : reductionCode c = Encodable.encode (code (psiRaw (decodeTileset c))) := rfl
end Representation

#print Formula
#print Formula.subst
#print Sat
#print K
#print Ground
#print psiRaw
#print KUnif.code
#print axioms domino_reduction_one_variable
#print axioms computable_reductionCode
#print axioms undecidable_from_domino_hardness

/-- Fail, rather than only warn, if any local declaration uses additional axioms.
This includes generated declarations and declarations not on the final path. -/
elab "#audit_all_local_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless (`KUnif).isPrefixOf m || (`KDomino).isPrefixOf m do continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    let other := axs.filter (fun a => !std.contains a)
    unless other.isEmpty do bad := bad.push (c, other)
  if n == 0 then throwError "No local declarations inspected"
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in {bad.size} declarations: {bad.toList}"
  logInfo m!"Checked {n} local declarations: standard axioms only."

#audit_all_local_axioms
