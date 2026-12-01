module

public import KMargins.Machine
public import Mathlib.Computability.Primrec.List

/-!
# Coding of two-counter machines by natural numbers

A machine `M` with the states `0, …, n` (`n = M.states`) is coded by its raw form
`M.raw = (n, start, halt, codes)` in `ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)`, where `codes` lists the codes
`(kind, first target, second target)` of its instructions:

| instruction | code |
|---|---|
| `inc1 j` | `(0, j, 0)` |
| `inc2 j` | `(1, j, 0)` |
| `dec1 j k` | `(2, j, k)` |
| `dec2 j k` | `(3, j, k)` |
| `jump j` | `(4, j, 0)` |

`Machine.raw` is a bijection between machines and the raw forms `x` with `RawMachine.Ok x`
(`machineEquiv`), and `RawMachine.Ok` is a primitive recursive predicate. Machines therefore
carry the `Primcodable` structure of the subtype `{x // RawMachine.Ok x}` of Mathlib's standard
`Primcodable` type `ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)`; the code of `M` is the code of `M.raw`.
-/

@[expose] public section

set_option autoImplicit false

namespace KMargins

/-- The code of an instruction: its kind and its two targets. -/
def Instr.raw {n : ℕ} : Instr (Fin (n + 1)) → ℕ × ℕ × ℕ
  | .inc1 j => (0, j.val, 0)
  | .inc2 j => (1, j.val, 0)
  | .dec1 j k => (2, j.val, k.val)
  | .dec2 j k => (3, j.val, k.val)
  | .jump j => (4, j.val, 0)

/-- The state `min a n` of a machine with the states `0, …, n`. -/
def clampState (n a : ℕ) : Fin (n + 1) := ⟨min a n, Nat.lt_succ_of_le (Nat.min_le_right a n)⟩

/-- The instruction with a given code (codes out of range are read in a fixed way). -/
def Instr.ofRaw (n : ℕ) (c : ℕ × ℕ × ℕ) : Instr (Fin (n + 1)) :=
  match c.1 with
  | 0 => .inc1 (clampState n c.2.1)
  | 1 => .inc2 (clampState n c.2.1)
  | 2 => .dec1 (clampState n c.2.1) (clampState n c.2.2)
  | 3 => .dec2 (clampState n c.2.1) (clampState n c.2.2)
  | _ => .jump (clampState n c.2.1)

/-- Raw forms of machines. -/
abbrev RawMachine := ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)

/-- The raw form of a machine: number of the last state, start, halt, instruction codes. -/
def Machine.raw (M : Machine) : RawMachine :=
  (M.states, M.start.val, M.halt.val, M.code.map Instr.raw)

/-- The machine with a given raw form. -/
def Machine.ofRaw (x : RawMachine) : Machine where
  states := x.1
  start := clampState x.1 x.2.1
  halt := clampState x.1 x.2.2.1
  code := x.2.2.2.map (Instr.ofRaw x.1)

theorem clampState_val {n : ℕ} (j : Fin (n + 1)) : clampState n j.val = j :=
  Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ j.isLt))

theorem Instr.ofRaw_raw {n : ℕ} (i : Instr (Fin (n + 1))) : Instr.ofRaw n i.raw = i := by
  cases i <;> simp only [Instr.raw, Instr.ofRaw, clampState_val]

theorem Machine.ofRaw_raw (M : Machine) : Machine.ofRaw M.raw = M := by
  obtain ⟨n, s, h, L⟩ := M
  simp only [Machine.raw, Machine.ofRaw, clampState_val, List.map_map, Function.comp_def,
    Instr.ofRaw_raw, List.map_id']

/-- The raw forms of machines: those that are fixed by reading and writing back. -/
def RawMachine.Ok (x : RawMachine) : Prop := (Machine.ofRaw x).raw = x

instance : DecidablePred RawMachine.Ok := fun x =>
  inferInstanceAs (Decidable ((Machine.ofRaw x).raw = x))

/-- The code of the instruction with code `c`, read in a machine with the states `0, …, n`. -/
def Instr.normRaw (n : ℕ) (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if c.1 = 0 then (0, min c.2.1 n, 0)
  else if c.1 = 1 then (1, min c.2.1 n, 0)
  else if c.1 = 2 then (2, min c.2.1 n, min c.2.2 n)
  else if c.1 = 3 then (3, min c.2.1 n, min c.2.2 n)
  else (4, min c.2.1 n, 0)

theorem Instr.raw_ofRaw (n : ℕ) (c : ℕ × ℕ × ℕ) :
    (Instr.ofRaw n c).raw = Instr.normRaw n c := by
  obtain ⟨t, a, b⟩ := c
  rcases t with _ | _ | _ | _ | t
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [Instr.ofRaw, Instr.raw, Instr.normRaw, clampState]

theorem Machine.raw_ofRaw (x : RawMachine) :
    (Machine.ofRaw x).raw =
      (x.1, min x.2.1 x.1, min x.2.2.1 x.1, x.2.2.2.map (Instr.normRaw x.1)) := by
  simp only [Machine.ofRaw, Machine.raw, clampState, List.map_map, Function.comp_def,
    Instr.raw_ofRaw]

open Primrec in
theorem primrec_normRaw : Primrec₂ Instr.normRaw := by
  have hk : ∀ k : ℕ, PrimrecPred fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 = k := fun k =>
    Primrec.eq.comp (fst.comp snd) (const k)
  have ha : Primrec fun x : ℕ × ℕ × ℕ × ℕ => min x.2.2.1 x.1 :=
    nat_min.comp (fst.comp (snd.comp snd)) fst
  have hb : Primrec fun x : ℕ × ℕ × ℕ × ℕ => min x.2.2.2 x.1 :=
    nat_min.comp (snd.comp (snd.comp snd)) fst
  have h := ite (hk 0) (pair (const 0) (pair ha (const 0)))
    (ite (hk 1) (pair (const 1) (pair ha (const 0)))
      (ite (hk 2) (pair (const 2) (pair ha hb))
        (ite (hk 3) (pair (const 3) (pair ha hb)) (pair (const 4) (pair ha (const 0))))))
  exact h.of_eq fun _ => rfl

theorem primrecPred_rawMachineOk : PrimrecPred RawMachine.Ok := by
  have h : Primrec fun x : RawMachine =>
      (x.1, min x.2.1 x.1, min x.2.2.1 x.1, x.2.2.2.map (Instr.normRaw x.1)) :=
    Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.pair
          (Primrec.nat_min.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
          (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (primrec_normRaw.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)))
  exact (Primrec.eq.comp h Primrec.id).of_eq fun x => by
    rw [RawMachine.Ok, Machine.raw_ofRaw]; exact Iff.rfl

instance primcodableRawMachineOk : Primcodable {x : RawMachine // x.Ok} :=
  Primcodable.subtype primrecPred_rawMachineOk

/-- Machines are in bijection with the raw forms `x` with `RawMachine.Ok x`. -/
def machineEquiv : Machine ≃ {x : RawMachine // x.Ok} where
  toFun M := ⟨M.raw, by rw [RawMachine.Ok, Machine.ofRaw_raw]⟩
  invFun x := Machine.ofRaw x.val
  left_inv := Machine.ofRaw_raw
  right_inv x := Subtype.ext x.2

/-- The coding of machines: the code of `M` is the code of its raw form `M.raw`. -/
instance primcodableMachine : Primcodable Machine :=
  Primcodable.ofEquiv _ machineEquiv

theorem primrec_machine_raw : Primrec Machine.raw :=
  (Primrec.subtype_val.comp Primrec.of_equiv).of_eq fun _ => rfl

theorem encode_machine (M : Machine) : Encodable.encode M = Encodable.encode M.raw := rfl

end KMargins
