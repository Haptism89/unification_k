module

public import KMargins.Bits

/-! The finite input formula. Its construction never evaluates a run. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins
open Formula

def p : F := .atom false
def z : F := .atom true

def clauseForm {S : Type} (idx : S → Nat) (j : S) (b : Clause S) : F :=
  .impl (Q (idx j) (pat false b.left.before p) (pat true b.right.before p))
    (Q (idx b.dest) (pat false b.left.after p) (pat true b.right.after p))

def stateAx (M : Machine) (j : M.State) : F :=
  if j = M.halt then top else
    allList ((M.instr j).clauses.map (clauseForm Fin.val j))

def Ax (M : Machine) : F := bigAnd (M.states+1) fun j =>
  if h : j < M.states+1 then stateAx M ⟨j,h⟩ else top

def startTest (M : Machine) : F := cfgTest Fin.val M.initial
def goalTest (M : Machine) : F := dia .g (AState M.halt.val)
def guard (M : Machine) : F :=
  .conj H (.conj (startTest M) (.conj (.neg (goalTest M)) ret))
def input (M : Machine) : F :=
  .impl (guard M) (.disj (.neg (Ax M)) (.disj (delta p) (delta z)))

theorem ground_guard (M : Machine) : Ground (guard M) :=
  ⟨ground_H,ground_cfgTest Fin.val M.initial,ground_sort _,
    ⟨True.intro,ground_H⟩,⟨True.intro,ground_H⟩⟩

section Semantics
variable {W : Type} (R : Rel W) (e : Val W)

theorem sat_Ax (M : Machine) (x : W) : Sat R e (Ax M) x ↔
    ∀ j : M.State, j ≠ M.halt → ∀ b, b ∈ (M.instr j).clauses →
      Sat R e (clauseForm Fin.val j b) x := by
  rw [Ax, sat_bigAnd]
  constructor
  · intro h j hj b hb
    have hJ := h j.val j.isLt
    rw [dite_eq_left j.isLt] at hJ
    change Sat R e (stateAx M j) x at hJ
    rw [stateAx, ite_eq_right hj, sat_allList] at hJ
    exact hJ _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
  · intro h n hn
    rw [dite_eq_left hn, stateAx]
    by_cases hj : (⟨n,hn⟩ : M.State) = M.halt
    · rw [ite_eq_left hj]
      exact sat_top R e x
    · rw [ite_eq_right hj, sat_allList]
      intro A hA
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hA
      exact h _ hj b hb

theorem cfg_goal (M : Machine) (u : M.Cfg) (x : W) (hj : u.state = M.halt)
    (h : Sat R e (cfgTest Fin.val u) x) : Sat R e (goalTest M) x := by
  obtain ⟨v,hv,hs,_,_⟩ := (sat_Q R e u.state.val _ _ x).mp h
  exact (sat_dia R e .g _ x).mpr ⟨v,hv,by simpa [hj] using hs⟩
end Semantics
end KMargins
