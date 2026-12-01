module

public import KMargins.Stages

/-! Arbitrary-frame positive direction. The only witnesses depending on the
halting time are the two finite ground substitution values. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins
open Formula

namespace Formula
variable {I V : Type}
def Valid (A : Formula I V) : Prop :=
  ∀ (W : Type) (R : I → W → W → Prop) (e : V → W → Prop) (x : W), Sat R e A x

def Unifiable (A : Formula I V) : Prop := ∃ s : V → Formula I V, Valid (subst s A)
end Formula

section LocalTests
variable {W : Type} (R : Rel W) (e : Val W)

theorem C_congr (r : Bool) (X Y : F) (u : W)
    (h : ∀ v, R .c u v → Sat R e (B r) v → (Sat R e X v ↔ Sat R e Y v)) :
    Sat R e (C r X) u ↔ Sat R e (C r Y) u := by
  rw [sat_C, sat_C]
  constructor
  · rintro ⟨he,ha⟩
    exact ⟨he,fun v hv hb => (h v hv hb).mp (ha v hv hb)⟩
  · rintro ⟨he,ha⟩
    exact ⟨he,fun v hv hb => (h v hv hb).mpr (ha v hv hb)⟩

theorem local_pattern (r : Bool) (t : Pattern) (n : Nat) (u : W)
    (h0 : ∀ v, R .c u v → (Sat R e (B r) v ∧ e false v ↔ Sat R e (E r n) v))
    (h1 : ∀ v w, R .c u v → R .a v w →
      (Sat R e (B r) w ∧ e false w ↔ Sat R e (E r n) w)) :
    Sat R e (C r (pat r t p)) u ↔ Sat R e (C r (E r (t.number n))) u := by
  cases t with
  | zero => rfl
  | plain =>
    apply C_congr R e
    intro v hv hb
    exact ⟨fun hp => (h0 v hv).mp ⟨hb,hp⟩,fun he => ((h0 v hv).mpr he).2⟩
  | shift =>
    change Sat R e (C r (T r p)) u ↔ Sat R e (C r (T r (E r n))) u
    apply C_congr R e
    intro v hv _
    rw [sat_T,sat_T]
    constructor
    · rintro ⟨hb,he,ha⟩
      refine ⟨hb,he,fun w hw => ?_⟩
      have hn := (h1 v w hv hw).mp (ha w hw)
      exact ⟨E_sort R e r n w hn,hn⟩
    · rintro ⟨hb,he,ha⟩
      exact ⟨hb,he,fun w hw => (h1 v w hv hw).mpr (ha w hw).2⟩

theorem local_Q (x : W) (num : Bool → Nat) (j : Nat) (t1 t2 : Pattern)
    (h0 : ∀ u v, R .g x u → R .c u v → ∀ r,
      (Sat R e (B r) v ∧ e false v ↔ Sat R e (E r (num r)) v))
    (h1 : ∀ u v w, R .g x u → R .c u v → R .a v w → ∀ r,
      (Sat R e (B r) w ∧ e false w ↔ Sat R e (E r (num r)) w)) :
    Sat R e (Q j (pat false t1 p) (pat true t2 p)) x ↔
      Sat R e (Q j (E false (t1.number (num false))) (E true (t2.number (num true)))) x := by
  rw [sat_Q,sat_Q]
  have he (u : W) (hu : R .g x u) (r : Bool) (t : Pattern) :=
    local_pattern R e r t (num r) u (fun v hv => h0 u v hu hv r)
      (fun v w hv hw => h1 u v w hu hv hw r)
  constructor
  · rintro ⟨u,hu,hs,hk,hl⟩
    exact ⟨u,hu,hs,(he u hu false t1).mp hk,(he u hu true t2).mp hl⟩
  · rintro ⟨u,hu,hs,hk,hl⟩
    exact ⟨u,hu,hs,(he u hu false t1).mpr hk,(he u hu true t2).mpr hl⟩
end LocalTests

section Positive
variable {W : Type} (R : Rel W) (e : Val W)

theorem halting_at_point (M : Machine) (N : Nat) (hN : (M.run N).state = M.halt)
    (hp : ∀ x, e false x ↔ Sat R e (witness M N false) x)
    (hz : ∀ x, e true x ↔ Sat R e (witness M N true) x) (x : W) :
    Sat R e (input M) x := by
  classical
  let A := runTests M
  let L := stage N A
  let col := stageColor R e N A
  have hb : ∀ y, col y < N+1 := stageColor_bound R e N A
  have hc : ∀ i y, i < N+1 → (Sat R e (L i) y ↔ col y = i) := stageColor_spec R e N A
  change Sat R e (guard M) x →
    (¬ Sat R e (Ax M) x) ∨ Sat R e (delta p) x ∨ Sat R e (delta z) x
  intro hg
  have hHub : Sat R e H x := hg.1
  have hStart : Sat R e (A 0) x := hg.2.1
  have hGoal : ¬ Sat R e (goalTest M) x := hg.2.2.1
  have hRet : Sat R e ret x := hg.2.2.2
  have hMissing : ¬ Sat R e (A N) x := fun h => hGoal (cfg_goal R e M (M.run N) x hN h)
  obtain ⟨i,hi,hL⟩ := first_missing R e N A x hStart hMissing
  have hCol : col x = i := (hc i x (by omega)).mp hL
  have hP (v : W) : e false v ↔ Sat R e (selector N L (selectN M)) v := hp v
  have hZ (v : W) : e true v ↔ Sat R e (secondForm (N+1) L) v := hz v
  by_cases hDiff : ColorDiff (D R) col x
  · have hBits := bits_disagree R e (N+1) L col hb hc x hDiff
    have hHubBit (v : W) (hh : Sat R e H v) :
        Sat R e p v ↔ Sat R e (upForm (N+1) L) v :=
      (hP v).trans (selector_on_H R e N L (selectN M) v hh)
    right
    rcases hBits with ⟨y,hy,hd⟩ | ⟨y,hy,hd⟩
    · left
      apply (sat_delta R e p x).mpr
      refine ⟨y,hy,?_⟩
      intro he
      exact hd ((hHubBit x hHub).symm.trans
        (he.trans (hHubBit y (ret_D_H R e x y hRet hy))))
    · right
      apply (sat_delta R e z x).mpr
      refine ⟨y,hy,?_⟩
      intro he
      exact hd ((hZ x).symm.trans (he.trans (hZ y)))
  · have hSame : ∀ y, D R x y → col y = i := by
      intro y hy
      apply Classical.byContradiction
      intro hn
      exact hDiff ⟨y,hy,fun he => hn (he.symm.trans hCol)⟩
    have hAt (v : W) (hr : Sat R e returnTest v)
        (hLink : ∀ y, R .g v y → D R x y) (r : Bool) :
        (Sat R e (B r) v ∧ e false v) ↔ Sat R e (E r (selectN M i r)) v := by
      have he := (sat_return R e v).mp hr
      rw [hP v]
      exact selector_on_number R e N L (selectN M) col hc v i hi he.1
        (fun y hy => hSame y (hLink y hy)) r
    have h0 (u v : W) (hu : R .g x u) (hv : R .c u v) (r : Bool) :=
      hAt v (ret_gc R e x u v hRet hu hv) (fun y hy => Or.inl ⟨u,v,hu,hv,hy⟩) r
    have h1 (u v w : W) (hu : R .g x u) (hv : R .c u v) (hw : R .a v w) (r : Bool) :=
      hAt w (ret_gca R e x u v w hRet hu hv hw)
        (fun y hy => Or.inr ⟨u,v,w,hu,hv,hw,hy⟩) r
    let u := M.run i
    let b := (M.instr u.state).active u
    have hStage := (sat_stage_active R e N A i hi x).mp hL
    have hHere : Sat R e (cfgTest Fin.val u) x := hStage.1 i (by omega)
    have hNext : ¬ Sat R e (cfgTest Fin.val (b.next u)) x := hStage.2
    have hState : u.state ≠ M.halt := fun he => hGoal (cfg_goal R e M u x he hHere)
    have he : b.enabled u := Instr.active_enabled _ _
    have hBk : b.left.before.number (selectN M i false) = u.k :=
      Action.pattern_before _ _ he.1
    have hBl : b.right.before.number (selectN M i true) = u.l :=
      Action.pattern_before _ _ he.2
    have hAk : b.left.after.number (selectN M i false) = (b.next u).k :=
      Action.pattern_after _ _ he.1
    have hAl : b.right.after.number (selectN M i true) = (b.next u).l :=
      Action.pattern_after _ _ he.2
    have hBefore := local_Q R e x (selectN M i) u.state.val b.left.before b.right.before h0 h1
    have hAfter := local_Q R e x (selectN M i) b.dest.val b.left.after b.right.after h0 h1
    rw [hBk,hBl] at hBefore
    rw [hAk,hAl] at hAfter
    left
    intro hAx
    have hClause := (sat_Ax R e M x).mp hAx u.state hState b (Instr.active_mem _ _)
    change Sat R e (Q u.state.val (pat false b.left.before p) (pat true b.right.before p)) x →
      Sat R e (Q b.dest.val (pat false b.left.after p) (pat true b.right.after p)) x at hClause
    exact hNext (hAfter.mp (hClause (hBefore.mpr hHere)))
end Positive

theorem halting_ground_valid (M : Machine) (N : Nat) (hN : (M.run N).state = M.halt) :
    Valid (subst (witness M N) (input M)) := by
  intro W R e x
  apply (sat_subst R e (witness M N) (input M) x).mpr
  let f : Val W := fun b v => Sat R e (witness M N b) v
  have he (b : Bool) (v : W) : f b v ↔ Sat R f (witness M N b) v :=
    sat_ground R e f _ (ground_witness M N b) v
  exact halting_at_point R f M N hN (he false) (he true) x

theorem halting_unifiable_multi (M : Machine) (h : M.Halts) : Unifiable (input M) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨witness M N,halting_ground_valid M N hN⟩
end KMargins
