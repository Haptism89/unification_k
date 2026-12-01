module

public import KMargins.Positive

/-! Uniform refutation on a possibly infinite run frame. No finite truncation
of a nonhalting execution is used. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins
open Formula

inductive RunWorld (M : Machine) where
  | hub
  | conf (u : M.Cfg)
  | num (r : Bool) (n : Nat)
  | mark (n : Nat)

namespace RunWorld
variable {M : Machine}
def height : RunWorld M → Nat
  | .hub => 2
  | .conf u => u.state.val+3
  | .num r _ => bIndex r
  | .mark n => n
end RunWorld

def coord {S : Type} (u : Config S) (r : Bool) : Nat := if r then u.l else u.k

def runRel (M : Machine) : Rel (RunWorld M)
  | .g, .hub, .conf u => M.Reach u
  | .g, .num _ _, .hub => True
  | .c, .conf u, .num r n => n = coord u r
  | .a, .num r n, .num t k => r = t ∧ n = k+1
  | .s, x, .mark k => k+1 = x.height
  | _, _, _ => False

section Shape
variable (M : Machine)
local notation "RW" => RunWorld M
local notation "R" => runRel M

theorem s_edge (x y : RW) : R .s x y ↔ ∃ k, y = .mark k ∧ k+1 = x.height := by
  cases y <;> simp [runRel]

theorem s_path (n : Nat) (x : RW) : Path (R .s) n x ↔ n ≤ x.height := by
  induction n generalizing x with
  | zero => simp [Path]
  | succ n ih =>
    change (∃ y, R .s x y ∧ Path (R .s) n y) ↔ _
    constructor
    · rintro ⟨y,hy,hp⟩
      obtain ⟨k,rfl,hk⟩ := (s_edge M x y).mp hy
      have hl := (ih (.mark k)).mp hp
      change n ≤ k at hl
      omega
    · intro h
      refine ⟨.mark (x.height-1),(s_edge M x _).mpr ⟨x.height-1,rfl,by omega⟩,?_⟩
      apply (ih _).mpr
      change n ≤ x.height-1
      omega

theorem run_sort (e : Val RW) (n : Nat) (x : RW) :
    Sat R e (sort n) x ↔ x.height = n := by
  change Sat R e (uniformHeight .s n) x ↔ x.height = n
  induction n generalizing x with
  | zero =>
    change (∀ y : RW, R .s x y → False) ↔ x.height = 0
    constructor
    · intro h
      by_cases hz : x.height = 0
      · exact hz
      · have hk : x.height - 1 + 1 = x.height := by omega
        exact False.elim (h (.mark (x.height-1))
          ((s_edge M x _).mpr ⟨x.height-1,rfl,hk⟩))
    · intro hx y hy
      obtain ⟨k,_,hk⟩ := (s_edge M x y).mp hy
      omega
  | succ n ih =>
    change (Sat R e (dia .s top) x ∧
      (∀ y : RW, R .s x y → Sat R e (uniformHeight .s n) y)) ↔ x.height = n+1
    constructor
    · rintro ⟨he,ha⟩
      obtain ⟨y,hy,_⟩ := (sat_dia R e .s top x).mp he
      obtain ⟨k,rfl,hk⟩ := (s_edge M x y).mp hy
      have h := (ih (.mark k)).mp (ha _ hy)
      change k = n at h
      omega
    · intro hx
      have hy : R .s x (.mark n) := (s_edge M x _).mpr ⟨n,rfl,hx.symm⟩
      refine ⟨(sat_dia R e .s top x).mpr ⟨.mark n,hy,sat_top R e _⟩,?_⟩
      intro y hy
      obtain ⟨k,rfl,hk⟩ := (s_edge M x y).mp hy
      apply (ih (.mark k)).mpr
      change k = n
      omega

theorem g_hub (y : RW) : R .g .hub y ↔ ∃ u, y = .conf u ∧ M.Reach u := by
  cases y <;> simp [runRel]

theorem g_num (r : Bool) (n : Nat) (y : RW) : R .g (.num r n) y ↔ y = .hub := by
  cases y <;> simp [runRel]

theorem c_conf (u : M.Cfg) (y : RW) : R .c (.conf u) y ↔ ∃ r, y = .num r (coord u r) := by
  cases y with
  | hub => simp [runRel]
  | conf v => simp [runRel]
  | mark k => simp [runRel]
  | num r n =>
    change n = coord u r ↔ _
    constructor
    · intro h
      exact ⟨r,by rw [h]⟩
    · rintro ⟨t,h⟩
      cases h
      rfl

theorem a_num (r : Bool) (n : Nat) (y : RW) : R .a (.num r n) y ↔
    ∃ k, n = k+1 ∧ y = .num r k := by
  cases y with
  | hub => simp [runRel]
  | conf u => simp [runRel]
  | mark k => simp [runRel]
  | num t k =>
    change (r=t ∧ n=k+1) ↔ _
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨k,h,rfl⟩
    · rintro ⟨k',hn,he⟩
      cases he
      exact ⟨rfl,hn⟩

theorem run_B_num (e : Val RW) (r t : Bool) (n : Nat) :
    Sat R e (B r) (.num t n) ↔ r=t := by
  change Sat R e (sort (bIndex r)) (.num t n) ↔ _
  rw [run_sort]
  cases r <;> cases t <;> simp [RunWorld.height,bIndex]

theorem run_H (e : Val RW) : Sat R e H (.hub : RW) :=
  (run_sort M e 2 .hub).mpr rfl

theorem run_T (e : Val RW) (r : Bool) (X : F) (n : Nat) :
    Sat R e (T r X) (.num r n) ↔ ∃ k, n = k+1 ∧ Sat R e X (.num r k) := by
  rw [sat_T]
  constructor
  · rintro ⟨_,⟨y,hy⟩,ha⟩
    obtain ⟨k,hk,rfl⟩ := (a_num M r n y).mp hy
    exact ⟨k,hk,(ha _ hy).2⟩
  · rintro ⟨k,hk,hX⟩
    refine ⟨(run_B_num M e r r n).mpr rfl,
      ⟨.num r k,(a_num M r n _).mpr ⟨k,hk,rfl⟩⟩,?_⟩
    intro y hy
    obtain ⟨j,hj,rfl⟩ := (a_num M r n y).mp hy
    have he : j=k := by omega
    subst j
    exact ⟨(run_B_num M e r r k).mpr rfl,hX⟩

theorem run_E (e : Val RW) (r : Bool) (n k : Nat) :
    Sat R e (E r n) (.num r k) ↔ k=n := by
  induction n generalizing k with
  | zero =>
    change (Sat R e (B r) (.num r k) ∧ (∀ y, R .a (.num r k) y → False)) ↔ k=0
    constructor
    · rintro ⟨_,ha⟩
      apply Classical.byContradiction
      intro hn
      exact ha (.num r (k-1)) ((a_num M r k _).mpr ⟨k-1,by omega,rfl⟩)
    · intro hk
      refine ⟨(run_B_num M e r r k).mpr rfl,?_⟩
      intro y hy
      obtain ⟨j,hj,_⟩ := (a_num M r k y).mp hy
      omega
  | succ n ih =>
    change Sat R e (T r (E r n)) (.num r k) ↔ k=n+1
    rw [run_T]
    constructor
    · rintro ⟨j,hj,hE⟩
      have he := (ih j).mp hE
      omega
    · intro hk
      exact ⟨n,hk,(ih n).mpr rfl⟩

theorem run_C (e : Val RW) (r : Bool) (X : F) (u : M.Cfg) :
    Sat R e (C r X) (.conf u) ↔ Sat R e X (.num r (coord u r)) := by
  rw [sat_C]
  have he : R .c (.conf u) (.num r (coord u r)) := (c_conf M u _).mpr ⟨r,rfl⟩
  have hb : Sat R e (B r) (.num r (coord u r)) := (run_B_num M e r r _).mpr rfl
  constructor
  · rintro ⟨_,ha⟩
    exact ha _ he hb
  · intro hx
    refine ⟨⟨_,he,hb⟩,?_⟩
    intro y hy hB
    obtain ⟨t,rfl⟩ := (c_conf M u y).mp hy
    have hrt := (run_B_num M e r t _).mp hB
    subst t
    exact hx

theorem run_Q (e : Val RW) (j : Nat) (X Y : F) :
    Sat R e (Q j X Y) .hub ↔ ∃ u : M.Cfg, M.Reach u ∧ u.state.val = j ∧
      Sat R e X (.num false u.k) ∧ Sat R e Y (.num true u.l) := by
  rw [sat_Q]
  constructor
  · rintro ⟨v,hv,hs,hk,hl⟩
    obtain ⟨u,rfl,hu⟩ := (g_hub M v).mp hv
    have hj := (run_sort M e (j+3) (.conf u)).mp hs
    change u.state.val+3=j+3 at hj
    exact ⟨u,hu,by omega,(run_C M e false X u).mp hk,(run_C M e true Y u).mp hl⟩
  · rintro ⟨u,hu,hj,hk,hl⟩
    refine ⟨.conf u,(g_hub M _).mpr ⟨u,rfl,hu⟩,?_ ,
      (run_C M e false X u).mpr hk,(run_C M e true Y u).mpr hl⟩
    apply (run_sort M e (j+3) (.conf u)).mpr
    change u.state.val+3=j+3
    omega

theorem run_pat (e : Val RW) (r : Bool) (t : Pattern) (n : Nat) :
    Sat R e (pat r t p) (.num r n) ↔ t.holds (fun k => e false (.num r k)) n := by
  cases t with
  | plain => rfl
  | shift => exact run_T M e r p n
  | zero => exact run_E M e r 0 n

theorem return_num (e : Val RW) (r : Bool) (n : Nat) :
    Sat R e returnTest (.num r n) := by
  apply (sat_return R e _).mpr
  refine ⟨⟨.hub,(g_num M r n _).mpr rfl⟩,?_⟩
  intro y hy
  have hEq := (g_num M r n y).mp hy
  subst y
  exact run_H M e

theorem run_ret (e : Val RW) : Sat R e ret .hub := by
  change ∀ u, R .g .hub u → ∀ v, R .c u v →
    Sat R e returnTest v ∧ (∀ w, R .a v w → Sat R e returnTest w)
  intro v hv w hw
  obtain ⟨u,rfl,_⟩ := (g_hub M v).mp hv
  obtain ⟨r,rfl⟩ := (c_conf M u w).mp hw
  refine ⟨return_num M e r _,?_⟩
  intro y hy
  obtain ⟨k,_,rfl⟩ := (a_num M r _ y).mp hy
  exact return_num M e r k

theorem run_D_only (y : RW) (h : D R .hub y) : y = .hub := by
  rcases h with ⟨u,v,hu,hv,hy⟩ | ⟨u,v,w,hu,hv,hw,hy⟩
  · obtain ⟨a,rfl,_⟩ := (g_hub M u).mp hu
    obtain ⟨r,rfl⟩ := (c_conf M a v).mp hv
    exact (g_num M r _ y).mp hy
  · obtain ⟨a,rfl,_⟩ := (g_hub M u).mp hu
    obtain ⟨r,rfl⟩ := (c_conf M a v).mp hv
    obtain ⟨k,_,rfl⟩ := (a_num M r _ w).mp hw
    exact (g_num M r k y).mp hy

theorem run_delta_false (e : Val RW) (X : F) : ¬ Sat R e (delta X) .hub := by
  intro h
  obtain ⟨y,hy,hn⟩ := (sat_delta R e X .hub).mp h
  have he := run_D_only M y hy
  subst y
  exact hn Iff.rfl

theorem run_start (e : Val RW) : Sat R e (startTest M) .hub := by
  apply (run_Q M e M.start.val (E false 0) (E true 0)).mpr
  exact ⟨M.initial,M.reach_initial,rfl,(run_E M e false 0 0).mpr rfl,
    (run_E M e true 0 0).mpr rfl⟩

theorem run_no_goal (e : Val RW) (hn : ¬ M.Halts) : ¬ Sat R e (goalTest M) .hub := by
  intro h
  obtain ⟨v,hv,hs⟩ := (sat_dia R e .g _ .hub).mp h
  obtain ⟨u,rfl,hu⟩ := (g_hub M v).mp hv
  have he := (run_sort M e (M.halt.val+3) (.conf u)).mp hs
  change u.state.val+3 = M.halt.val+3 at he
  exact M.reach_not_halt hn u hu (Fin.ext (by omega))

theorem run_Ax (e : Val RW) : Sat R e (Ax M) .hub := by
  apply (sat_Ax R e M .hub).mpr
  intro j hj b hmem
  change Sat R e (Q j.val (pat false b.left.before p) (pat true b.right.before p)) .hub →
    Sat R e (Q b.dest.val (pat false b.left.after p) (pat true b.right.after p)) .hub
  intro hAnte
  obtain ⟨u,hu,hj',hk,hl⟩ := (run_Q M e j.val _ _).mp hAnte
  have hEq : u.state=j := Fin.ext hj'
  subst j
  have hK := (run_pat M e false b.left.before u.k).mp hk
  have hL := (run_pat M e true b.right.before u.l).mp hl
  have he : b.enabled u := ⟨Action.before_enabled _ _ _ hK,Action.before_enabled _ _ _ hL⟩
  have hb := Instr.enabled_eq_active (M.instr u.state) u b hmem he
  have hReach := M.reach_step u hu
  change M.Reach (((M.instr u.state).active u).next u) at hReach
  rw [←hb] at hReach
  apply (run_Q M e b.dest.val _ _).mpr
  refine ⟨b.next u,hReach,rfl,?_ ,?_⟩
  · exact (run_pat M e false b.left.after (b.next u).k).mpr (Action.before_after _ _ _ hK)
  · exact (run_pat M e true b.right.after (b.next u).l).mpr (Action.before_after _ _ _ hL)

theorem nonhalting_uniform (hn : ¬ M.Halts) (e : Val RW) : ¬ Sat R e (input M) .hub := by
  intro h
  have hg : Sat R e (guard M) .hub :=
    ⟨run_H M e,run_start M e,run_no_goal M e hn,run_ret M e⟩
  rcases h hg with ha | hp | hz
  · exact ha (run_Ax M e)
  · exact run_delta_false M e p hp
  · exact run_delta_false M e z hz
end Shape

theorem nonhalting_not_unifiable_multi (M : Machine) (hn : ¬ M.Halts) :
    ¬ Unifiable (input M) := by
  rintro ⟨s,hs⟩
  let e : Val (RunWorld M) := fun _ _ => False
  exact uniform_countermodel (runRel M) (input M) RunWorld.hub
    (fun f => nonhalting_uniform M hn f) s e (hs _ _ e _)

theorem multi_iff (M : Machine) : M.Halts ↔ Unifiable (input M) := by
  constructor
  · exact halting_unifiable_multi M
  · intro h
    apply Classical.byContradiction
    intro hn
    exact nonhalting_not_unifiable_multi M hn h
end KMargins
