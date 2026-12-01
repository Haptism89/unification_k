module

public import KMargins.Negative

/-! Ground role tags and the effective four-modal to monomodal compiler.
The interpreted model can use the entire target world type: each role
relation is restricted to main destinations (not necessarily main sources).
Truth at a main point is therefore unchanged by restricting both endpoints
and passing to the subtype of main worlds; this avoids subtype transports. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins
open Formula

abbrev Mono := Formula Unit Bool

def roleIndex : Role → Nat
  | .g => 1 | .c => 2 | .a => 3 | .s => 4

theorem roleIndex_pos (r : Role) : 0 < roleIndex r := by cases r <;> decide
theorem roleIndex_lt (r : Role) : roleIndex r < 5 := by cases r <;> decide
theorem roleIndex_inj (r t : Role) (h : roleIndex r = roleIndex t) : r=t := by
  cases r <;> cases t <;> simp_all [roleIndex]

def tag (i : Nat) : Mono := .conj (iterDia () 6) (dia () (exactHeight () i))

def Tag {W : Type} (R : W → W → Prop) (i : Nat) (x : W) : Prop :=
  Path R 6 x ∧ ∃ y, R x y ∧ Peak R y i

theorem sat_tag {W : Type} (R : Unit → W → W → Prop) (e : Val W) (i : Nat) (x : W) :
    Sat R e (tag i) x ↔ Tag (R ()) i x := by
  simp only [tag, Tag, Sat, sat_iterDia, sat_dia, sat_exactHeight]

theorem ground_tag (i : Nat) : Ground (tag i) :=
  ⟨ground_iterDia () 6,ground_exactHeight () i⟩

def translate : F → Mono
  | .bot => .bot
  | .atom b => .atom b
  | .neg A => .neg (translate A)
  | .conj A B => .conj (translate A) (translate B)
  | .disj A B => .disj (translate A) (translate B)
  | .impl A B => .impl (translate A) (translate B)
  | .box r A => .box () (.impl (tag (roleIndex r)) (.box () (.impl (tag 0) (translate A))))

def compile (A : F) : Mono := .impl (tag 0) (translate A)

def interpret {W : Type} (R : W → W → Prop) (r : Role) (x y : W) : Prop :=
  ∃ v, R x v ∧ Tag R (roleIndex r) v ∧ R v y ∧ Tag R 0 y

theorem translate_truth {W : Type} (R : Unit → W → W → Prop) (e : Val W)
    (A : F) (x : W) : Sat R e (translate A) x ↔ Sat (interpret (R ())) e A x := by
  induction A generalizing x with
  | bot => rfl
  | atom b => rfl
  | neg A ih => simp only [translate,Sat,ih]
  | conj A B ihA ihB => simp only [translate,Sat,ihA,ihB]
  | disj A B ihA ihB => simp only [translate,Sat,ihA,ihB]
  | impl A B ihA ihB => simp only [translate,Sat,ihA,ihB]
  | box r A ih =>
    change (∀ v, R () x v → Sat R e (tag (roleIndex r)) v →
      ∀ y, R () v y → Sat R e (tag 0) y → Sat R e (translate A) y) ↔
      ∀ y, interpret (R ()) r x y → Sat (interpret (R ())) e A y
    constructor
    · intro h y hy
      obtain ⟨v,hv,ht,hy,h0⟩ := hy
      exact (ih y).mp (h v hv ((sat_tag R e _ v).mpr ht) y hy ((sat_tag R e 0 y).mpr h0))
    · intro h v hv ht y hy h0
      exact (ih y).mpr (h y ⟨v,hv,(sat_tag R e _ v).mp ht,hy,(sat_tag R e 0 y).mp h0⟩)

theorem ground_translate (A : F) (h : Ground A) : Ground (translate A) := by
  induction A with
  | bot => exact True.intro
  | atom b => exact False.elim h
  | neg A ih => exact ih h
  | conj A B ihA ihB => exact ⟨ihA h.1,ihB h.2⟩
  | disj A B ihA ihB => exact ⟨ihA h.1,ihB h.2⟩
  | impl A B ihA ihB => exact ⟨ihA h.1,ihB h.2⟩
  | box r A ih => exact ⟨ground_tag _,ground_tag 0,ih h⟩

theorem translate_subst (s : Bool → F) (A : F) :
    subst (fun b => translate (s b)) (translate A) = translate (subst s A) := by
  have ht (i : Nat) : subst (fun b => translate (s b)) (tag i) = tag i :=
    subst_ground _ _ (ground_tag i)
  induction A with
  | bot => rfl
  | atom b => rfl
  | neg A ih => simp only [translate,subst,ih]
  | conj A B ihA ihB => simp only [translate,subst,ihA,ihB]
  | disj A B ihA ihB => simp only [translate,subst,ihA,ihB]
  | impl A B ihA ihB => simp only [translate,subst,ihA,ihB]
  | box r A ih => simp only [translate,subst,ht,ih]

theorem compile_valid (A : F) (s : Bool → F) (h : Valid (subst s A)) :
    Valid (subst (fun b => translate (s b)) (compile A)) := by
  intro W R e x
  change Sat R e (.impl (subst (fun b => translate (s b)) (tag 0))
    (subst (fun b => translate (s b)) (translate A))) x
  rw [subst_ground _ _ (ground_tag 0),translate_subst]
  intro _
  exact (translate_truth R e (subst s A) x).mpr (h W (interpret (R ())) e x)

inductive Encoded (W : Type) where
  | main (x : W)
  | edge (r : Role) (x y : W)
  | mark (n : Fin 6)

/-- Even triples that are not source edges may have isolated tagged edge
vertices. Only actual edges receive links to and from main points. -/
def encRel {W : Type} (R : Rel W) : Encoded W → Encoded W → Prop
  | .main x, .edge r a b => x=a ∧ R r a b
  | .edge r a b, .main y => b=y ∧ R r a b
  | .main _, .mark n => n.val=5 ∨ n.val=0
  | .edge r _ _, .mark n => n.val=5 ∨ n.val=roleIndex r
  | .mark n, .mark k => n.val=k.val+1
  | _, _ => False

section EncodedFrame
variable {W : Type} (R : Rel W)

theorem mark_path (n : Nat) (j : Fin 6) : Path (encRel R) n (.mark j) ↔ n ≤ j.val := by
  induction n generalizing j with
  | zero => simp [Path]
  | succ n ih =>
    change (∃ y, encRel R (.mark j) y ∧ Path (encRel R) n y) ↔ n+1 ≤ j.val
    constructor
    · rintro ⟨y,hy,hp⟩
      cases y with
      | main x => exact False.elim hy
      | edge r x z => exact False.elim hy
      | mark k =>
        change j.val=k.val+1 at hy
        have hk := (ih k).mp hp
        omega
    · intro h
      let k : Fin 6 := ⟨j.val-1,by have := j.isLt; omega⟩
      refine ⟨.mark k,?_ ,(ih k).mpr ?_⟩
      · change j.val=k.val+1
        dsimp [k]
        omega
      · change n ≤ j.val-1
        omega

theorem mark_peak (j : Fin 6) : Peak (encRel R) (.mark j) j.val :=
  ⟨(mark_path R _ j).mpr (Nat.le_refl _),fun k hk => (mark_path R k j).mp hk⟩

theorem main_long (x : W) : Path (encRel R) 6 (.main x) :=
  ⟨.mark ⟨5,by decide⟩,Or.inl rfl,(mark_path R 5 ⟨5,by decide⟩).mpr (by decide)⟩

theorem edge_long (r : Role) (x y : W) : Path (encRel R) 6 (.edge r x y) :=
  ⟨.mark ⟨5,by decide⟩,Or.inl rfl,(mark_path R 5 ⟨5,by decide⟩).mpr (by decide)⟩

theorem short_is_mark (i : Nat) (hi : i < 5) (v : Encoded W)
    (hp : Peak (encRel R) v i) : ∃ j : Fin 6, v = .mark j ∧ j.val=i := by
  cases v with
  | main x =>
    have h := hp.2 6 (main_long R x)
    omega
  | edge r x y =>
    have h := hp.2 6 (edge_long R r x y)
    omega
  | mark j => exact ⟨j,rfl,peak_unique (encRel R) _ (mark_peak R j) hp⟩

theorem tag_main (i : Nat) (hi : i < 5) (x : W) : Tag (encRel R) i (.main x) ↔ i=0 := by
  constructor
  · rintro ⟨_,v,hv,hp⟩
    obtain ⟨j,rfl,hj⟩ := short_is_mark R i hi v hp
    change j.val=5 ∨ j.val=0 at hv
    rcases hv with h | h <;> omega
  · intro h
    subst i
    refine ⟨main_long R x,.mark ⟨0,by decide⟩,Or.inr rfl,?_⟩
    exact mark_peak R ⟨0,by decide⟩

theorem tag_edge (i : Nat) (hi : i < 5) (r : Role) (x y : W) :
    Tag (encRel R) i (.edge r x y) ↔ i=roleIndex r := by
  constructor
  · rintro ⟨_,v,hv,hp⟩
    obtain ⟨j,rfl,hj⟩ := short_is_mark R i hi v hp
    change j.val=5 ∨ j.val=roleIndex r at hv
    rcases hv with h | h <;> omega
  · intro h
    subst i
    let j : Fin 6 := ⟨roleIndex r,by have := roleIndex_lt r; omega⟩
    exact ⟨edge_long R r x y,.mark j,Or.inr rfl,mark_peak R j⟩

theorem tag_not_mark (i : Nat) (j : Fin 6) : ¬ Tag (encRel R) i (.mark j) := by
  intro h
  have hh := (mark_path R 6 j).mp h.1
  have hj := j.isLt
  omega

theorem tagged_main (y : Encoded W) (h : Tag (encRel R) 0 y) : ∃ x, y=.main x := by
  cases y with
  | main x => exact ⟨x,rfl⟩
  | edge r a b =>
    have he := (tag_edge R 0 (by decide) r a b).mp h
    have hp := roleIndex_pos r
    omega
  | mark n => exact False.elim (tag_not_mark R 0 n h)

theorem tagged_role (r : Role) (v : Encoded W) (h : Tag (encRel R) (roleIndex r) v) :
    ∃ a b, v=.edge r a b := by
  cases v with
  | main x =>
    have he := (tag_main R (roleIndex r) (roleIndex_lt r) x).mp h
    have hp := roleIndex_pos r
    omega
  | edge t a b =>
    have he := (tag_edge R (roleIndex r) (roleIndex_lt r) t a b).mp h
    have ht := roleIndex_inj r t he
    subst t
    exact ⟨a,b,rfl⟩
  | mark n => exact False.elim (tag_not_mark R _ n h)

theorem enc_exact (r : Role) (x : W) (y : Encoded W) :
    interpret (encRel R) r (.main x) y ↔ ∃ z, y=.main z ∧ R r x z := by
  constructor
  · rintro ⟨v,hv,ht,hy,h0⟩
    obtain ⟨a,b,rfl⟩ := tagged_role R r v ht
    obtain ⟨z,rfl⟩ := tagged_main R y h0
    change x=a ∧ R r a b at hv
    change b=z ∧ R r a b at hy
    obtain ⟨hxa,hr⟩ := hv
    obtain ⟨hbz,_⟩ := hy
    refine ⟨z,rfl,?_⟩
    rw [hxa,←hbz]
    exact hr
  · rintro ⟨z,rfl,h⟩
    exact ⟨.edge r x z,⟨rfl,h⟩,(tag_edge R _ (roleIndex_lt r) r x z).mpr rfl,
      ⟨rfl,h⟩,(tag_main R 0 (by decide) z).mpr rfl⟩

theorem enc_truth (e : Val (Encoded W)) (A : F) (x : W) :
    Sat (interpret (encRel R)) e A (.main x) ↔ Sat R (fun b y => e b (.main y)) A x := by
  induction A generalizing x with
  | bot => rfl
  | atom b => rfl
  | neg A ih => simp only [Sat,ih]
  | conj A B ihA ihB => simp only [Sat,ihA,ihB]
  | disj A B ihA ihB => simp only [Sat,ihA,ihB]
  | impl A B ihA ihB => simp only [Sat,ihA,ihB]
  | box r A ih =>
    change (∀ y, interpret (encRel R) r (.main x) y → Sat (interpret (encRel R)) e A y) ↔
      ∀ y, R r x y → Sat R (fun b y => e b (.main y)) A y
    constructor
    · intro h y hy
      exact (ih y).mp (h (.main y) ((enc_exact R r x _).mpr ⟨y,rfl,hy⟩))
    · intro h y hy
      obtain ⟨z,rfl,hz⟩ := (enc_exact R r x y).mp hy
      exact (ih z).mpr (h z hz)
end EncodedFrame

theorem compile_uniform {W : Type} (R : Rel W) (A : F) (x : W)
    (h : ∀ e : Val W, ¬ Sat R e A x) (e : Val (Encoded W)) :
    ¬ Sat (fun _ : Unit => encRel R) e (compile A) (.main x) := by
  intro hs
  have ht : Sat (fun _ : Unit => encRel R) e (tag 0) (.main x) :=
    (sat_tag _ e 0 _).mpr ((tag_main R 0 (by decide) x).mpr rfl)
  have hTr : Sat (fun _ : Unit => encRel R) e (translate A) (.main x) := hs ht
  have hI := (translate_truth (fun _ : Unit => encRel R) e A (.main x)).mp hTr
  exact h _ ((enc_truth R e A x).mp hI)
end KMargins
