import VisitedTrimFixture24
import Mathlib.Data.Fintype.Sum

namespace SharpETH.Crosswalk.Stitch
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

noncomputable section

structure Ports (P Q : PrimitiveMachine) where
  count : Nat
  first : Fin P.tapeCount ↪ Fin count
  second : Fin Q.tapeCount ↪ Fin count

abbrev States (P Q : PrimitiveMachine) := Fin P.stateCount ⊕ Fin Q.stateCount
def idx (P Q : PrimitiveMachine) := Fintype.equivFin (States P Q)

def joined (P Q : PrimitiveMachine) (I : Ports P Q) : PrimitiveMachine where
  tapeCount := I.count
  stateCount := Fintype.card (States P Q)
  inputTape := I.first P.inputTape
  start := idx P Q (.inl P.start)
  scan z := match (idx P Q).symm z with
    | .inl i => I.first (P.scan i)
    | .inr i => I.second (Q.scan i)
  transition z b := match (idx P Q).symm z with
    | .inl i =>
      match P.transition i b with
      | .inl _ => .inr (idx P Q (.inr Q.start), .write b)
      | .inr (j, a) => .inr (idx P Q (.inl j), a)
    | .inr i =>
      match Q.transition i b with
      | .inl x => .inl x
      | .inr (j, a) => .inr (idx P Q (.inr j), a)

def leftState (P Q : PrimitiveMachine) (s : Bool ⊕ Fin P.stateCount) :
    Bool ⊕ Fin (Fintype.card (States P Q)) :=
  .inr (idx P Q (s.elim (fun _ => .inr Q.start) Sum.inl))

def rightState (P Q : PrimitiveMachine) (s : Bool ⊕ Fin Q.stateCount) :
    Bool ⊕ Fin (Fintype.card (States P Q)) :=
  s.map id (fun q => idx P Q (.inr q))

def LeftView {P Q : PrimitiveMachine} (I : Ports P Q)
    (c : LocatedCfg P) (h : LocatedCfg (joined P Q I)) : Prop :=
  h.config.state = leftState P Q c.config.state ∧
  (∀ i, h.config.tapes (I.first i) = c.config.tapes i) ∧
  (∀ i, h.position (I.first i) = c.position i)

def RightView {P Q : PrimitiveMachine} (I : Ports P Q)
    (c : LocatedCfg Q) (h : LocatedCfg (joined P Q I)) : Prop :=
  h.config.state = rightState P Q c.config.state ∧
  (∀ i, h.config.tapes (I.second i) = c.config.tapes i) ∧
  (∀ i, h.position (I.second i) = c.position i)

private def effect (a : Turing.TM0.Stmt (Option Bool))
    (x : Turing.Tape (Option Bool)) : Turing.Tape (Option Bool) :=
  match a with | .move d => x.move d | .write v => x.write v

private theorem act_step {P : PrimitiveMachine} {c : LocatedCfg P}
    {i j : Fin P.stateCount} {a : Turing.TM0.Stmt (Option Bool)}
    (hs : c.config.state = .inr i)
    (ha : P.transition i (c.config.tapes (P.scan i)).head = .inr (j,a)) :
    ∃ d, locatedStep P c = some d ∧ d.config.state = .inr j ∧
      d.config.tapes = Function.update c.config.tapes (P.scan i)
        (effect a (c.config.tapes (P.scan i))) ∧
      d.position = Function.update c.position (P.scan i)
        (c.position (P.scan i) + headDisplacement a) := by
  let next : P.Cfg := ⟨.inr j, Function.update c.config.tapes (P.scan i)
    (effect a (c.config.tapes (P.scan i)))⟩
  have s : P.step c.config = some next := by
    simp only [PrimitiveMachine.step, hs, ha]
    cases a <;> rfl
  have h : locatedStep P c = some (c.monitor next) := by simp only [locatedStep, s, Option.map_some]
  refine ⟨_, h, ?_, ?_, locatedStep_position_action h hs ha⟩ <;>
    simp [LocatedCfg.monitor, hs, ha, next]

private theorem halt_step {P : PrimitiveMachine} {c : LocatedCfg P}
    {i : Fin P.stateCount} {b : Bool}
    (hs : c.config.state = .inr i)
    (ha : P.transition i (c.config.tapes (P.scan i)).head = .inl b) :
    ∃ d, locatedStep P c = some d ∧ d.config.state = .inl b ∧
      d.config.tapes = c.config.tapes ∧ d.position = c.position := by
  let next : P.Cfg := ⟨.inl b, c.config.tapes⟩
  have s : P.step c.config = some next := by simp [PrimitiveMachine.step, hs, ha, next]
  have h : locatedStep P c = some (c.monitor next) := by simp only [locatedStep, s, Option.map_some]
  refine ⟨_, h, ?_, ?_, ?_⟩ <;> simp [LocatedCfg.monitor, hs, ha, next]

private theorem update_view {α : Type} {n m : Nat} (j : Fin n ↪ Fin m)
    (x : Fin n → α) (y : Fin m → α) (rel : ∀ i, y (j i) = x i)
    (p : Fin n) (a : α) (i : Fin n) :
    Function.update y (j p) a (j i) = Function.update x p a i := by
  by_cases h : i = p
  · subst i; simp
  · have h' : j i ≠ j p := fun e => h (j.injective e)
    simp only [Function.update_of_ne h, Function.update_of_ne h', rel]

theorem lift_left_step {P Q : PrimitiveMachine} (I : Ports P Q)
    {a b : LocatedCfg P} {x : LocatedCfg (joined P Q I)} (h : LeftView I a x)
    (s : locatedStep P a = some b) :
    ∃ y, locatedStep (joined P Q I) x = some y ∧ LeftView I b y := by
  rcases h with ⟨hs, ht, hp⟩
  cases st : a.config.state with
  | inl f => simp [locatedStep, PrimitiveMachine.step, st] at s
  | inr i =>
    have xs : x.config.state = .inr (idx P Q (.inl i)) := by simp [hs, leftState, st]
    have scan : (joined P Q I).scan (idx P Q (.inl i)) = I.first (P.scan i) := by simp [joined]
    cases action : P.transition i (a.config.tapes (P.scan i)).head with
    | inl flag =>
      obtain ⟨b', sb, yb, tb, pb⟩ := halt_step st action
      have e : b' = b := Option.some.inj (sb.symm.trans s)
      subst b'
      have xt : (joined P Q I).transition (idx P Q (.inl i))
          (x.config.tapes ((joined P Q I).scan (idx P Q (.inl i)))).head =
          .inr (idx P Q (.inr Q.start), .write (x.config.tapes (I.first (P.scan i))).head) := by
        simp only [ht, joined, Equiv.symm_apply_apply, action]
      obtain ⟨y, sy, yy, ty, py⟩ := act_step xs xt
      refine ⟨y, sy, ?_, ?_, ?_⟩
      · simp [yy, leftState, yb]
      · intro j
        rw [ty, scan, effect, Turing.Tape.write_self, Function.update_eq_self, tb]
        exact ht j
      · intro j
        rw [py, scan, headDisplacement, add_zero, Function.update_eq_self, pb]
        exact hp j
    | inr pair =>
      rcases pair with ⟨j, ac⟩
      obtain ⟨b', sb, yb, tb, pb⟩ := act_step st action
      have e : b' = b := Option.some.inj (sb.symm.trans s)
      subst b'
      have xt : (joined P Q I).transition (idx P Q (.inl i))
          (x.config.tapes ((joined P Q I).scan (idx P Q (.inl i)))).head =
          .inr (idx P Q (.inl j), ac) := by
        simp only [ht, joined, Equiv.symm_apply_apply, action]
      obtain ⟨y, sy, yy, ty, py⟩ := act_step xs xt
      refine ⟨y, sy, ?_, ?_, ?_⟩
      · simp [yy, leftState, yb]
      · intro v; rw [ty, scan, ht, tb]; exact update_view I.first _ _ ht _ _ _
      · intro v; rw [py, scan, hp, pb]; exact update_view I.first _ _ hp _ _ _


theorem lift_right_step {P Q : PrimitiveMachine} (I : Ports P Q)
    {a b : LocatedCfg Q} {x : LocatedCfg (joined P Q I)} (h : RightView I a x)
    (s : locatedStep Q a = some b) :
    ∃ y, locatedStep (joined P Q I) x = some y ∧ RightView I b y := by
  rcases h with ⟨hs, ht, hp⟩
  cases st : a.config.state with
  | inl f => simp [locatedStep, PrimitiveMachine.step, st] at s
  | inr i =>
    have xs : x.config.state = .inr (idx P Q (.inr i)) := by simp [hs, rightState, st]
    have scan : (joined P Q I).scan (idx P Q (.inr i)) = I.second (Q.scan i) := by simp [joined]
    cases action : Q.transition i (a.config.tapes (Q.scan i)).head with
    | inl flag =>
      obtain ⟨b', sb, yb, tb, pb⟩ := halt_step st action
      have e : b' = b := Option.some.inj (sb.symm.trans s)
      subst b'
      have xt : (joined P Q I).transition (idx P Q (.inr i))
          (x.config.tapes ((joined P Q I).scan (idx P Q (.inr i)))).head = .inl flag := by
        simp only [ht, joined, Equiv.symm_apply_apply, action]
      obtain ⟨y, sy, yy, ty, py⟩ := halt_step xs xt
      refine ⟨y, sy, ?_, ?_, ?_⟩
      · simp [yy, rightState, yb]
      · intro j; rw [ty, tb]; exact ht j
      · intro j; rw [py, pb]; exact hp j
    | inr pair =>
      rcases pair with ⟨j, ac⟩
      obtain ⟨b', sb, yb, tb, pb⟩ := act_step st action
      have e : b' = b := Option.some.inj (sb.symm.trans s)
      subst b'
      have xt : (joined P Q I).transition (idx P Q (.inr i))
          (x.config.tapes ((joined P Q I).scan (idx P Q (.inr i)))).head =
          .inr (idx P Q (.inr j), ac) := by
        simp only [ht, joined, Equiv.symm_apply_apply, action]
      obtain ⟨y, sy, yy, ty, py⟩ := act_step xs xt
      refine ⟨y, sy, ?_, ?_, ?_⟩
      · simp [yy, rightState, yb]
      · intro v; rw [ty, scan, ht, tb]; exact update_view I.second _ _ ht _ _ _
      · intro v; rw [py, scan, hp, pb]; exact update_view I.second _ _ hp _ _ _

theorem lift_left {P Q : PrimitiveMachine} (I : Ports P Q)
    {t : Nat} {a b : LocatedCfg P} (run : Trace (locatedStep P) t a b)
    {x : LocatedCfg (joined P Q I)} (h : LeftView I a x) :
    ∃ y, Trace (locatedStep (joined P Q I)) t x y ∧ LeftView I b y := by
  induction run generalizing x with
  | refl => exact ⟨x, .refl _, h⟩
  | cons s _ ih =>
    obtain ⟨m, sm, hm⟩ := lift_left_step I h s
    obtain ⟨y, tr, hy⟩ := ih hm
    exact ⟨y, .cons sm tr, hy⟩

theorem lift_right {P Q : PrimitiveMachine} (I : Ports P Q)
    {t : Nat} {a b : LocatedCfg Q} (run : Trace (locatedStep Q) t a b)
    {x : LocatedCfg (joined P Q I)} (h : RightView I a x) :
    ∃ y, Trace (locatedStep (joined P Q I)) t x y ∧ RightView I b y := by
  induction run generalizing x with
  | refl => exact ⟨x, .refl _, h⟩
  | cons s _ ih =>
    obtain ⟨m, sm, hm⟩ := lift_right_step I h s
    obtain ⟨y, tr, hy⟩ := ih hm
    exact ⟨y, .cons sm tr, hy⟩

/-- First phase receives the original input tape and all other local tapes blank. -/
theorem initial_left {P Q : PrimitiveMachine} (I : Ports P Q) (input : List Bool) :
    LeftView I (locatedInit P input) (locatedInit (joined P Q I) input) := by
  refine ⟨rfl, ?_, fun _ => rfl⟩
  intro i
  have he : I.first i = I.first P.inputTape ↔ i = P.inputTape := I.first.injective.eq_iff
  simp only [locatedInit, PrimitiveMachine.init, joined, he]

/-- The right stage begins on the first stage's actual tapes, not on a
freshly initialized configuration. No copying or clock cost is hidden. -/
def rightEntry {P Q : PrimitiveMachine} (I : Ports P Q)
    (h : LocatedCfg (joined P Q I)) : LocatedCfg Q where
  config := ⟨.inr Q.start, fun i => h.config.tapes (I.second i)⟩
  position i := h.position (I.second i)
  lower i := h.lower (I.second i)
  upper i := h.upper (I.second i)

theorem handoff {P Q : PrimitiveMachine} (I : Ports P Q) {b : LocatedCfg P}
    {h : LocatedCfg (joined P Q I)} (hl : LeftView I b h)
    {answer : Bool} (halt : b.config.state = .inl answer) :
    RightView I (rightEntry I h) h := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
  rw [hl.1, halt]
  rfl

private theorem stays_outside {P : PrimitiveMachine} {x y : LocatedCfg P}
    {i : Fin P.stateCount} (h : x.config.state = .inr i)
    (s : locatedStep P x = some y) (j : Fin P.tapeCount) (ne : j ≠ P.scan i) :
    y.config.tapes j = x.config.tapes j ∧ y.position j = x.position j := by
  cases he : P.transition i (x.config.tapes (P.scan i)).head with
  | inl flag =>
    obtain ⟨d, sd, _, td, pd⟩ := halt_step h he
    have eq : d = y := Option.some.inj (sd.symm.trans s)
    subst d
    exact ⟨congrFun td j, congrFun pd j⟩
  | inr pair =>
    rcases pair with ⟨v, ac⟩
    obtain ⟨d, sd, _, td, pd⟩ := act_step h he
    have eq : d = y := Option.some.inj (sd.symm.trans s)
    subst d
    simp only [td, pd, Function.update_of_ne ne, and_self]

private theorem left_outside_step {P Q : PrimitiveMachine} (I : Ports P Q)
    {a b : LocatedCfg P} {x y : LocatedCfg (joined P Q I)} (h : LeftView I a x)
    (s : locatedStep P a = some b) (s' : locatedStep (joined P Q I) x = some y)
    (j : Fin I.count) (no : j ∉ Set.range I.first) :
    y.config.tapes j = x.config.tapes j ∧ y.position j = x.position j := by
  cases e : a.config.state with
  | inl f => simp [locatedStep, PrimitiveMachine.step, e] at s
  | inr i =>
    have xs : x.config.state = .inr (idx P Q (.inl i)) := by simp [h.1, leftState, e]
    apply stays_outside xs s'
    intro eq
    exact no ⟨P.scan i, by simpa [joined] using eq.symm⟩

private theorem right_outside_step {P Q : PrimitiveMachine} (I : Ports P Q)
    {a b : LocatedCfg Q} {x y : LocatedCfg (joined P Q I)} (h : RightView I a x)
    (s : locatedStep Q a = some b) (s' : locatedStep (joined P Q I) x = some y)
    (j : Fin I.count) (no : j ∉ Set.range I.second) :
    y.config.tapes j = x.config.tapes j ∧ y.position j = x.position j := by
  cases e : a.config.state with
  | inl f => simp [locatedStep, PrimitiveMachine.step, e] at s
  | inr i =>
    have xs : x.config.state = .inr (idx P Q (.inr i)) := by simp [h.1, rightState, e]
    apply stays_outside xs s'
    intro eq
    exact no ⟨Q.scan i, by simpa [joined] using eq.symm⟩

theorem lift_left_framed {P Q : PrimitiveMachine} (I : Ports P Q)
    {t : Nat} {a b : LocatedCfg P} (r : Trace (locatedStep P) t a b)
    {x : LocatedCfg (joined P Q I)} (h : LeftView I a x) :
    ∃ y, Trace (locatedStep (joined P Q I)) t x y ∧ LeftView I b y ∧
      ∀ j : Fin I.count, j ∉ Set.range I.first →
        y.config.tapes j = x.config.tapes j ∧ y.position j = x.position j := by
  induction r generalizing x with
  | refl => exact ⟨x, .refl _, h, fun _ _ => ⟨rfl,rfl⟩⟩
  | cons s _ ih =>
    obtain ⟨m, sm, hm⟩ := lift_left_step I h s
    obtain ⟨y, tr, hy, fw⟩ := ih hm
    refine ⟨y, .cons sm tr, hy, ?_⟩
    intro j hj
    obtain ⟨a₁, a₂⟩ := left_outside_step I h s sm j hj
    exact ⟨(fw j hj).1.trans a₁, (fw j hj).2.trans a₂⟩

theorem lift_right_framed {P Q : PrimitiveMachine} (I : Ports P Q)
    {t : Nat} {a b : LocatedCfg Q} (r : Trace (locatedStep Q) t a b)
    {x : LocatedCfg (joined P Q I)} (h : RightView I a x) :
    ∃ y, Trace (locatedStep (joined P Q I)) t x y ∧ RightView I b y ∧
      ∀ j : Fin I.count, j ∉ Set.range I.second →
        y.config.tapes j = x.config.tapes j ∧ y.position j = x.position j := by
  induction r generalizing x with
  | refl => exact ⟨x, .refl _, h, fun _ _ => ⟨rfl,rfl⟩⟩
  | cons s _ ih =>
    obtain ⟨m, sm, hm⟩ := lift_right_step I h s
    obtain ⟨y, tr, hy, fw⟩ := ih hm
    refine ⟨y, .cons sm tr, hy, ?_⟩
    intro j hj
    obtain ⟨a₁, a₂⟩ := right_outside_step I h s sm j hj
    exact ⟨(fw j hj).1.trans a₁, (fw j hj).2.trans a₂⟩

def Radius {M : PrimitiveMachine} (W : Nat) (c : LocatedCfg M) : Prop :=
  ∀ i, -(W : Int) ≤ c.position i ∧ c.position i ≤ (W : Int)

def PrefixRadius {M : PrimitiveMachine} (W t : Nat) (a : LocatedCfg M) : Prop :=
  ∀ u c, u ≤ t → Trace (locatedStep M) u a c → Radius W c

theorem left_prefix_radius {P Q : PrimitiveMachine} (I : Ports P Q)
    {W t : Nat} {a b : LocatedCfg P} (r : Trace (locatedStep P) t a b)
    {x : LocatedCfg (joined P Q I)} (h : LeftView I a x)
    (initial : Radius W x) (local_ : PrefixRadius W t a) :
    PrefixRadius W t x := by
  intro u c hu hc i
  obtain ⟨l, lt⟩ := trace_prefix_exists r hu
  obtain ⟨d, dt, dv, outside⟩ := lift_left_framed I lt h
  have e : d = c := trace_same_length_unique dt hc
  subst d
  by_cases hin : i ∈ Set.range I.first
  · obtain ⟨j, rfl⟩ := hin
    rw [dv.2.2]
    exact local_ u l hu lt j
  · rw [(outside i hin).2]
    exact initial i

theorem right_prefix_radius {P Q : PrimitiveMachine} (I : Ports P Q)
    {W t : Nat} {a b : LocatedCfg Q} (r : Trace (locatedStep Q) t a b)
    {x : LocatedCfg (joined P Q I)} (h : RightView I a x)
    (initial : Radius W x) (local_ : PrefixRadius W t a) :
    PrefixRadius W t x := by
  intro u c hu hc i
  obtain ⟨l, lt⟩ := trace_prefix_exists r hu
  obtain ⟨d, dt, dv, outside⟩ := lift_right_framed I lt h
  have e : d = c := trace_same_length_unique dt hc
  subst d
  by_cases hin : i ∈ Set.range I.second
  · obtain ⟨j, rfl⟩ := hin
    rw [dv.2.2]
    exact local_ u l hu lt j
  · rw [(outside i hin).2]
    exact initial i

/-- Exact clock, final tape view and every-prefix radius may be assembled for
two executions on one primitive machine. The second is run on the actual
shared tape data/positions established by the first. -/
theorem stitched_run {P Q : PrimitiveMachine} (I : Ports P Q)
    {W t u : Nat} {a b : LocatedCfg P} (r : Trace (locatedStep P) t a b)
    {x : LocatedCfg (joined P Q I)} (h : LeftView I a x)
    (initial : Radius W x) (bounds : PrefixRadius W t a)
    {ans : Bool} (halt : b.config.state = .inl ans)
    (next : ∀ y, LeftView I b y →
      (∀ j : Fin I.count, j ∉ Set.range I.first →
        y.config.tapes j = x.config.tapes j ∧ y.position j = x.position j) →
      ∃ z, Trace (locatedStep Q) u (rightEntry I y) z ∧
        PrefixRadius W u (rightEntry I y)) :
    ∃ (y f : LocatedCfg (joined P Q I)) (z : LocatedCfg Q),
      Trace (locatedStep (joined P Q I)) t x y ∧
      Trace (locatedStep (joined P Q I)) u y f ∧
      Trace (locatedStep (joined P Q I)) (t + u) x f ∧
      Trace (locatedStep Q) u (rightEntry I y) z ∧
      RightView I z f ∧ PrefixRadius W (t + u) x := by
  obtain ⟨y, yr, yv, yf⟩ := lift_left_framed I r h
  obtain ⟨z, zr, zb⟩ := next y yv yf
  have yh := handoff I yv halt
  obtain ⟨f, fr, fv⟩ := lift_right I zr yh
  have lb := left_prefix_radius I r h initial bounds
  have rb := right_prefix_radius I zr yh (lb t y le_rfl yr) zb
  exact ⟨y, f, z, yr, fr, yr.trans fr, zr, fv, trace_prefix_bound_trans yr lb rb⟩

end
end SharpETH.Crosswalk.Stitch
#print axioms SharpETH.Crosswalk.Stitch.lift_left
#print axioms SharpETH.Crosswalk.Stitch.lift_right
#print axioms SharpETH.Crosswalk.Stitch.initial_left
#print axioms SharpETH.Crosswalk.Stitch.handoff
#print axioms SharpETH.Crosswalk.Stitch.lift_left_framed
#print axioms SharpETH.Crosswalk.Stitch.lift_right_framed
#print axioms SharpETH.Crosswalk.Stitch.stitched_run
