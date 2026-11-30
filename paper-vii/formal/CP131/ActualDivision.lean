import Paper7.AlgebraPermissionMixedModels
import Mathlib.Data.List.Forall2

/-! Real division events and exact recertification for fixed full-box receiver
DAGs in §31.46. A topology is shared by its receiver columns. Constants can
depend on the entire receiver column, including its output-coordinate label. -/

namespace CP131.ActualDivision

open Paper7 Paper7.FinitePrecision Paper7.PermissionMixedModels

inductive Slots (Γ : ℕ → Type) {J : Type} (width : J → ℕ) : ℕ → Type where
  | old {w} (r : Γ w) : Slots Γ width w
  | new (j : J) : Slots Γ width (width j)

abbrev Registers (Γ : ℕ → Type) := ∀ w, Γ w → Word w

def insert {Γ : ℕ → Type} {J : Type} {width : J → ℕ} (ρ : Registers Γ)
    (result : ∀ j, Word (width j)) : Registers (Slots Γ width)
  | _, .old r => ρ _ r
  | _, .new j => result j

inductive Ordinary (Y : Type) (Γ : ℕ → Type) : ℕ → Type where
  | const (w : ℕ) (value : Y → ℤ) : Ordinary Y Γ w
  | add {w} (r t : Γ w) : Ordinary Y Γ w
  | sub {w} (r t : Γ w) : Ordinary Y Γ w
  | mul {w} (r t : Γ w) : Ordinary Y Γ w
  | inv {w} (r : Γ w) : Ordinary Y Γ w
  | project {w h} (hw : h ≤ w) (r : Γ w) : Ordinary Y Γ h

def Ordinary.eval {Y Γ w} (op : Ordinary Y Γ w) (y : Y) (ρ : Registers Γ) : Word w :=
  match op with
  | .const _ value => value y
  | .add r t => ρ _ r + ρ _ t
  | .sub r t => ρ _ r - ρ _ t
  | .mul r t => ρ _ r * ρ _ t
  | .inv r => (ρ _ r)⁻¹
  | .project hw r => narrow hw (ρ _ r)

def Ordinary.Legal {Y Γ w} (op : Ordinary Y Γ w) (ρ : Registers Γ) : Prop :=
  match op with
  | .inv r => ρ _ r * (ρ _ r)⁻¹ = 1
  | _ => True

instance {Y Γ w} (op : Ordinary Y Γ w) (ρ : Registers Γ) : Decidable (op.Legal ρ) := by
  cases op <;> unfold Ordinary.Legal <;> infer_instance

structure Division (Γ : ℕ → Type) (cap w : ℕ) where
  exponent : ℕ
  fits : exponent ≤ cap
  numerator : Γ (exponent + w)

/-- The exact operand word and result width of one occurrence. Distinct bank
members are emitted in `Fin` order, even if their data happens to coincide. -/
structure Event where
  exponent : ℕ
  width : ℕ
  numerator : Word (exponent + width)

def Event.output (e : Event) : Word e.width := publicShift e.width e.exponent e.numerator

def Event.Legal (e : Event) : Prop := 2 ^ e.exponent ∣ e.numerator.val

instance (e : Event) : Decidable e.Legal := inferInstanceAs (Decidable (2 ^ e.exponent ∣ e.numerator.val))

def Division.event {Γ a w} (d : Division Γ a w) (ρ : Registers Γ) : Event :=
  ⟨d.exponent, w, ρ _ d.numerator⟩

/-- All actual exponents remain in the ledger, including zero-width events. -/
def rawCapOf {Γ a n} {width : Fin n → ℕ} (batch : ∀ j, Division Γ a (width j)) : ℕ :=
  Finset.univ.sup (fun j => (batch j).exponent)

/-- A zero-output-width divide produces the unique zero-bit word. Discarding
its exponent for recertification ensures that a positive lower-bound witness
has a numerator of at least `exponent + 1` real bits. -/
def effective {Γ a w} (d : Division Γ a w) : ℕ := if w = 0 then 0 else d.exponent

def capOf {Γ a n} {width : Fin n → ℕ} (batch : ∀ j, Division Γ a (width j)) : ℕ :=
  Finset.univ.sup (fun j => effective (batch j))

theorem fits_actual {Γ a n} {width : Fin n → ℕ} (batch : ∀ j, Division Γ a (width j)) (j : Fin n)
    (h : 0 < width j) : (batch j).exponent ≤ capOf batch := by
  simpa only [effective, if_neg (Nat.ne_of_gt h)] using
    Finset.le_sup (f := fun t => effective (batch t)) (Finset.mem_univ j)

theorem cap_le_raw {Γ a n} {width : Fin n → ℕ} (batch : ∀ j, Division Γ a (width j)) :
    capOf batch ≤ rawCapOf batch := by
  apply Finset.sup_le
  intro j _
  by_cases hz : width j = 0
  · simp [effective, hz]
  · simpa only [effective, if_neg hz] using
      Finset.le_sup (f := fun t => (batch t).exponent) (Finset.mem_univ j)

theorem cap_le_declared {Γ a n} {width : Fin n → ℕ} (batch : ∀ j, Division Γ a (width j)) :
    capOf batch ≤ a := (cap_le_raw batch).trans (Finset.sup_le (fun j _ => (batch j).fits))

theorem cap_attained {Γ a n} {width : Fin n → ℕ} (batch : ∀ j, Division Γ a (width j))
    (pos : 0 < capOf batch) : ∃ j, (batch j).exponent = capOf batch ∧ 0 < width j := by
  have some_ : ∃ j, effective (batch j) = capOf batch := by
    by_contra! no
    have below : capOf batch ≤ capOf batch - 1 := by
      apply Finset.sup_le
      intro j _
      have h : effective (batch j) ≤ capOf batch :=
        Finset.le_sup (f := fun t => effective (batch t)) (Finset.mem_univ j)
      have hn := no j
      omega
    omega
  obtain ⟨j, eq⟩ := some_
  by_cases hz : width j = 0
  · simp [effective, hz] at eq
    omega
  · exact ⟨j, by simpa [effective, hz] using eq, Nat.pos_of_ne_zero hz⟩

/-- A fixed, unconditional register DAG with chronologically listed public
caps. A bind stores an ordinary gate exactly once. A parallel phase can be
empty. Every supplied phase is executed and appears in the time sequence. -/
inductive DAG (Y : Type) : (ℕ → Type) → List ℕ → ℕ → Type 1 where
  | ret {Γ w} (r : Γ w) : DAG Y Γ [] w
  | bind {Γ L v w} (op : Ordinary Y Γ v) (next : DAG Y (Slots Γ (fun _ : Unit => v)) L w) : DAG Y Γ L w
  | phase {Γ a L w n} (width : Fin n → ℕ) (batch : ∀ j, Division Γ a (width j))
      (next : DAG Y (Slots Γ width) L w) : DAG Y Γ (a :: L) w

/-- The unmodified schedule of maxima of all executed exponents in each phase. -/
def DAG.ledgerCaps {Y Γ L w} (P : DAG Y Γ L w) : List ℕ :=
  match P with
  | .ret _ => []
  | .bind _ k => k.ledgerCaps
  | .phase _ batch k => k.ledgerCaps ++ [rawCapOf batch]

/-- Newest-first schedule of actual positive-output-width operations. -/
def DAG.actualCaps {Y Γ L w} (P : DAG Y Γ L w) : List ℕ :=
  match P with
  | .ret _ => []
  | .bind _ k => k.actualCaps
  | .phase _ batch k => k.actualCaps ++ [capOf batch]

theorem DAG.same_phases {Y Γ L w} (P : DAG Y Γ L w) : P.actualCaps.length = L.length := by
  induction P with
  | ret => rfl
  | bind _ _ ih => exact ih
  | phase width batch k ih => simp [actualCaps, ih]

theorem DAG.lowers {Y Γ L w} (P : DAG Y Γ L w) : List.Forall₂ (· ≤ ·) P.actualCaps L.reverse := by
  induction P with
  | ret => exact .nil
  | bind _ _ ih => exact ih
  | phase width batch k ih =>
    simpa [actualCaps, List.reverse_cons] using List.rel_append ih (List.Forall₂.cons (cap_le_declared batch) .nil)

def DAG.eval {Y Γ L w} (P : DAG Y Γ L w) (y : Y) (ρ : Registers Γ) : Word w :=
  match P with
  | .ret r => ρ _ r
  | .bind op k => k.eval y (insert ρ (fun _ : Unit => op.eval y ρ))
  | .phase _ batch k => k.eval y (insert ρ (fun j => ((batch j).event ρ).output))

def DAG.trace {Y Γ L w} (P : DAG Y Γ L w) (y : Y) (ρ : Registers Γ) : List Event :=
  match P with
  | .ret _ => []
  | .bind op k => k.trace y (insert ρ (fun _ : Unit => op.eval y ρ))
  | .phase _ batch k => List.ofFn (fun j => (batch j).event ρ) ++
      k.trace y (insert ρ (fun j => ((batch j).event ρ).output))

def DAG.Safe {Y Γ L w} (P : DAG Y Γ L w) (y : Y) (ρ : Registers Γ) : Prop :=
  match P with
  | .ret _ => True
  | .bind op k => op.Legal ρ ∧ k.Safe y (insert ρ (fun _ : Unit => op.eval y ρ))
  | .phase _ batch k => (∀ j, ((batch j).event ρ).Legal) ∧
      k.Safe y (insert ρ (fun j => ((batch j).event ρ).output))

/-- Checked source execution produces both its real finite-word output and its
division ledger. One illegal operation stops the run. -/
def DAG.run {Y Γ L w} (P : DAG Y Γ L w) (y : Y) (ρ : Registers Γ) : Option (Word w × List Event) :=
  match P with
  | .ret r => some (ρ _ r, [])
  | .bind op k => if op.Legal ρ then k.run y (insert ρ (fun _ : Unit => op.eval y ρ)) else none
  | .phase _ batch k => if ∀ j, ((batch j).event ρ).Legal then
      (k.run y (insert ρ (fun j => ((batch j).event ρ).output))).map
        (fun pair => (pair.1, List.ofFn (fun j => (batch j).event ρ) ++ pair.2)) else none

theorem DAG.run_of_safe {Y Γ L w} (P : DAG Y Γ L w) (y : Y) (ρ : Registers Γ)
    (s : P.Safe y ρ) : P.run y ρ = some (P.eval y ρ, P.trace y ρ) := by
  induction P with
  | ret => rfl
  | bind op k ih => simpa [run, eval, trace, s.1] using ih _ s.2
  | phase width batch k ih => simp [run, eval, trace, s.1, ih _ s.2]

theorem DAG.trace_legal {Y Γ L w} (P : DAG Y Γ L w) (y : Y) (ρ : Registers Γ)
    (safe : P.Safe y ρ) : ∀ e ∈ P.trace y ρ, e.Legal := by
  induction P with
  | ret => simp [trace]
  | bind op k ih => exact ih _ safe.2
  | phase width batch k ih =>
    intro e mem
    rcases List.mem_append.mp mem with bank | tail
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp bank
      exact safe.1 j
    · exact ih _ safe.2 e tail

theorem DAG.attains {Y Γ L w} (P : DAG Y Γ L w) (y : Y) (ρ : Registers Γ)
    {a : ℕ} (used : a ∈ P.actualCaps) (pos : 0 < a) : ∃ e ∈ P.trace y ρ, e.exponent = a ∧ 0 < e.width := by
  induction P with
  | ret => simp [actualCaps] at used
  | bind op k ih => exact ih _ used
  | phase width batch k ih =>
    simp only [actualCaps, List.mem_append, List.mem_singleton] at used
    rcases used with tail | rfl
    · obtain ⟨e, member, eq⟩ := ih _ tail
      exact ⟨e, List.mem_append_right _ member, eq⟩
    · obtain ⟨j, hj, positive⟩ := cap_attained batch pos
      exact ⟨(batch j).event ρ, List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩), hj, positive⟩

/-- Every positive maximum of the unfiltered ledger also occurs on the same
run. This separate fact includes actually executed zero-width divisions. -/
theorem DAG.ledger_attains {Y Γ L w} (P : DAG Y Γ L w) (y : Y) (ρ : Registers Γ)
    {a : ℕ} (used : a ∈ P.ledgerCaps) (pos : 0 < a) : ∃ e ∈ P.trace y ρ, e.exponent = a := by
  induction P with
  | ret => simp [ledgerCaps] at used
  | bind op k ih => exact ih _ used
  | phase width batch k ih =>
    simp only [ledgerCaps, List.mem_append, List.mem_singleton] at used
    rcases used with tail | rfl
    · obtain ⟨e, member, eq⟩ := ih _ tail
      exact ⟨e, List.mem_append_right _ member, eq⟩
    · have att : ∃ j, (batch j).exponent = rawCapOf batch := by
        by_contra! no
        have below : rawCapOf batch ≤ rawCapOf batch - 1 := by
          apply Finset.sup_le
          intro j _
          have h : (batch j).exponent ≤ rawCapOf batch :=
            Finset.le_sup (f := fun i => (batch i).exponent) (Finset.mem_univ j)
          have ne := no j
          omega
        omega
      obtain ⟨j, hj⟩ := att
      exact ⟨(batch j).event ρ, List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩), hj⟩

abbrev Names (I : Type) := fun _ : ℕ => I

def readBox {I : Type} {side : I → ℕ} (s : Box side) : Registers (Names I) := fun _ i => (s i).val

private theorem Ordinary.stage {Y I Γ w} {side : I → ℕ} (op : Ordinary Y Γ w) (y : Y)
    (ρ : Box side → Registers Γ) (past : List ℕ)
    (known : ∀ v (r : Γ v), Staged side past v (fun s => ρ s v r)) (legal : ∀ s, op.Legal (ρ s)) :
    Staged side past w (fun s => op.eval y (ρ s)) := by
  cases op with
  | const w value => exact .constant past w (value y)
  | add r t => exact (known _ r).add (known _ t)
  | sub r t => exact (known _ r).sub (known _ t)
  | mul r t => exact (known _ r).mul (known _ t)
  | inv r => exact (known _ r).reciprocal legal
  | project hw r => exact (known _ r).project hw

/-- No `Staged` object is an input to the public entry point. The private
register invariant is initialized with original inputs. -/
private theorem DAG.stage {Y I Γ L w} {side : I → ℕ} (P : DAG Y Γ L w) (y : Y)
    (ρ : Box side → Registers Γ) (past : List ℕ)
    (known : ∀ v (r : Γ v), Staged side past v (fun s => ρ s v r)) (safe : ∀ s, P.Safe y (ρ s)) :
    Staged side (P.actualCaps ++ past) w (fun s => P.eval y (ρ s)) := by
  induction P generalizing past with
  | ret r => simpa [actualCaps, eval] using known _ r
  | bind op k ih =>
    apply ih (fun s => insert (ρ s) (fun _ : Unit => op.eval y (ρ s))) past _ (fun s => (safe s).2)
    intro v r
    cases r with
    | old t => exact known _ t
    | new j => exact op.stage y ρ past known (fun s => (safe s).1)
  | phase width batch k ih =>
    let regs (s : Box side) := insert (ρ s) (fun j => ((batch j).event (ρ s)).output)
    have next : ∀ v (r : Slots _ width v), Staged side (capOf batch :: past) v (fun s => regs s v r) := by
      intro v r
      cases r with
      | old t => exact (known _ t).carry (capOf batch)
      | new j =>
        by_cases hz : width j = 0
        · haveI : Subsingleton (Word (width j)) := by
            rw [hz]
            exact inferInstanceAs (Subsingleton (ZMod 1))
          convert Staged.constant (side := side) (capOf batch :: past) (width j) 0 using 1
        · exact (known _ (batch j).numerator).divide (fits_actual batch j (Nat.pos_of_ne_zero hz))
            (fun s => (safe s).1 j)
    simpa [actualCaps, eval, List.append_assoc, regs] using ih regs (capOf batch :: past) next (fun s => (safe s).2)

theorem DAG.recertify {Y I L w} {side : I → ℕ} (P : DAG Y (Names I) L w) (y : Y)
    (safe : ∀ s : Box side, P.Safe y (readBox s)) : Staged side P.actualCaps w (fun s => P.eval y (readBox s)) := by
  simpa using P.stage y readBox [] (fun w i => Staged.input [] w i) safe

/-- Full-box capacity derived directly from the same successful native DAG.
No caller-provided rank factorization or `Model` is used here. -/
theorem full {X Y : Type} [Fintype X] [Fintype Y] {h p : ℕ} {side : Fin h → ℕ} {L : List ℕ}
    (P : DAG Y (Names (Fin h)) L p) (msg : X → Box side) (safe : ∀ y (s : Box side), P.Safe y (readBox s)) :
    Represents (ints p) (Int.castRingHom ℚ) (fun x y => P.eval y (readBox (msg x)))
      (Fintype.card (ReceiverCells.Feature side (depthOfSchedule P.actualCaps) p)) :=
  Paper7.PermissionMixedModels.full msg (fun s y => P.eval y (readBox s)) (fun y => P.recertify y (safe y))

#print axioms cap_attained
#print axioms DAG.same_phases
#print axioms DAG.lowers
#print axioms DAG.run_of_safe
#print axioms DAG.trace_legal
#print axioms DAG.attains
#print axioms DAG.ledger_attains
#print axioms DAG.recertify
#print axioms full

end CP131.ActualDivision
