import Paper7.FinitePrecisionSchedule

/-! The verifier runs the given gate list on its actual input and records the
first failed partial operation. Ordinary classification of a promised box
does not enumerate that box. -/
namespace Paper7.NativeRecognition
variable {Op S : Type}

inductive Checked (S : Type)
  | live (state : S)
  | failed (first : ℕ)
deriving DecidableEq

def advance (step : Op→S→Option S) (op : Option Op) (j : ℕ) : Checked S→Checked S
  | .failed i=>.failed i
  | .live s=>match op with
    | none=>.live s
    | some g=>match step g s with
      | none=>.failed j
      | some t=>.live t

def scan (step : Op→S→Option S) (ops : List Op) (initial : S) : ℕ→Checked S
  | 0=>.live initial
  | j+1=>advance step ops[j]? j (scan step ops initial j)

def First (step : Op→S→Option S) (ops : List Op) (initial : S) (j : ℕ) : Prop :=
  ∃s g,scan step ops initial j=.live s ∧ ops[j]?=some g ∧ step g s=none

theorem failure_step (step : Op→S→Option S) (ops : List Op) (initial : S) (j i : ℕ) :
    scan step ops initial (j+1)=.failed i ↔
    scan step ops initial j=.failed i ∨ (j=i ∧ First step ops initial j) := by
  cases hs : scan step ops initial j with
  | failed k=>simp [scan,hs,advance,First]
  | live s=>
    cases op : ops[j]? with
    | none=>simp [scan,hs,advance,op,First]
    | some g=>
      cases h : step g s with
      | none=>simp [scan,hs,advance,op,h,First]
      | some t=>simp [scan,hs,advance,op,h,First]

theorem first_exact (step : Op→S→Option S) (ops : List Op) (initial : S) (k i : ℕ) :
    scan step ops initial k=.failed i ↔ i<k ∧ First step ops initial i := by
  induction k with
  | zero=>simp [scan]
  | succ j ih=>
    rw [failure_step,ih]
    constructor
    · intro old
      rcases old with ⟨lt,h⟩|⟨rfl,h⟩ <;> exact ⟨by omega,h⟩
    · rintro ⟨lt,h⟩
      by_cases e : i=j
      · subst i;exact Or.inr ⟨rfl,h⟩
      · exact Or.inl ⟨by omega,h⟩

theorem first_unique (step : Op→S→Option S) (ops : List Op) (initial : S)
    (i j : ℕ) (a : First step ops initial i) (b : First step ops initial j) : i=j := by
  have before {k : ℕ} (which : First step ops initial k) : k<ops.length := by
    obtain ⟨s,g,_,seen,_⟩ := which
    by_contra! big
    simp [List.getElem?_eq_none big] at seen
  have pi := (first_exact step ops initial ops.length i).mpr ⟨before a,a⟩
  have pj := (first_exact step ops initial ops.length j).mpr ⟨before b,b⟩
  exact Checked.failed.inj (pi.symm.trans pj)

def failed : Checked S→Bool
  | .live _=>false
  | .failed _=>true

theorem failed_iff (step : Op→S→Option S) (ops : List Op) (s : S) :
    failed (scan step ops s ops.length)=true ↔ ∃i,i<ops.length ∧ First step ops s i := by
  constructor
  · intro h
    cases e : scan step ops s ops.length with
    | live t=>simp [e,failed] at h
    | failed i=>exact ⟨i,(first_exact ..).mp e⟩
  · rintro ⟨i,lt,h⟩
    rw [(first_exact ..).mpr ⟨lt,h⟩];rfl

def onBox {X : Type} (step : Op→S→Option S) (ops : List Op) (start : X→S) (domain : X→Bool) : Prop :=
  ∀x,domain x=true → failed (scan step ops (start x) ops.length)=false

theorem box_counterexample {X : Type} (step : Op→S→Option S) (ops : List Op) (start : X→S) (domain : X→Bool) :
    ¬onBox step ops start domain ↔ ∃x i,domain x=true ∧ i<ops.length ∧ First step ops (start x) i := by
  classical
  simp only [onBox,_root_.not_imp,not_forall,Bool.not_eq_false,failed_iff]
  aesop

theorem runtime_divide (z : ℕ) (a : ℕ) : 2^a∣z ↔ ∀j<a,z.testBit j=false := by
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro e j lt
    have takebit := congrArg (fun t => Nat.testBit t j) e
    simpa [Nat.testBit_mod_two_pow,lt] using takebit
  · intro bits
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i<a
    · simp [Nat.testBit_mod_two_pow,h,bits i h]
    · simp [Nat.testBit_mod_two_pow,h]

end Paper7.NativeRecognition
