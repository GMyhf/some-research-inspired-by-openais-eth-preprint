import Paper7.BlockCover
import Paper7.FinitePrecisionFeaturePass

/-! Direct-access label-bit computation for M5. Input and constant leaves
are represented by their metadata, and shared operation rows are stored
once. A predecessor mask bit is read only for an actual stored row.
The cost is the same read/write bit-entry metric as FeaturePass.Access;
locating an encoded instruction record is separately charged, as in M5. -/

namespace Paper7.BlockCover.AccessCheck

open SharedCircuit FeaturePass

variable {B R : Type} [Fintype B] [DecidableEq B]

inductive Mask (B : Type) (n : ℕ) where
  | empty
  | input (b : B)
  | ref (i : Fin n)

def Mask.value {n : ℕ} (bits : Bits B n) (b : B) : Mask B n → Bool
  | .empty => false
  | .input i => decide (b = i)
  | .ref i => bits i b

def Mask.read {n : ℕ} (bits : Bits B n) (b : B) : Mask B n → Access Bool
  | .empty => Access.pure false
  | .input i => Access.pure (decide (b = i))
  | .ref i => Access.read (bits i b)

def Mask.shift {n : ℕ} : Mask B n → Mask B (n+1)
  | .empty => .empty
  | .input i => .input i
  | .ref i => .ref i.succ

omit [Fintype B] in
theorem Mask.read_value {n : ℕ} (w : Mask B n) (bits : Bits B n) (b : B) :
    (w.read bits b).value = w.value bits b := by cases w <;> rfl

omit [Fintype B] in
theorem Mask.read_bound {n : ℕ} (w : Mask B n) (bits : Bits B n) (b : B) :
    (w.read bits b).touches ≤ 1 := by cases w <;> simp [Mask.read,Access.pure,Access.read]

omit [Fintype B] in
theorem Mask.shift_value {n : ℕ} (w : Mask B n) (bits : Bits B n) (row : B → Bool) (b : B) :
    w.shift.value (Fin.cases row bits) b = w.value bits b := by cases w <;> rfl

structure Store (B : Type) (n : ℕ) where
  rows : ℕ
  bits : Bits B rows
  wire : Fin n → Mask B rows

def Store.leaf {n : ℕ} (s : Store B n) (w : Mask B s.rows) : Store B (n+1) :=
  ⟨s.rows,s.bits,Fin.cases w s.wire⟩

def cell {n : ℕ} (s : Store B n) (product : Bool) (i j : Fin n) (b : B) : Access Bool :=
  ((s.wire i).read s.bits b).bind fun a =>
    ((s.wire j).read s.bits b).bind fun c =>
      Access.pure (if product then a || c else a && c)

def Store.binary {n : ℕ} (s : Store B n) (product : Bool) (i j : Fin n) : Access (Store B (n+1)) :=
  (Access.row 1 (cell s product i j)).bind fun row =>
    Access.pure ⟨s.rows+1,Fin.cases row s.bits,Fin.cases (.ref 0) (fun k => (s.wire k).shift)⟩

def gate {n : ℕ} (s : Store B n) : ArithGate (Vars B) R n → Access (Store B (n+1))
  | .input i => Access.pure (s.leaf (.input i.1))
  | .constant _ => Access.pure (s.leaf .empty)
  | .add i j => s.binary false i j
  | .sub i j => s.binary false i j
  | .mul i j => s.binary true i j
  | .oneMinus _ => Access.pure (s.leaf .empty)

def compute : {n : ℕ} → Program (ArithGate (Vars B) R) n → Access (Store B n)
  | _,.empty => Access.pure ⟨0,Fin.elim0,Fin.elim0⟩
  | _,.push p g => (compute p).bind fun s => gate s g

def charge {n : ℕ} : ArithGate (Vars B) R n → ℕ
  | .input _ => 0
  | .constant _ => 0
  | _ => 1

def scalarCost : {n : ℕ} → Program (ArithGate (Vars B) R) n → ℕ
  | _,.empty => 0
  | _,.push p g => scalarCost p + charge g

omit [Fintype B] in
theorem cell_bound {n : ℕ} (s : Store B n) (product : Bool) (i j : Fin n) (b : B) :
    (cell s product i j b).touches ≤ 2 := by
  have hi := Mask.read_bound (s.wire i) s.bits b
  have hj := Mask.read_bound (s.wire j) s.bits b
  change ((s.wire i).read s.bits b).touches +
    (((s.wire j).read s.bits b).touches+0) ≤ 2
  omega

theorem binary_bound {n : ℕ} (s : Store B n) (product : Bool) (i j : Fin n) :
    (s.binary product i j).touches ≤ 3 * Fintype.card B := by
  have h := Access.row_bound 1 2 (cell s product i j) (cell_bound s product i j)
  simpa [Store.binary,Access.bind,Access.pure,Nat.mul_comm] using h

theorem gate_bound {n : ℕ} (s : Store B n) (g : ArithGate (Vars B) R n) :
    (gate s g).touches ≤ 3 * Fintype.card B * charge g := by
  cases g with
  | input => exact le_rfl
  | constant => exact le_rfl
  | add i j => simpa [gate,charge] using binary_bound s false i j
  | sub i j => simpa [gate,charge] using binary_bound s false i j
  | mul i j => simpa [gate,charge] using binary_bound s true i j
  | oneMinus => exact Nat.zero_le _

theorem compute_bound {n : ℕ} (p : Program (ArithGate (Vars B) R) n) :
    (compute p).touches ≤ 3 * Fintype.card B * scalarCost p := by
  induction p with
  | empty => exact le_rfl
  | push p g ih =>
    have hg := gate_bound (compute p).value g
    change (compute p).touches + (gate (compute p).value g).touches ≤
      3 * Fintype.card B * (scalarCost p + charge g)
    rw [Nat.mul_add]
    exact Nat.add_le_add ih hg

theorem gate_correct {n : ℕ} (s : Store B n) (g : ArithGate (Vars B) R n)
    (old : Fin n → Finset B)
    (same : ∀ i b, (s.wire i).value s.bits b = decide (b ∈ old i)) :
    ∀ i b, ((gate s g).value.wire i).value (gate s g).value.bits b =
      decide (b ∈ (Fin.cases (gateLabel g old) old : Fin (n+1) → Finset B) i) := by
  intro i b
  refine Fin.cases ?_ (fun i => ?_) i
  · have same' := same
    simp only [Mask.value] at same'
    cases g <;>
      simp [gate,Store.leaf,Store.binary,Access.bind,Access.row,Access.pure,cell,
        Mask.read_value,Mask.value,gateLabel,same']
  · cases g <;>
      simp only [gate,Store.leaf,Store.binary,Access.bind,Access.row,Access.pure,
        Mask.shift_value,Fin.cases_succ]
    all_goals exact same i b

theorem compute_correct {n : ℕ} (p : Program (ArithGate (Vars B) R) n) :
    ∀ i b, ((compute p).value.wire i).value (compute p).value.bits b =
      decide (b ∈ labels p i) := by
  induction p with
  | empty => exact fun i => Fin.elim0 i
  | push p g ih => exact gate_correct (compute p).value g (labels p) ih

def output {n : ℕ} (p : Program (ArithGate (Vars B) R) n) (i : Fin n) : Access (B → Bool) :=
  (compute p).bind fun s => Access.row 1 (fun b => (s.wire i).read s.bits b)

theorem original {n : ℕ} (p : Program (ArithGate (Vars B) R) n) (i : Fin n) :
    (∀ b, (output p i).value b = decide (b ∈ labels p i)) ∧
      (output p i).touches ≤ (3 * scalarCost p + 2) * Fintype.card B := by
  constructor
  · intro b
    exact (Mask.read_value _ _ b).trans (compute_correct p i b)
  · have hp := compute_bound p
    have hr := Access.row_bound 1 1
      (fun b => ((compute p).value.wire i).read (compute p).value.bits b)
      (fun b => Mask.read_bound _ _ b)
    change (compute p).touches + _ ≤ _
    nlinarith

theorem original_sound [CommRing R] {n : ℕ}
    (p : Program (ArithGate (Vars B) R) n) (i : Fin n)
    (full : ∀ b, (output p i).value b = true) :
    Covers Finset.univ (p.formal.values MvPolynomial.X i) := by
  have all : Finset.univ ⊆ labels p i := by
    intro b _
    have h := full b
    rw [(original p i).1 b] at h
    exact of_decide_eq_true h
  exact (labels_sound p i).mono all

end Paper7.BlockCover.AccessCheck

#print axioms Paper7.BlockCover.AccessCheck.original
#print axioms Paper7.BlockCover.AccessCheck.original_sound
