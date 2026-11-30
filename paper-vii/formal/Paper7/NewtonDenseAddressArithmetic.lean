import Paper7.NewtonDenseOriginal
import Paper7.AlgebraPermissionDivisionMachine
import Paper7.NativeBinaryMultiplyPrice

/-! Bounded binary arithmetic used for the dense compiler's mixed-radix
addresses. Restoring division computes the next coordinate and remainder
together. The bound is on the actual list of one-bit Boolean rows. -/

namespace Paper7.DenseNewton.AddressArithmetic

open NativeBinary WordSimulation.MultiTape Interpreter Flat PermissionDivisionSweep

theorem comparison (w a b s : ℕ) : (compareRows w a b s).length=4*w := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih => simp [compareRows,compareColumn,ih]; omega

theorem phase (w b x q r d : ℕ) : (PermissionDivisionPhase.code_ w b x q r d).length=13*w+5 := by
  simp [PermissionDivisionPhase.code_,PermissionDivisionBits.pushRows,PermissionDivisionSelect.rows_,
    lessRows,maskRows,copyRows,map_length,comparison,sub_length]
  omega

theorem stages_cost (w b d n a : ℕ) : (stages w b d n a).length=n*(13*w+5) := by
  induction n generalizing a with
  | zero => simp [stages]
  | succ n ih => simp [stages,ih,phase,Nat.succ_mul]

theorem divide_cost (w a b d : ℕ) :
    (PermissionDivisionSweep.rows_ w a b d).length=13*w^2+7*w := by
  simp [PermissionDivisionSweep.rows_,start,zeroRows,map_length,stages_cost]
  ring

def divide (w x y : ℕ) :=
  rows 0 (memory (PermissionDivisionMachine.data_ w x y)) (PermissionDivisionSweep.rows_ w 0 w (2*w))

theorem divide_value (w x y : ℕ) (pos : 0<y) (fx : x<2^w) (fy : y<2^w) :
    view (divide w x y) (qslot w (2*w) w) w = BitStream.low w (x/y) [] ∧
      view (divide w x y) (rslot w (2*w) w) w = BitStream.low w (x%y) [] := by
  obtain ⟨ax,byv⟩ := PermissionDivisionMachine.source w x y
  exact (run_value w 0 w (2*w) x y _ pos fx fy (by omega) (by omega) ax byv).2

def divRows (w : ℕ) := PermissionDivisionSweep.rows_ w 0 w (2*w)
def mulRowsAt (w : ℕ) := mulRows w w 0 w (2*w) (acc (2*w) w w+w)
def addRowsAt (w : ℕ) := addRows w 0 w (2*w) (5*w+8) false
def subRowsAt (w : ℕ) := subRows w 0 w (2*w) (5*w+8)
def copyRowsAt (w : ℕ) := copyRows w 0 w

theorem primitive_cost (w : ℕ) :
    (divRows w).length=13*w^2+7*w ∧ (mulRowsAt w).length=w+w*(2+11*w) ∧
    (addRowsAt w).length=1+5*w ∧ (subRowsAt w).length=1+6*w ∧ (copyRowsAt w).length=w :=
  ⟨divide_cost .., mul_length .., add_length .., sub_length .., map_length ..⟩

end Paper7.DenseNewton.AddressArithmetic

#print axioms Paper7.DenseNewton.AddressArithmetic.primitive_cost
#print axioms Paper7.DenseNewton.AddressArithmetic.divide_value
