import Paper7.AlgebraPermissionDivisionMachine
import Paper7.NativeBinaryMultiplyPrice
import Paper7.NativeBinaryWords
import Paper7.NormalBarrierSparseWalshCIWidths

/-! Count the actual addressed Boolean instructions implementing the
integer ALU used by the packed-word realization. Long division
returns its true quotient and remainder from the same output memory. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitRows
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat

theorem compare_length (w a b s : ℕ) : (compareRows w a b s).length=4*w := by
  induction w generalizing a b with
  | zero=>rfl
  | succ w ih=>simp [compareRows,compareColumn,ih,Nat.mul_succ]

theorem phase_length (w b x q r d : ℕ) : (PermissionDivisionPhase.code_ w b x q r d).length=13*w+5 := by
  simp [PermissionDivisionPhase.code_,PermissionDivisionBits.pushRows,PermissionDivisionSelect.rows_,
    copyRows,lessRows,maskRows,map_length,compare_length,sub_length]
  omega

theorem stages_length (w b d n a : ℕ) : (PermissionDivisionSweep.stages w b d n a).length=n*(13*w+5) := by
  induction n generalizing a with
  | zero=>simp [PermissionDivisionSweep.stages]
  | succ n ih=>simp only [PermissionDivisionSweep.stages,List.length_append,ih,phase_length,Nat.add_mul,Nat.one_mul]

theorem divide_length (w a b d : ℕ) :
    (PermissionDivisionSweep.rows_ w a b d).length=2*w+w*(13*w+5) := by
  simp only [PermissionDivisionSweep.rows_,PermissionDivisionSweep.start,List.length_append,zeroRows,map_length,stages_length]
  omega

inductive Op where | add | sub | mul | lt | divrem | copy

def dest (w : ℕ) := 2*w
def carry (w : ℕ) := acc (dest w) w w+4*w+10

def code (op : Op) (w : ℕ) : List Row :=
  match op with
  | .add=>addRows w 0 w (dest w) (carry w) false
  | .sub=>subRows w 0 w (dest w) (carry w)
  | .mul=>mulRows w w 0 w (dest w) (carry w)
  | .lt=>lessRows w 0 w (dest w)
  | .divrem=>PermissionDivisionSweep.rows_ w 0 w (dest w)
  | .copy=>copyRows w 0 (dest w)

theorem fee (op : Op) (w : ℕ) : (code op w).length≤20*(w+1)^2 := by
  cases op <;> simp only [code,add_length,sub_length,mul_length,lessRows,List.length_cons,compare_length,divide_length,copyRows,map_length] <;> nlinarith only [Nat.zero_le (w*w),Nat.zero_le w]

theorem add_value (w : ℕ) (m : ℤ→Bool) (x y : Word w)
    (sx : view m 0 w=encode w x) (sy : view m w w=encode w y) :
    view (rows 0 m (code .add w)) (dest w) w=encode w (x+y) :=
  word_add _ _ _ _ _ m x y (by dsimp [dest];omega) (by dsimp [dest];omega)
    (by dsimp [carry,acc,dest];omega) sx sy

theorem sub_value (w : ℕ) (m : ℤ→Bool) (x y : Word w)
    (sx : view m 0 w=encode w x) (sy : view m w w=encode w y) :
    view (rows 0 m (code .sub w)) (dest w+w) w=encode w (x-y) :=
  word_sub _ _ _ _ _ m x y (by dsimp [dest];omega) (by dsimp [dest];omega)
    (by dsimp [carry,acc,dest];omega) sx sy

theorem mul_value (w : ℕ) (m : ℤ→Bool) (x y : Word w)
    (sx : view m 0 w=encode w x) (sy : view m w w=encode w y) :
    view (rows 0 m (code .mul w)) (acc (dest w) w w) w=encode w (x*y) :=
  word_mul _ _ _ _ _ m x y (by dsimp [dest];omega) (by dsimp [dest];omega)
    (by dsimp [carry];omega) sx sy

theorem division (w x y : ℕ) (yp : 0<y) (xf : x<2^w) (yf : y<2^w) (m : ℤ→Bool)
    (sx : view m 0 w=BitStream.low w x []) (sy : view m w w=BitStream.low w y []) :
    let load:=rows 0 m (code .divrem w)
    view load (PermissionDivisionSweep.qslot w (dest w) w) w=BitStream.low w (x/y) [] ∧
    view load (PermissionDivisionSweep.rslot w (dest w) w) w=BitStream.low w (x%y) [] :=
  (PermissionDivisionSweep.run_value w 0 w (dest w) x y m yp xf yf
    (by dsimp [dest];omega) (by dsimp [dest];omega) sx sy).2

end Paper7.NormalBarrier.SparseWalshCI.BitRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitRows.fee
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitRows.division
