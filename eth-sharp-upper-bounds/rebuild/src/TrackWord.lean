import TrackGenerator
import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.NativeBinaryMultiplyTemplate
import Paper7.NativeDfsFileArguments

/-! Fixed ordinary p-bit residue routines for tracked coefficients. Every input
coefficient is a native encoded word; only p and tape-address bounds are unary. -/
namespace SharpETH.Compact.ActualTrack
open Paper7
open NativeDfsControl.Files
open NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

abbrev W := List Bool
structure Job where
  p : Nat
  x : Coeff p
  y : Coeff p

def Job.src (j : Job) : W := pair (tally j.p) (encode j.p j.x ++ encode j.p j.y)
def Job.pay (j : Job) : W := encode j.p j.x ++ encode j.p j.y
def Job.out (times : Bool) (j : Job) : W :=
  encode j.p (if times then j.x*j.y else j.x+j.y)

private theorem operands (j : Job) :
    view (memory j.pay) 0 j.p = BitStream.low j.p j.x.val [] ∧
    view (memory j.pay) j.p j.p = BitStream.low j.p j.y.val [] := by
  have h := view_split _ 0 (encode j.p j.x) (encode j.p j.y) (memory_view j.pay)
  rw [encode_length,encode_length,Nat.zero_add] at h
  exact h

def w : Term 1 := .var 0
def two : Term 1 := w.plus w
def three : Term 1 := two.plus w
def outTerm := accTerm two w w
def dest (times : Bool) := if times then outTerm else two
def kernel (times : Bool) : Family 1 :=
  if times then mulTemplate w w (.constant 0) w two (outTerm.plus w)
  else addTemplate w (.constant 0) w two three false

theorem sweep (times : Bool) (j : Job) :
    view (rows 0 (memory j.pay) ((kernel times).rows (fun _=>j.p)))
      ((dest times).eval (fun _=>j.p)) j.p = j.out times := by
  obtain ⟨hx,hy⟩ := operands j
  cases times with
  | false =>
    rw [kernel,if_neg (by decide : false ≠ true),add_template]
    change view (rows 0 (memory j.pay) (addRows j.p 0 j.p (j.p+j.p) (j.p+j.p+j.p) false))
      (j.p+j.p) j.p = encode j.p (j.x+j.y)
    rw [add_value _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) hx hy,encode_add]
    rfl
  | true =>
    rw [kernel,if_pos rfl,mul_template]
    rw [show (dest true).eval (fun _=>j.p) = acc (j.p+j.p) j.p j.p by
      exact acc_term two w w (fun _=>j.p)]
    rw [show (outTerm.plus w).eval (fun _=>j.p) = acc (j.p+j.p) j.p j.p+j.p by
      change outTerm.eval (fun _=>j.p) + j.p = _
      exact congrArg (·+j.p) (acc_term two w w (fun _=>j.p))]
    change view (rows 0 (memory j.pay) (mulRows j.p j.p 0 j.p (j.p+j.p)
      (acc (j.p+j.p) j.p j.p+j.p))) (acc (j.p+j.p) j.p j.p) j.p = encode j.p (j.x*j.y)
    rw [mul_value _ _ _ _ _ _ _ _ _ (by omega) (by omega) le_rfl j.y.val_lt hx hy,encode_mul]

theorem prints_word_op (times : Bool) : Prints Job.src (Job.out times) := by
  obtain ⟨D,o,f,A,e,clk,result⟩ :=
    PermissionExposedSliceFile.ordinary (kernel times) (by decide:1≤252) (dest times) w
  let dims := fun j : Job => (fun _ : Fin 1 => j.p)
  have ticks (i : Fin 1) : Prints Job.src (fun j => tally (dims j i)) := (copy Job.src).first
  have data : Prints Job.src Job.pay := (copy Job.src).second
  have request := frame Job.src (by decide:1≤252) dims Job.pay ticks data
  apply request.raw clk
  intro j
  exact (result _ _).trans (sweep times j)

#print axioms sweep
#print axioms prints_word_op
end SharpETH.Compact.ActualTrack
