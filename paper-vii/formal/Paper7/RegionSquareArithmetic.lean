import Paper7.CircuitFeedbackEvaluationAccumulate
import Paper7.NativeDfsRawFiles
import Paper7.NativeBinaryGeometrySplit
/-! Full ordinary-word multiplication and addition for the product of the
private counts and the sum over complete public assignments. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square.Arithmetic
open NativeDfsControl NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def bits (w n:ℕ):=BitStream.low w n []
@[simp] theorem length_bits (w n:ℕ):(bits w n).length=w:=by simp [bits,BitStream.low_length]

def operands (w x y:ℕ):=bits w x++bits w y
def len_:Term 1:=.var 0
def dst:Term 1:=len_.plus len_
def first_:Term 1:=.constant 0
def program (product:Bool):Family 1:=if product then NativeWordProduct.update len_ first_ len_ dst
    else CircuitBlocks.Feedback.Evaluation.Arithmetic.addWord len_ first_ len_ dst
def output (product:Bool):Term 1:=if product then len_ else dst
def op (product:Bool) (a b:ℕ):ℕ:=if product then a*b else a+b

theorem executed (product:Bool) (w x y:ℕ):
    let v:Fin 1→ℕ:=![w];let m:=memory (operands w x y)
    view (rows 0 m ((program product).rows v)) ((output product).eval v) w=bits w (op product x y):=by
  let v:Fin 1→ℕ:=![w];let m:=memory (operands w x y)
  obtain ⟨a,b⟩:=view_split m 0 (bits w x) (bits w y) (memory_view _)
  rw [length_bits] at a
  rw [length_bits,length_bits,Nat.zero_add] at b
  have X:CircuitBlocks.Boundary.BlockEntry.Number m 0 w x:=(low_at ..).mp a
  have Y:CircuitBlocks.Boundary.BlockEntry.Number m w w y:=(low_at ..).mp b
  cases product
  · have z:=CircuitBlocks.Feedback.Evaluation.Arithmetic.sum_word len_ first_ len_ dst v m x y
      (show 0+w≤w+w by omega) (le_refl _) X Y
    exact (low_at ..).mpr z.1
  · have z:=CircuitBlocks.Feedback.Evaluation.Arithmetic.updated_nat len_ first_ len_ dst v m x y
      (show 0+w≤w+w by omega) (le_refl _) X Y
    exact (low_at ..).mpr z.2

theorem calculated {α:Type} (src:α→Files.Word) (w x y:α→ℕ) (p:Bool)
    (left:Prints src (fun z=>bits (w z) (x z))) (right:Prints src (fun z=>bits (w z) (y z))):
    Prints src (fun z=>bits (w z) (op p (x z) (y z))):=by
  let v:=fun z=>![w z]
  have width:Prints src (fun z=>tally (w z)):=left.length_.congr (fun z=>congrArg tally (length_bits ..))
  have head:=frame src (by decide:1≤252) v (fun z=>operands (w z) (x z) (y z))
    (fun i=>by fin_cases i;exact width) (left.append right)
  obtain ⟨D,o,f,A,e,clock,run_⟩:=PermissionExposedSliceFile.ordinary (program p) (by decide:1≤252) (output p) len_
  apply head.raw clock;intro z
  exact (run_ (v z) (operands (w z) (x z) (y z))).trans (executed p ..)

end Paper7.RegionHierarchy.Square.Arithmetic
#print axioms Paper7.RegionHierarchy.Square.Arithmetic.calculated
