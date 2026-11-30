import Paper7.DegreeThreeOddBinary
import Paper7.NativeValueSpaceRoot
import Paper7.NativeDfsUnaryRecordList

/-! A single ordinary polynomial-time machine recovers the original
binary count from the canonical binary encoding of 2C+1. The operation
uses file reversal, a one-cell deletion and significant-length
normalization; it never produces C cells. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.OddBinary
open NativeDfsControl.Files CircuitLanguages CircuitEncoding.Code NativeValueOracle
attribute [local irreducible] Prints Computes

theorem recovery:Prints (fun n:ℕ=>Fields.natField (2*n+1)) Fields.natField:=by
  let src:=fun n:ℕ=>Fields.natField (2*n+1)
  let highBits:=fun n:ℕ=>field (halfWidth n) n
  have digits:Prints src (fun n=>field (width n) (2*n+1)):=
    unaryTail width (fun n=>field (width n) (2*n+1))
  have rev_:Prints src (fun n=>true::(highBits n).reverse):=by
    apply (digits.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex
      (fun n=>field (width n) (2*n+1)))).congr
    intro n
    change (field (width n) (2*n+1)).reverse=true::(highBits n).reverse
    rw [bits,List.reverse_append,List.reverse_singleton]
    rfl
  have cut:=rev_.then_ (dropOne (fun _:ℕ=>true) (fun n=>(highBits n).reverse))
  have old:Prints src highBits:=by
    apply (cut.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex
      (fun n=>(highBits n).reverse))).congr
    intro n;exact List.reverse_reverse (highBits n)
  have pad:Prints src (fun n=>field (width n) n):=
    (old.tag false).congr padded
  exact pad.then_ (SpaceCount.canonical width id width_pos fits)

end Paper7.DegreeThreeHamiltonian.OddBinary
#print axioms Paper7.DegreeThreeHamiltonian.OddBinary.recovery
