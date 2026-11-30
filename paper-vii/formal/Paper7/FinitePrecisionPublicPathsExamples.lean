import Paper7.FinitePrecisionPublicPathsScan
import Paper7.FinitePrecisionErrorBinarySemantics

/-! A middle output, a squared shared wire, two different live shift
losses on the same input, and two dead shifts on opposite sides of the
selected output. -/

namespace Paper7.NumericalPrecision.PublicPaths.Examples
open SharedCircuit BinaryTrace WordSimulation

def original : Program (Op Unit) 7 :=
  let input := Program.empty.push (Op.input ())
  let first := input.push (.shift 0 2)
  let second := first.push (.shift 1 5)
  let dead := second.push (.shift 2 17)
  let square := dead.push (.ring .mul 1 1)
  let sum := square.push (.ring .add 0 3)
  sum.push (.shift 0 90)

def out : Fin 7 := 1

def report :=
  let result := measured original out
  let need := result.bank.get
  let target := 4
  let prog := label target _ original need (width_le_peak target need)
  let input := fun _ : Unit => (160:ℤ)
  (result.bank.toList,(List.ofFn (widths prog)),result.visits,result.updates,
    original.run (Op.integer input) out,(outputWord prog input out).toNat)

#eval report
#guard report=([none,some 0,some 0,none,some 0,some 0,some 5],[0,4,4,0,4,4,9],7,6,(65:ℤ),1)

end Paper7.NumericalPrecision.PublicPaths.Examples
