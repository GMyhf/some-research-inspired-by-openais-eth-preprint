import Paper7.NormalBarrierBinaryModulusRecovery
open Paper7.QuadraticVerifier Paper7.NormalBarrier.BinaryModulus Paper7.NormalBarrier.QuotientRecovery
open Paper7.NormalBarrier.QuotientRecovery.BinaryBasis
/-! Executable minimum-quotient regressions, including exhaustive agreement checks. -/
namespace Paper7.NormalBarrier.BinaryModulus.Examples
#eval (List.range 5).map (fun j =>
  let n := j+1
  let s := find n
  (n,((selected n).toList.map ZMod.val),s.calls,s.work))
def check (r : ℕ) (C : X n→Bool) :=
  let answer := uniform r C
  (answer.1.rank,(answer.1.truth.toList),answer.2,(List.ofFn (order n)).all (fun x=>outputBit answer.1 x=C x))
#eval check 1 (fun x : X 3 => decide (x 0+x 1=1))
#eval check 2 (fun x : X 3 => decide (x 0*x 1=1))
#eval check 0 (fun _ : X 3 => true)
#eval check 0 (fun _ : X 0 => false)
end Paper7.NormalBarrier.BinaryModulus.Examples
