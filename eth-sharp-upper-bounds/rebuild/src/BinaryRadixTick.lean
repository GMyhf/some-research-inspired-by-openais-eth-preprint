import BinaryDivRun
import ClauseReverse

namespace SharpETH.GeneralSender.Radix
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open DivLoop

theorem low_num_reverse (xs : List Bool) : high 0 xs.reverse=num xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.reverse_cons,high,List.foldl_append,List.foldl_cons,List.foldl_nil,num] at ih ⊢
    omega

structure Digit where
  w : Nat
  d : Word (w+1)
  current : List Bool
  positive : 0<d.val
  cap : d.val≤2^w

def Digit.job (x : Digit) : Job := ⟨x.w,x.d,x.current.reverse,x.positive,x.cap⟩
def Digit.src (x : Digit) := pair (tally x.w) (pair (encode (x.w+1) x.d) x.current)
def Digit.reply (x : Digit) := x.job.out

theorem actual_digit : Computes Digit.src Digit.reply := by
  have raw := copy Digit.src
  have rev := raw.second.second.computes.then_
    (SharpETH.GeneralSender.ClauseBank.actual_reverse.reindex Digit.current)
  have setup : Computes Digit.src (fun x=>x.job.src) :=
    raw.first.computes.both (raw.second.first.computes.both rev)
  exact setup.then_ (total_division.reindex Digit.job)

theorem numerical_digit (x : Digit) :
    num x.job.done.q = num x.current / x.d.val ∧
    x.job.done.r.val = num x.current % x.d.val ∧
    x.job.done.q.length=x.current.length := by
  obtain ⟨q,r⟩ := divrem x.job
  have w := quotient_width x.job
  exact ⟨by simpa [Digit.job,low_num_reverse] using q,
    by simpa [Digit.job,low_num_reverse] using r,
    by simpa [Digit.job] using w⟩

#print axioms actual_digit
#print axioms numerical_digit
end SharpETH.GeneralSender.Radix
