import TrackDigit
import TrackSum

namespace SharpETH.Compact.ActualTrack
open Paper7 Polynomial NativeBinary
open NativeDfsControl.Files PermissionCoordinateInput
open scoped Polynomial BigOperators

theorem partial_sum {p : Nat} (x : Nat → Coeff p) (n : Nat) :
    partialAcc x n = ∑ i ∈ Finset.range n, x i := by
  induction n with
  | zero => simp [partialAcc]
  | succ n ih => rw [partialAcc,ih,Finset.sum_range_succ]

structure CoeffStep where
  p : Nat
  d : Nat
  y : Nat
  j : Nat
  q : Nat

noncomputable def CoeffStep.poly (s : CoeffStep) : (Coeff s.p)[X] :=
  TrackGenerator.divided ((MainParity.printed s.d).map (Int.castRingHom (Coeff s.p))) s.j

def CoeffStep.heightOK (s : CoeffStep) := (TrackGenerator.rotated s.poly).natDegree < s.q

noncomputable def CoeffStep.shift (s : CoeffStep) (k : Nat) : Coeff s.p := s.poly.coeff (k+1)
noncomputable def CoeffStep.sumJob (s : CoeffStep) : SumJob := ⟨s.p,s.q,s.shift⟩
def CoeffStep.yval (s : CoeffStep) : Coeff s.p := s.y
def CoeffStep.powNow (s : CoeffStep) : Coeff s.p := (s.yval*(s.yval-1))^s.j
noncomputable def CoeffStep.file (s : CoeffStep) : W :=
  pair (tally s.p) (pair (encode s.p (s.poly.coeff 0)) (pair (encode s.p s.yval)
    (pair (encode s.p s.powNow) (pair (tally s.q) s.sumJob.data))))

theorem coeff_exact (s : CoeffStep) (h : s.heightOK) :
    (s.poly.coeff 0+s.yval*partialAcc s.shift s.q)*s.powNow =
      TrackedTable.rowCoeff s.p s.d s.y s.j := by
  rw [TrackGenerator.modular_producer]
  change _ = (s.poly.eval 0+s.yval*(TrackGenerator.rotated s.poly).eval 1)*s.powNow
  rw [← coeff_zero_eq_eval_zero,partial_sum,eval_eq_sum_range' h]
  simp only [one_pow,mul_one,CoeffStep.shift,TrackGenerator.rotated_coeff]

/-- Actual bounded arithmetic at one recurrence stage. This takes genuine packed
stage words a and h^j as input; neither is yet an output of the bank producer. -/
theorem prints_track_coeff_stage :
    Prints (fun s : {t : CoeffStep // t.heightOK} => s.val.file)
      (fun s=> encode s.val.p (TrackedTable.rowCoeff s.val.p s.val.d s.val.y s.val.j)) := by
  let A := {t : CoeffStep // t.heightOK}
  let src := fun s : A => s.val.file
  let q := copy src
  have P : Prints src (fun s => tally s.val.p) := q.first
  have sumInput : Prints src (fun s => s.val.sumJob.file) := P.both q.second.second.second.second
  have b := sumInput.then_ (prints_sum.reindex (fun s : A => s.val.sumJob))
  have input := P.both (q.second.first.both
    (b.both (q.second.second.first.both q.second.second.second.first)))
  let f : A → Digit := fun s => ⟨s.val.p,s.val.poly.coeff 0,partialAcc s.val.shift s.val.q,
    s.val.yval,s.val.powNow⟩
  apply (input.then_ (prints_digit.reindex f)).congr
  intro s
  exact congrArg (encode s.val.p) (coeff_exact s.val s.property)

#print axioms coeff_exact
#print axioms prints_track_coeff_stage
end SharpETH.Compact.ActualTrack
