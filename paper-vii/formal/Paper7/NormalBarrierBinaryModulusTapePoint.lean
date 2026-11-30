import Paper7.NormalBarrierBinaryModulusTapeTrace
import Paper7.NormalBarrierBinaryModulusProbe

/-! Original membership-query vectors are assembled coordinate by
coordinate from the serial field arithmetic. -/

namespace Paper7.NormalBarrier.BinaryModulus.RawTape
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis
open RankReduction.Tape (bit)
open scoped BigOperators

def physicalPoint (m b a : List Bool) (d w : ℕ) : Vector (Bool × ℕ) w :=
  Vector.ofFn (fun i : Fin w => physicalBit m b a d i.val)

theorem physicalPoint_exact (m : Row (d+1)) (b a : X (d+1)) (w : ℕ) :
    let t := physicalPoint (bits m) (bits (packed b)) (bits (packed a)) d w
    (∀i : Fin w,(t[i.val]'i.isLt).1=bit (pointValue m b a w i)) ∧
    ((∑i : Fin w,(t[i.val]'i.isLt).2)≤w*((d+1)+w*mulPrice (d+1)+(d+1)*(mulPrice (d+1)+2*(d+1)+1))) := by
  dsimp only
  constructor
  · intro i
    simpa only [physicalPoint,point,pointValue,Vector.getElem_ofFn]
      using (physicalBit_exact m (packed b) (packed a) i.val).1
  · calc
      _ ≤ ∑_i : Fin w,((d+1)+w*mulPrice (d+1)+(d+1)*(mulPrice (d+1)+2*(d+1)+1)) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [physicalPoint,Vector.getElem_ofFn]
        apply (physicalBit_exact m (packed b) (packed a) i.val).2.trans
        unfold probePrice
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _) _
      _ = _ := by simp

end Paper7.NormalBarrier.BinaryModulus.RawTape
#print axioms Paper7.NormalBarrier.BinaryModulus.RawTape.physicalPoint_exact
