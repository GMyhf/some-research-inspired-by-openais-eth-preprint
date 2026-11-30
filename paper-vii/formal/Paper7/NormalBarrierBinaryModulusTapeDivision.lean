import Paper7.NormalBarrierBinaryModulusTape

/-! The monic high bit and each input payload bit are fed through the
same serialized recurrence that implements the field shift. -/

namespace Paper7.NormalBarrier.BinaryModulus.RawTape
open QuadraticVerifier QuotientRecovery.BinaryBasis
open RankReduction.Tape (bit)

def physicalRun (m r : List Bool) : List Bool → List Bool × ℕ
  | [] => (r,0)
  | b::bs =>
    let t := physicalRun m r bs
    let v := physicalPush m t.1 b
    (v.1,t.2+1+v.2)

theorem physicalRun_exact (m r : Row (d+1)) (k : ℕ) (v : Fin k → F) :
    physicalRun (bits m) (bits r) (List.ofFn (fun i => bit (v i)))=
      (bits (runBits m k v r).1,k*(6*(d+1)+1)) := by
  induction k with
  | zero => simp [physicalRun,runBits]
  | succ k ih =>
    rw [List.ofFn_succ]
    have prev := ih (v ∘ Fin.succ)
    change physicalRun _ _ (List.ofFn (fun i => bit (v i.succ)))=_ at prev
    simp only [physicalRun,prev,physicalPush_exact,runBits,Nat.succ_mul k,Prod.mk.injEq,true_and]
    omega

def physicalRemainder (m num : List Bool) : List Bool × ℕ :=
  let zero := List.replicate m.length false
  let top := physicalPush m zero true
  let t := physicalRun m top.1 num
  (t.1,zero.length+top.2+t.2)

theorem physicalRemainder_exact (m : Row (d+1)) (num : Row k) :
    physicalRemainder (bits m) (bits num)=
      (bits (remainder m num).1,(d+1)+6*(d+1)+k*(6*(d+1)+1)) := by
  dsimp only [physicalRemainder]
  rw [bits_length,←zero_bits (d+1),show true=bit (1:F) from rfl,physicalPush_exact,bits_length]
  exact congrArg (fun x : List Bool × ℕ => (x.1,(d+1)+6*(d+1)+x.2))
    (physicalRun_exact m (push m (zeroWord (d+1)) 1) k (entry num))

end Paper7.NormalBarrier.BinaryModulus.RawTape
#print axioms Paper7.NormalBarrier.BinaryModulus.RawTape.physicalRemainder_exact
