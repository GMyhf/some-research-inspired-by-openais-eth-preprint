import Paper7.NativeRationalPrimeStar
import Paper7.NativePublicBinaryField
import Paper7.NativeBinaryWords

namespace Paper7.NativeRationalPrimeStar
open NativeBinary

theorem address_word (σ:Fin d→Bool):
    List.ofFn σ=(BitStream.low d (FiniteThreshold.number σ) []).reverse:=by
  rw [low_digits,NativePublicBinary.reverse_ofFn]
  apply congrArg List.ofFn
  funext i
  have bit:=PermissionUniversalWitness.digit σ i
  simpa only [Fin.rev,Fin.val_mk,Nat.sub_sub,Nat.add_comm] using bit

def localNumerator (N:ℕ):ℕ:=if N.Prime then 1 else 0
def localDenominator (N:ℕ):ℕ:=if N.Prime then N else 1

theorem local_denominator_positive (N:ℕ):0<localDenominator N:=by
  unfold localDenominator
  split_ifs with prime
  · exact prime.pos
  · decide

theorem normalized (σ:Fin d→Bool):
    (center σ).num=(localNumerator (FiniteThreshold.number σ):ℤ) ∧
      (center σ).den=localDenominator (FiniteThreshold.number σ):=by
  unfold center localNumerator localDenominator
  split_ifs with prime
  · rw [one_div,Rat.inv_natCast_num_of_pos prime.pos,Rat.inv_natCast_den_of_pos prime.pos]
    exact ⟨rfl,rfl⟩
  · simp only [Rat.num_zero,Rat.den_zero,Nat.cast_zero,and_self,eq_self]

end Paper7.NativeRationalPrimeStar
#print axioms Paper7.NativeRationalPrimeStar.address_word
#print axioms Paper7.NativeRationalPrimeStar.normalized
