import Paper7.NativeBarrierTable
import Paper7.FinitePrecisionAddressWriter
import Paper7.NativeBinaryGeometrySplit

/-! The original succinct table is computed by a real binary ripple.
The low output bit is one, the following h bits are zero, and the
remaining h bits are the sum with the final carry discarded. -/
namespace Paper7.NativeBarrierEntryBits
open BitStream NativeBinary NativeBarrier CanonicalLift

/-- Instrumented sequential bit procedure, including the printed shift. -/
def execute (h:ℕ) (xs ys:List Bool):AddressRun:=
  let z:=runRipple h xs ys false []
  ⟨true::(List.replicate h false++z.tape),z.reads,z.writes+h+1,z.gates⟩

theorem measured (h:ℕ) (xs ys:List Bool):
    (execute h xs ys).reads=2*h ∧ (execute h xs ys).writes=2*h+1 ∧
      (execute h xs ys).gates=5*h:=by
  simp only [execute,ripple_trace]
  exact ⟨trivial,by omega,trivial⟩

theorem bit_fee (h:ℕ) (xs ys:List Bool):
    (execute h xs ys).reads+(execute h xs ys).writes+(execute h xs ys).gates=9*h+1:=by
  obtain ⟨r,w,g⟩:=measured h xs ys
  rw [r,w,g]
  omega

theorem shifted (h r:ℕ):
    BitStream.low (2*h+1) (1+2^(h+1)*r) []=
      true::(List.replicate h false++BitStream.low h r []):=by
  have first:BitStream.low (h+1) 1 []=true::List.replicate h false:=by
    rw [BitStream.low]
    change true::BitStream.low h 0 []=_
    rw [low_zero]
  have bound:1<2^(h+1):=Nat.one_lt_two_pow (by omega)
  have rem:(1+2^(h+1)*r)%2^(h+1)=1:=by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
  have quot:(1+2^(h+1)*r)/2^(h+1)=r:=by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt bound,Nat.zero_add]
  rw [show 2*h+1=(h+1)+h by omega,NativeBinaryGeometrySplit.low_split,quot]
  rw [←low_mod (h+1) (1+2^(h+1)*r),rem,first,List.cons_append]

theorem raw_value (h i j:ℕ):
    (execute h (BitStream.low h i []) (BitStream.low h j [])).tape=
      BitStream.low (2*h+1) (1+a h*((i+j)%q h)) []:=by
  rw [execute,ripple_trace,BitStream.ripple_low]
  change true::(List.replicate h false++BitStream.low h (i+j+0) [])=_
  rw [Nat.add_zero]
  have power:a h=2^(h+1):=by unfold a q;rw [pow_succ'];
  rw [power,shifted]
  congr 2
  exact (low_mod h (i+j)).symm

theorem original (h:ℕ) (i j:Fin (q h)):
    let z:=execute h (BitStream.low h i.val []) (BitStream.low h j.val [])
    z.tape=BitStream.low (2*h+1) (tableNat h (switches h i j)) [] ∧
      BitStream.readLow (2*h+1) z.tape=some (tableNat h (switches h i j),[]) ∧
      z.tape.length=2*h+1 ∧ z.reads+z.writes+z.gates=9*h+1:=by
  have value:(execute h (BitStream.low h i.val []) (BitStream.low h j.val [])).tape=
      BitStream.low (2*h+1) (tableNat h (switches h i j)) []:=by
    rw [tableNat,number_switches]
    exact raw_value h i.val j.val
  dsimp only
  refine ⟨value,?_,?_,bit_fee h _ _⟩
  · rw [value]
    exact BitStream.low_inverse _ _ (representative h _).2 []
  · rw [value,BitStream.low_length,List.length_nil,Nat.add_zero]

end Paper7.NativeBarrierEntryBits
#print axioms Paper7.NativeBarrierEntryBits.original
