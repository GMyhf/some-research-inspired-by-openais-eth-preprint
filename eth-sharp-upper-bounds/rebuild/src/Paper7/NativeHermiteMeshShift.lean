import Paper7.NativeHermiteOriginFile

/-! The denominator in the original mesh row includes the j-th power
of the grid period. Its multiplication is a physical low-zero prefix
in a widened signed word, without iterating up to the integer value. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open NativeBinary FinitePrecision
theorem low_shift (n w k:ℕ):
    BitStream.low (w+k) (n*2^k) []=List.replicate k false++BitStream.low w n []:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Nat.add_succ,BitStream.low,pow_succ,←Nat.mul_assoc,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide:0<2),
      List.replicate_succ,List.cons_append,ih];rfl

theorem shifted (z:ℤ) (w k:ℕ):
    List.replicate k false++encode w (z:Word w)=encode (w+k) ((z*2^k:ℤ):Word (w+k)):=by
  let n:ℕ:=(z:Word w).val
  have orig:(2^w:ℤ)∣z-(n:ℤ):=by
    have hz:((z-(n:ℤ):ℤ):Word w)=0:=by rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (z-(n:ℤ)) (2^w)).mp hz
  obtain ⟨c,eq⟩:=orig
  have all_:(2^(w+k):ℤ)∣z*2^k-((n*2^k:ℕ):ℤ):=by
    refine ⟨c,?_⟩;push_cast;rw [pow_add];linear_combination (2:ℤ)^k*eq
  have diff:((z*2^k-((n*2^k:ℕ):ℤ):ℤ):Word (w+k))=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast all_)
  rw [Int.cast_sub,Int.cast_natCast,sub_eq_zero] at diff
  rw [diff,encode_cast,low_shift];rfl

theorem centered_shift (d:ℤ) (W k:ℕ) (small:2*d.natAbs<2^W):
    Coefficients.readSigned (W+k) (List.replicate k false++encode W (d:Word W))=d*2^k:=by
  rw [shifted];apply Coefficients.read_word
  rw [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs=2 from rfl,pow_add,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.centered_shift
