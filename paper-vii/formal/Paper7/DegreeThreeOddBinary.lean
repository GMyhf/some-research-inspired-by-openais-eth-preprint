import Paper7.NativeValueBinaryIndex

/-! The last bit of an odd, most-significant-first word can be deleted
without ever expanding its numerical value in unary. Zero is included. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.OddBinary
open NativeDfsControl.Files CircuitLanguages CircuitEncoding.Code NativeValueOracle

theorem value_snoc (xs:Word) (b:Bool):
    BinaryIndex.value (xs++[b])=2*BinaryIndex.value xs+(if b then 1 else 0):=by
  induction xs with
  | nil=>cases b <;>rfl
  | cons a xs ih=>
    change (if a then 2^(xs++[b]).length else 0)+BinaryIndex.value (xs++[b])=
      2*((if a then 2^xs.length else 0)+BinaryIndex.value xs)+(if b then 1 else 0)
    rw [List.length_append,List.length_singleton,Nat.pow_succ,ih]
    cases a <;>simp only [Bool.false_eq_true,if_false,if_true] <;>omega

theorem field_snoc (B n:ℕ) (fits:n<2^B):
    field (B+1) (2*n+1)=field B n++[true]:=by
  have h:=BinaryIndex.own (field B n++[true])
  rw [List.length_append,field_length,List.length_singleton,value_snoc,
    BinaryIndex.field_val B n fits] at h
  exact h

theorem field_zero (B n:ℕ) (fits:n<2^B):
    field (B+1) n=false::field B n:=by
  have h:=BinaryIndex.own (false::field B n)
  have val:BinaryIndex.value (false::field B n)=n:=by
    exact (BinaryIndex.zero_lead 1 (field B n)).trans (BinaryIndex.field_val B n fits)
  rw [List.length_cons,field_length,val] at h
  exact h

def width (n:ℕ):ℕ:=Fields.width (2*n+1)
def halfWidth (n:ℕ):ℕ:=width n-1

theorem width_pos (n:ℕ):0<width n:=by simp [width,Fields.width]
theorem width_eq (n:ℕ):width n=halfWidth n+1:=by
  have:=width_pos n;unfold halfWidth;omega
theorem half_fits (n:ℕ):n<2^halfWidth n:=by
  have h:=Fields.width_pos (2*n+1)
  change 2*n+1<2^width n at h
  rw [width_eq,Nat.pow_succ] at h
  omega
theorem bits (n:ℕ):field (width n) (2*n+1)=field (halfWidth n) n++[true]:=by
  rw [width_eq];exact field_snoc _ _ (half_fits n)
theorem padded (n:ℕ):false::field (halfWidth n) n=field (width n) n:=by
  rw [width_eq];exact (field_zero _ _ (half_fits n)).symm
theorem fits (n:ℕ):n<2^width n:=by
  have h:=Fields.width_pos (2*n+1)
  change 2*n+1<2^width n at h
  omega

end Paper7.DegreeThreeHamiltonian.OddBinary
#print axioms Paper7.DegreeThreeHamiltonian.OddBinary.bits
#print axioms Paper7.DegreeThreeHamiltonian.OddBinary.padded
