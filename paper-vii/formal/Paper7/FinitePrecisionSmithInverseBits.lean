import Paper7.FinitePrecisionSmithDigits

/-! The bit cost of the odd-unit subroutine inside the recorded Smith pivots. -/
namespace Paper7.FinitePrecision.SmithDigits

open WordSimulation

def unitBits {p : ℕ} (x : FinitePrecision.Word p) : WordSimulation.Word p :=
  bits (BitVec.ofNat p (x.val / 2^order x))

theorem concrete_inverse (p : ℕ) :
    ∃ c : Block (Fin p) (Fin p), c.gates ≤ 2 + Nat.clog 2 p*(80*(p+1)^2) ∧
    ∀ x : FinitePrecision.Word p, x ≠ 0 →
      (((bitWord (c.run (unitBits x))).toNat : ℕ) : FinitePrecision.Word p) = inversePart x := by
  obtain ⟨c,cost,correct⟩ := unit_inverse_simulation p
  refine ⟨c,cost,?_⟩
  intro x hx
  let u := unitBits x
  have hu : (bitWord u).toNat = x.val / 2^order x := by
    change (bitWord (bits (BitVec.ofNat p _))).toNat = _
    rw [bitWord_bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.val_lt)]
  have odd : (bitWord u).toNat % 2 = 1 := by
    rw [hu]
    exact (Nat.odd_iff).mp (divided_odd x hx)
  have same := congrArg (fun v : BitVec p => (v.toNat : FinitePrecision.Word p)) (correct u odd)
  have hp : 0<p := lt_of_le_of_lt (Nat.zero_le _) (lt_of_le_of_ne (order_le p x.val) (mt (order_eq_precision x).mp hx))
  change (((bitWord u * bitWord (c.run u)).toNat : ℕ) : FinitePrecision.Word p) = _ at same
  rw [BitVec.toNat_mul,ZMod.natCast_mod,Nat.cast_mul,hu] at same
  change _ = (((1 : BitVec p).toNat : ℕ) : FinitePrecision.Word p) at same
  have one : (1 : BitVec p).toNat = 1 := BitVec.toNat_one hp
  rw [one,Nat.cast_one] at same
  have value : unitPart x * ((bitWord (c.run u)).toNat : FinitePrecision.Word p) = 1 := by
    simpa only [unitPart,if_neg hx,shift] using same
  calc
    _ = (unitPart x * inversePart x) * ((bitWord (c.run u)).toNat : FinitePrecision.Word p) := by rw [unit_mul_inverse,one_mul]
    _ = inversePart x * (unitPart x * ((bitWord (c.run u)).toNat : FinitePrecision.Word p)) := by ring
    _ = _ := by rw [value,mul_one]

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.concrete_inverse
