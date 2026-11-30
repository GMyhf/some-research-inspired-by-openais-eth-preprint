import BranchedRate

namespace SharpETH
/-- The exact Appendix D ceilings. The bounded n<20 case is handled separately in an eventual machine. -/
def officialDensity (n : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 n)
def officialSparse (n m : ℕ) : Bool := decide (m ≤ n * officialDensity n)

theorem officialSparse_iff (n m : ℕ) :
    officialSparse n m = true ↔ m ≤ n * officialDensity n := by
  simp [officialSparse]

theorem officialDensity_eventually (D n : ℕ) (hn : 2^(2^D) ≤ n) :
    D ≤ officialDensity n := by
  unfold officialDensity
  simpa only [Nat.clog_pow 2 _ (by decide)] using
    (Nat.clog_mono_right 2 (Nat.clog_mono_right 2 hn))

theorem officialSparse_of_fixed (D n m : ℕ) (hn : 2^(2^D) ≤ n) (hD : m ≤ D*n) :
    officialSparse n m = true := by
  rw [officialSparse_iff]
  exact (by simpa only [Nat.mul_comm] using hD : m ≤ n*D).trans
    (Nat.mul_le_mul_left n (officialDensity_eventually D n hn))

theorem officialSparse_rate (n m : ℕ) (h : officialSparse n m = true) :
    sparseScale (n+m) ≤ ((officialDensity n : ℝ)+1)*sparseScale n :=
  sparseScale_stretch n m (officialDensity n) ((officialSparse_iff ..).mp h)

theorem officialSparse_rate_fixed (D n m : ℕ) (hD : m ≤ D*n) :
    sparseScale (n+m) ≤ ((D : ℝ)+1)*sparseScale n :=
  sparseScale_fixed n m D hD

#print axioms officialSparse_iff
#print axioms officialDensity_eventually
#print axioms officialSparse_of_fixed
#print axioms officialSparse_rate
#print axioms officialSparse_rate_fixed

end SharpETH
