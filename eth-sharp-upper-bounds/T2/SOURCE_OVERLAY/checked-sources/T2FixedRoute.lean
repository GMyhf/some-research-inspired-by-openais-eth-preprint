import T2PhysicalGate
import OfficialDensity

set_option autoImplicit false
namespace SharpETH.Ordinary

/-- A fixed density is eventually dispatched to the original, sharper
clause machine. This statement only concerns the real physical tag. -/
theorem totalSparse_large_fixed (D n m : Nat) (hlarge : 2^(2^D) ≤ n)
    (hD : m ≤ D*n) : totalSparse n m = true := by
  by_cases hn : n < 20
  · simp [totalSparse, hn]
  · exact (show SharpETH.officialSparse n m = true from
      SharpETH.officialSparse_of_fixed D n m hlarge hD) |> fun h => by
        simpa only [totalSparse,if_neg hn] using h

#print axioms totalSparse_large_fixed
end SharpETH.Ordinary

