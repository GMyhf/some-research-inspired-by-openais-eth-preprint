import ModParityJet

set_option autoImplicit false
namespace SharpETH.Compact

/-- With the source precision p=d+1, the final exact-count reassembly
does not perform a second reduction or need a wider accumulator. -/
theorem reduceCoeff_self (p : Nat) :
    reduceCoeff (show p ≤ p by exact le_rfl) = RingHom.id (Coeff p) := by
  change ZMod.castHom (dvd_rfl : 2^p ∣ 2^p) (ZMod (2^p)) = _
  exact ZMod.castHom_self

#print axioms reduceCoeff_self
end SharpETH.Compact

