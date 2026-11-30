import Paper7.NativeJetStoreFrame

/-! A whole live ring register survives a disjoint local field update
wherever the register lies in the finite addressed memory. -/
namespace Paper7.NativeJetStore
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

theorem range_frame (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} {m out:ℤ→Bool} {a:ℕ} (x:AlgebraWord f w ell)
    (same:∀j:ℕ,a≤j → j<a+size w ell (n+1) → out j=m j)
    (current:rep f hm degree m a x):rep f hm degree out a x:=by
  have whole:view out a (size w ell (n+1))=view m a (size w ell (n+1)):=by
    apply view_congr;intro i hi;exact same _ (by omega) (by omega)
  intro r i hr hi
  have room:w*(r*(n+1)+i)+w≤size w ell (n+1):=by
    simpa only [Nat.zero_add] using after w 0 _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
  exact (subview out m a a _ whole _ w room).trans (current r i hr hi)

#print axioms range_frame
end Paper7.NativeJetStore
