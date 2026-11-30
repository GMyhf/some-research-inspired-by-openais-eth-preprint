import Paper7.NativeJetStoreFrame

/-! Exact finite-window transport for all coordinates of a growing
creation-ring register, including zero coefficient and precision lengths. -/
namespace Paper7.NativeJetWindow
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

theorem transported (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m out:ℤ→Bool) (base a span:ℕ) (x:AlgebraWord f w ell)
    (room:a+NativeJetStore.size w ell (n+1)≤span)
    (same:∀j:ℕ,j<span → out (base+j:ℕ)=m j)
    (value:rep f hm degree m a x):rep f hm degree out (base+a) x:=by
  intro r i hr hi
  apply Eq.trans ?_ (value r i hr hi)
  rw [view_ofFn,view_ofFn]
  apply congrArg List.ofFn
  funext b
  have hb:=b.isLt
  have end_:=after w a _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
  change a+w*(r*(n+1)+i)+w≤a+NativeJetStore.size w ell (n+1) at end_
  have eq:=same (slot w a (n+1) r i+b.val) (by unfold slot;omega)
  simpa only [slot,Nat.add_assoc] using eq

#print axioms transported
end Paper7.NativeJetWindow
