import Paper7.NativeBinaryMux
import Paper7.NativeBinarySubview
import Paper7.AlgebraPermissionJetRingRegisters

/-! A real source bit selects a complete growing extension/jet array;
all original word coordinates, including zeroes, are retained. -/
namespace Paper7.NativeJetBinaryPower
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell Polynomial
open scoped Polynomial

def size (w ell e : ℕ):=w*(ell*e)

theorem selected (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a b flag d:ℕ) (x y:AlgebraWord f w ell)
    (ha:a+size w ell (n+1)≤d) (hb:b+size w ell (n+1)≤d) (hf:flag<d)
    (ax:rep f hm degree m a x) (by_:rep f hm degree m b y):
    let S:=size w ell (n+1)
    let out:=rows 0 m (muxRows S a b flag d)
    (∀j:ℕ,j<d→ out j=m j) ∧ rep f hm degree out (d+2*S) (if m flag then x else y):=by
  let S:=size w ell (n+1)
  let out:=rows 0 m (muxRows S a b flag d)
  refine ⟨mux_old S a b flag d m,?_⟩
  have all_:=mux_value S a b flag d m ha hb hf
  cases bit:m flag
  · simp [bit] at all_ ⊢
    intro r i hr hi
    have room:w*(r*(n+1)+i)+w≤S:=by
      simpa only [Nat.zero_add] using after w 0 _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
    exact (subview out m (d+2*S) b S all_ (w*(r*(n+1)+i)) w room).trans (by_ r i hr hi)
  · simp [bit] at all_ ⊢
    intro r i hr hi
    have room:w*(r*(n+1)+i)+w≤S:=by
      simpa only [Nat.zero_add] using after w 0 _ _ (PermissionCoordinateGrid.address_lt _ _ _ _ hr hi)
    exact (subview out m (d+2*S) a S all_ (w*(r*(n+1)+i)) w room).trans (ax r i hr hi)

#print axioms selected
end Paper7.NativeJetBinaryPower
