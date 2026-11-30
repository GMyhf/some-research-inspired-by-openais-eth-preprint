import Paper7.NativeDfsPackingOrigin
/-! State the origin computation directly at the number of edges
read from the physical graph. The row's derivative bound and its
nominal precision use this same measured integer. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Packed
open NativeNetwork NativePackets NativeMesh NativeCauchy NativeBudget NativeShadow TruncatedProbeMenu
open FinitePrecision
open scoped BigOperators

theorem measured {A R J:Type} [CommRing A] [CommRing R] [Algebra ℚ R] [Algebra Base A]
    {a u b m:ℕ} {N:Net A} (F:Packing N a b) (ι:A→+*R) (wire:wires F.P=m)
    (ha:0<a) (hu:0<u) (positive:0<m) (within_:u≤m) (inj:Function.Injective ι)
    (comm:ι.comp (algebraMap Base A)=(algebraMap ℚ R).comp rationalMap)
    (basis:Module.Basis J Base A) (j:J) (p:ℕ)
    (xs:(i:Row a u m)→Word (p+extra m i.1))
    (got:∀i,xs i=reduce (p+extra m i.1) (basis.repr ((localPoly F i.1).coeff i.2.val) j)):
    publicShift p (rowWidth a u m) (∑i:Row a u m,
      multiplier (rowWidth a u m) p (numerator i) (denominator i)*((xs i).val:Word (rowWidth a u m+p)))=
      reduce p (basis.repr (contraction N) j):=by
  subst m
  exact (original_coordinate F ι ha hu positive within_ inj comm basis j p xs got).2

end Paper7.NativeDfsOrigin.Packed
#print axioms Paper7.NativeDfsOrigin.Packed.measured
