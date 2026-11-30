import Paper7.NativePolynomialRadixPost
import Paper7.AlgebraNativeRevalue

namespace Paper7.NativeIntegerPolynomial
open NativeBinary FinitePrecision Polynomial PermissionCompanion
open scoped Polynomial BigOperators

theorem original_coordinates (f:ℤ[X]) (monic:f.Monic) (degree:f.natDegree=n+1)
    (c:Fin v→(Fin M→Bool)→Fin (n+1)→ℤ) (b:Fin v→ℕ) (fb:ℕ)
    (height:∀i σ j,(c i σ j).natAbs≤2^(b i))
    (fc:∀i:Fin (n+1),(f.coeff i).natAbs≤2^fb):
    let k:=digitBound M v (n+1) b
    let N:=v*n+1
    let q:=NativeMonicHorner.reduce (PermissionCompanionPolynomial.coeffs (n:=n) f) ((List.range N).map (contraction c).coeff)
    let w:=NativeMonicHorner.precision k fb N
    (∀i:Fin (n+1),NativeIntegerCRT.centered (2^w) ((q i:Word w).val)=q i) ∧
      aeval (AdjoinRoot.root f) (poly q)=aeval (AdjoinRoot.root f) (contraction c):=by
  let k:=digitBound M v (n+1) b
  let N:=v*n+1
  have large:(contraction c).natDegree<N:=by
    have h:=degree_bound c
    simpa only [Nat.add_sub_cancel] using Nat.lt_succ_of_le h
  refine ⟨?_,NativeMonicHorner.arbitrary_monic f monic degree (contraction c) N large⟩
  intro i
  apply NativeMonicHorner.exact_coordinate (PermissionCompanionPolynomial.coeffs (n:=n) f) k fb N (contraction c).coeff fc
  exact fun j _=>(balanced c b height j).le

theorem same_graph (G:NativeNetwork.Net ℤ[X]) (base:ℤ):
    NativeNetwork.contraction (NativeNetwork.revalue (Polynomial.evalRingHom base) G)=
      (NativeNetwork.contraction G).eval base:=NativeNetwork.revalue_contraction (Polynomial.evalRingHom base) G

theorem final_quotient (G:NativeNetwork.Net ℤ[X]) (f:ℤ[X]):
    NativeNetwork.contraction (NativeNetwork.revalue (AdjoinRoot.mk f) G)=
      AdjoinRoot.mk f (NativeNetwork.contraction G):=
  NativeNetwork.revalue_contraction (AdjoinRoot.mk f) G

end Paper7.NativeIntegerPolynomial
#print axioms Paper7.NativeIntegerPolynomial.original_coordinates
#print axioms Paper7.NativeIntegerPolynomial.same_graph
#print axioms Paper7.NativeIntegerPolynomial.final_quotient
