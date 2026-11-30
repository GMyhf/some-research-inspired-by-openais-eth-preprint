import Paper7.AlgebraPermissionGateContexts
import Paper7.AlgebraPermissionSignedComponent

/-! Exact contamination inequality on the actual homogeneous positive
circuit of the supplied signed Hamiltonian execution. -/
namespace Paper7.PermissionGatePrice
open Finset MvPolynomial TreeDescent SharedCircuit CopyCuts PermissionCycleMonomials
open PermissionBalancedGates PermissionGateContexts
open scoped Classical BigOperators
noncomputable section
variable {N:ℕ}(large:4≤N){K:Type}[Field K][LinearOrder K][IsStrictOrderedRing K]
theorem positive (p:Circuit K (Edge N) Unit)(safe:PermissionPositiveCircuit.safe p)
    (hom:(p.evalMap C X ()).IsHomogeneous N)(covered:family (by omega:2≤N)⊆(p.evalMap C X ()).support):
    middle N*(N-1).factorial≤p.gates*((middle N+contaminated (by omega:2≤N) (p.evalMap C X ()))*cap N):=by
  have big:2≤N:=by omega
  let T:=p.evalMap C X ()
  let gates:=bag p X
  have cover:family big⊆gates.biUnion (slice big T):=by
    intro m hm
    obtain ⟨G,hg,u,ug,v,eq,lo,hi,fr⟩:=PermissionBalancedGates.original p safe () large m (covered hm) (sameDegree big hm)
    exact mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨hm,u,ug,v,eq,lo,hi,fr⟩⟩
  have count: (family big).card≤∑G∈gates,(slice big T G).card:=(card_le_card cover).trans card_biUnion_le
  rw [amount] at count
  have scaled:=Nat.mul_le_mul_left (middle N) count
  rw [mul_sum] at scaled
  let cost:=(middle N+contaminated big T)*cap N
  have prices: (∑G∈gates,middle N*(slice big T G).card)≤gates.card*cost:=by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=gates) (g:=fun _=>cost) (fun G _=>unit_price big T G hom)
  exact scaled.trans (prices.trans (Nat.mul_le_mul_right _ (size p X)))

variable {s:ℕ}(P:Program (ArithGate (Edge N) K) s)(z:Fin s)
def part:Poly N K:=PermissionSignedComponent.poly P z N false
def cost:ℕ:=(PermissionSignedComponent.emitted P z N false).gates
theorem signed (target:homogeneousComponent N (P.formal.values X z)=PermissionCycleMonomials.formal (by omega:2≤N)):
    cost P z≤12*s*(N+1)^2 ∧
    middle N*(N-1).factorial≤cost P z*((middle N+contaminated (by omega:2≤N) (part P z))*cap N) ∧
    ∀m∉family (by omega:2≤N),(part P z).coeff m=(PermissionSignedComponent.poly P z N true).coeff m:=by
  have big:2≤N:=by omega
  have built:=PermissionSignedComponent.synthesis P z N false
  refine ⟨built.2.1,positive large _ built.1 (PermissionSignedComponent.homogeneous P z N false) ?_,?_⟩
  · intro m hm
    apply PermissionSignedComponent.retained P z N _ target
    rw [coefficient,if_pos hm];exact zero_lt_one
  · intro m absent
    apply PermissionSignedComponent.canceled P z N _ target
    apply notMem_support_iff.mpr;rw [coefficient,if_neg absent]

#print axioms positive
#print axioms signed
end
end Paper7.PermissionGatePrice
