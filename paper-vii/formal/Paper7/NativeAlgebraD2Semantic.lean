import Paper7.NativeAlgebraD2Original

/-! The complete output is identified with the contraction in the actual
monic quotient on the original graph. No irreducibility assumption or
integer evaluation map out of that quotient is used. -/
noncomputable section
namespace Paper7.NativeAlgebraD2
open NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeIntegerPolynomial Polynomial
open CircuitBlocks.Boundary.Monomial.SourceGraph
open scoped BigOperators Polynomial

def Problem.formalNetwork (p:Problem):NativeNetwork.Net ℤ[X]:=
  fromPorts p.x.g.x p.x.g.y
    (fun i bs=>entry (p.coeffs (Fin.castAdd p.x.g.H i) bs))
    (fun i bs=>entry (p.coeffs (Fin.natAdd p.x.g.V i) bs))

def Problem.quotientNetwork (p:Problem):NativeNetwork.Net (AdjoinRoot p.x.f):=
  NativeNetwork.revalue (AdjoinRoot.mk p.x.f) p.formalNetwork

theorem formal_contraction (p:Problem):
    NativeNetwork.contraction p.formalNetwork=p.polynomial:=by
  unfold NativeNetwork.contraction Problem.polynomial NativeIntegerPolynomial.contraction
  apply Finset.sum_congr
  · ext σ;simp only [Finset.mem_univ]
  intro σ _
  apply (mask_product p.x.g.x p.x.g.y
    (fun i bs=>entry (p.coeffs (Fin.castAdd p.x.g.H i) bs))
    (fun i bs=>entry (p.coeffs (Fin.natAdd p.x.g.V i) bs)) σ).symm.trans
  apply Finset.prod_congr rfl
  intro i _
  have get:=combined_port (problem ⟨p.x.g,3,p.x.source⟩ p.localValue).geom
    (fun i bs=>entry (p.coeffs i bs)) σ i
  rw [actual_port] at get
  exact get

theorem quotient_contraction (p:Problem):
    NativeNetwork.contraction p.quotientNetwork=
      aeval (AdjoinRoot.root p.x.f) (PermissionCompanion.poly p.coordinates):=by
  rw [Problem.quotientNetwork,NativeNetwork.revalue_contraction,formal_contraction]
  rw [←AdjoinRoot.aeval_eq]
  exact (original_coordinates p).2.symm

theorem coordinates_are_exact (p:Problem):
    (∀i:Fin (p.x.n+1),NativeIntegerCRT.centered (2^p.x.width)
      ((p.coordinates i:FinitePrecision.Word p.x.width).val)=p.coordinates i) ∧
    NativeNetwork.contraction p.quotientNetwork=
      aeval (AdjoinRoot.root p.x.f) (PermissionCompanion.poly p.coordinates):=
  ⟨(original_coordinates p).1,quotient_contraction p⟩

end Paper7.NativeAlgebraD2
#print axioms Paper7.NativeAlgebraD2.formal_contraction
#print axioms Paper7.NativeAlgebraD2.coordinates_are_exact
