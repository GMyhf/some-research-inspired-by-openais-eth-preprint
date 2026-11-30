import Paper7.HamiltonianWeightsProjection

/-! The Host index is charged for every declared variable, every clause,
and every actual occurrence. The polynomial-family statement has no
bounded-width assumption on the source clauses. -/
noncomputable section
namespace Paper7.HamiltonianWeights
open GlobalParityHamiltonianGraph GlobalParityHamiltonianSource DefinitionalCNF
open TreeDescent MvPolynomial AlgebraicFamilies PolynomialBounds
open scoped BigOperators Classical
variable {K:Type} [Field K]

theorem index_explicit {n:ℕ} (F:CNF (Fin n)):
    vertexIndex F=n+(F.length+n)+2+3*(PermissionDiagonalOrder.total F+2*n):=by
  simp [vertexIndex,Table.predSize,padded,PermissionRightDeclaredNames.tails,
    PermissionDiagonalOrder.total,List.map_ofFn,Function.comp_def,mul_comm]

structure CNFWitness (f:Family K) where
  count:ℕ→ℕ
  formula:∀n,CNF (Fin (count n))
  weight:∀n,Fin (count n)→Bool→Wire K (f.Var n)
  var_bound:Bounded count
  clauses:Bounded (fun n=>(formula n).length)
  occurrences:Bounded (fun n=>PermissionDiagonalOrder.total (formula n))
  exact_:∀n,(∑x:{x//Holds (formula n) x},∏v,Wire.evalMap C X (weight n v (x.val v)))=f.polynomial n

def family {f:Family K} (v:CNFWitness f):Projection f (HamiltonianUniversal.HC K) where
  index n:=vertexIndex (v.formula n)
  bounded:=by
    simp_rw [index_explicit]
    exact add (add (add v.var_bound (add v.clauses v.var_bound)) (const 2))
      (mul (const 3) (add v.occurrences (mul (const 2) v.var_bound)))
  wires n:=wires (v.formula n) (v.weight n)
  correct n:=(value (v.formula n) (v.weight n)).trans (v.exact_ n)

end Paper7.HamiltonianWeights
#print axioms Paper7.HamiltonianWeights.index_explicit
#print axioms Paper7.HamiltonianWeights.family
