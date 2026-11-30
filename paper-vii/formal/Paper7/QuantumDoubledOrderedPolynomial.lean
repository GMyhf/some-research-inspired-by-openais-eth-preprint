import Paper7.QuantumDoubledPostFile
import Paper7.QuantumDoubledAddresses

/-! Reindex the exact integer polynomial along the physical compact
edge order and the combined left-then-right vertex order. The two
unreduced polynomials are equal before either evaluation or reduction. -/
noncomputable section
namespace Paper7.QuantumDoubledOrdered
open Polynomial QuantumGates QuantumFrontier QuantumCircuit QuantumDoubled QuantumDoubledNames QuantumDoubledPolynomial QuantumPolynomial
open scoped Classical Polynomial BigOperators
def vertices (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):V gs x z J≃Fin (Lcount gs x z J+Rcount gs x z):=
  (Equiv.sumCongr (leftId gs x z J) (rightId gs x z)).trans finSumFinEquiv
def numbered {E Q:Type*} (e:E≃Fin m) (q:Q≃Fin v) (f:Q→(E→Bool)→Fin r→ℤ):
    Fin v→(Fin m→Bool)→Fin r→ℤ:=fun j s=>f (q.symm j) (s∘e)
theorem invariant {E Q:Type*} [Fintype E] [Fintype Q] (e:E≃Fin m) (q:Q≃Fin v) (f:Q→(E→Bool)→Fin r→ℤ):
    NativeIntegerPolynomial.contraction (numbered e q f)=∑s:E→Bool,∏j:Q,NativeIntegerPolynomial.entry (f j s):=by
  let σ:=Equiv.arrowCongr e (Equiv.refl Bool)
  rw [NativeIntegerPolynomial.contraction,←σ.sum_comp];apply Finset.sum_congr (by ext;simp);intro s _
  rw [←q.prod_comp];apply Finset.prod_congr (by ext;simp);intro j _
  have original:(σ s)∘e=s:=by funext i;simp [σ,Equiv.arrowCongr]
  rw [numbered,original,q.symm_apply_apply]
def entries (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):Fin (Lcount gs x z J+Rcount gs x z)→(Fin (span gs J)→Bool)→Fin 4→ℤ:=
  numbered (edgeId gs J) (vertices gs x z J) (fun j s=>coords (localWord gs x z J s j))
theorem unchanged (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    NativeIntegerPolynomial.contraction (entries gs x z J)=poly gs x z J:=by
  let f:=fun j s=>coords (localWord gs x z J s j)
  exact (invariant (edgeId gs J) (vertices gs x z J) f).trans (invariant (Fintype.equivFin _) (Fintype.equivFin _) f).symm
theorem original (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (d:ℕ) (h:(NativeIntegerPolynomial.contraction (entries gs x z J)).natDegree<d):
    NativeMonicHorner.reduce monic ((List.range d).map (NativeIntegerPolynomial.contraction (entries gs x z J)).coeff)=coords (QuantumMarginal.projected gs x z J):=by
  rw [unchanged] at h ⊢;exact coordinates gs x z J d h
#print axioms unchanged
#print axioms original
end Paper7.QuantumDoubledOrdered
end
