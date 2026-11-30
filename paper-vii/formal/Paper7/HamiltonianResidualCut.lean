import Paper7.HamiltonianArithmeticResidual

/-! Taking only degrees through the source's semantic degree discards
precisely the histories whose explicit mixed-edge count exceeded budget. -/
noncomputable section
namespace Paper7.HamiltonianResidual
open TreeDescent SharedCircuit MvPolynomial
open scoped BigOperators
variable {R:Type*} [CommRing R]

def cut (d:ℕ) (p:Polynomial R):R:=∑i∈Finset.range (d+1),p.coeff i

theorem cut_add (a b:Polynomial R) (d:ℕ):cut d (a+b)=cut d a+cut d b:=by simp [cut,Finset.sum_add_distrib]
theorem cut_sums {V:Type*} (s:Finset V) (f:V→Polynomial R) (d:ℕ):
    cut d (∑v∈s,f v)=∑v∈s,cut d (f v):=by
  simp only [cut,Polynomial.finset_sum_coeff];rw [Finset.sum_comm]

theorem cut_scalar (r:R) (p:Polynomial R) (d:ℕ):cut d (Polynomial.C r*p)=r*cut d p:=by
  simp only [cut,Polynomial.coeff_C_mul,Finset.mul_sum]

theorem cut_shift (d k:ℕ) (p:Polynomial R):cut d (Polynomial.X^k*p)=if k≤d then cut (d-k) p else 0:=by
  by_cases yes:k≤d
  · rw [if_pos yes];unfold cut
    rw [show d+1=k+(d-k+1) by omega,Finset.sum_range_add]
    have first:(∑i∈Finset.range k,(Polynomial.X^k*p).coeff i)=0:=by
      apply Finset.sum_eq_zero;intro i hi;rw [Polynomial.coeff_X_pow_mul',if_neg (by simpa only [Finset.mem_range,not_le] using hi)]
    rw [first,zero_add];apply Finset.sum_congr rfl;intro j _
    rw [Nat.add_comm k j,Polynomial.coeff_X_pow_mul]
  · rw [if_neg yes];apply Finset.sum_eq_zero;intro i hi
    have lt:=Finset.mem_range.mp hi
    rw [Polynomial.coeff_X_pow_mul',if_neg (by omega)]

variable {I K:Type} [Field K]

theorem reconstruction (p:MvPolynomial I K) (D:ℕ) (h:p.totalDegree≤D):
    cut D (DegreeComponent.scale p)=p:=by
  unfold cut;simp_rw [DegreeComponent.scale_coefficient]
  trans ∑i∈Finset.range (p.totalDegree+1),homogeneousComponent i p
  · symm;apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
    · intro i hi;have out:=(Finset.mem_sdiff.mp hi).2
      simp only [Finset.mem_range,not_lt] at out
      exact homogeneousComponent_eq_zero i p (by omega)
    · intro _ _;rfl
  · exact sum_homogeneousComponent p

theorem source_split {n:ℕ} (p:Program (ArithGate I K) n) (j:Fin n) (D:ℕ) (h:(p.formal.values X j).totalDegree≤D):
    p.formal.values X j=C (p.run gate j).base+if 0<D then cut (D-1) (p.run gate j).tail else 0:=by
  rw [←reconstruction _ D h,←program];unfold Value.whole;rw [cut_add]
  have c (v:K):cut D (scalar v:U I K)=C v:=by simp [cut,scalar,Polynomial.coeff_C]
  rw [c,←pow_one (Polynomial.X:U I K),cut_shift];cases D <;>simp

end Paper7.HamiltonianResidual
#print axioms Paper7.HamiltonianResidual.cut_shift
#print axioms Paper7.HamiltonianResidual.reconstruction
#print axioms Paper7.HamiltonianResidual.source_split
