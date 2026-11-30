import Paper7.NormalBarrierSparseWalshCICondenserAlgebra

/-! Remove common factors only after the interpolated polynomials
vanish identically. This works for every nonconstant modulus,
including degree one and fields containing a root of the modulus. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open Polynomial Finset
open scoped BigOperators Polynomial Classical
variable {K : Type*} [Field K] {I J : Type*} [Fintype I]

theorem primitive (g : K[X]) (pos : 0<g.natDegree) (W : J→I→K[X])
    (p : I→K[X]) (nonzero : ∃i,p i≠0) (vanish : ∀j,∑i,p i*W j i=0) :
    ∃q:I→K[X],(∃i,AdjoinRoot.mk g (q i)≠0) ∧ ∀j,∑i,q i*W j i=0 := by
  have gn : g≠0 := by intro h;rw [h,natDegree_zero] at pos;omega
  generalize size_eq : (∑i,(p i).natDegree)=N
  induction N using Nat.strong_induction_on generalizing p with
  | h N ih=>
    by_cases done_ : ∃i,AdjoinRoot.mk g (p i)≠0
    · exact ⟨p,done_,vanish⟩
    · push_neg at done_
      have divs (i) : g∣p i := AdjoinRoot.mk_eq_zero.mp (done_ i)
      choose q quot_ using divs
      obtain ⟨k,pk⟩:=nonzero
      have qk : q k≠0 := fun z=>pk (by rw [quot_,z,mul_zero])
      have lt (i) (nz : q i≠0) : (q i).natDegree<(p i).natDegree := by
        rw [quot_ i,natDegree_mul gn nz];omega
      have dec : (∑i,(q i).natDegree)<N := by
        rw [←size_eq];apply Finset.sum_lt_sum
        · intro i _;by_cases nz:q i=0
          · rw [nz,natDegree_zero];omega
          · exact (lt i nz).le
        · exact ⟨k,mem_univ _,lt k qk⟩
      have next (j) : ∑i,q i*W j i=0 := by
        have factored : g*(∑i,q i*W j i)=0 := by
          rw [Finset.mul_sum]
          simpa only [←mul_assoc,←quot_] using vanish j
        exact (mul_eq_zero.mp factored).resolve_left gn
      exact ih _ dec q ⟨k,qk⟩ next rfl

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.primitive
