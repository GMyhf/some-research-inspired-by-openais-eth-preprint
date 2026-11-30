import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Exact division-free local acquisition after summing subdivision
rows. The evaluator accesses the individual column tables and their
one-port marginal numerators. -/
noncomputable section
namespace Paper7.FourCloneMoment.Columns
open scoped BigOperators
variable {V Y R:Type} [Fintype V] [DecidableEq V] [Fintype Y] [CommSemiring R]
variable {A:V→Type} [∀v,Fintype (A v)]
def mass (weight:(v:V)→A v→R) (v:V):R:=∑a,weight v a
def numerator (weight:(v:V)→A v→R) (v:V) (probe:A v→R):R:=∑a,weight v a*probe a
def marked (weight:(v:V)→A v→R) (v:V) (probe:A v→R):R:=
  numerator weight v probe*∏j∈Finset.univ.erase v,mass weight j

theorem baseline (weight:(v:V)→A v→R):
    (∑x:(v:V)→A v,∏v,weight v (x v))=∏v,mass weight v:=(Fintype.prod_sum weight).symm

theorem one (weight:(v:V)→A v→R) (u:V) (probe:A u→R):
    (∑x:(v:V)→A v,(∏v,weight v (x v))*probe (x u))=marked weight u probe:=by
  classical
  let insert_:(v:V)→A v→R:=fun v a=>if h:v=u then probe (h ▸ a) else 1
  have factors(x:(v:V)→A v):(∏v,insert_ v (x v))=probe (x u):=by simp [insert_]
  simp_rw [←factors,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun v (a:A v)=>weight v a*insert_ v a)]
  unfold marked numerator mass
  rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
  congr 1
  · simp [insert_]
  · apply Finset.prod_congr rfl;intro j hj;simp [insert_,(Finset.mem_erase.mp hj).1]

theorem moment (weight:(v:V)→A v→R) (owner:Y→V) (probe:(y:Y)→A (owner y)→R) (c:Y→R):
    (∑x:(v:V)→A v,(∏v,weight v (x v))*∑y,c y*probe y (x (owner y)))=
      ∑y,c y*marked weight (owner y) (probe y):=by
  simp_rw [Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro y _
  rw [←one,Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;ring

omit [DecidableEq V] in
theorem positive {N:V→Type} [∀v,Fintype (N v)] (w:(v:V)→N v→ℕ)
    (some_:∀v,∃a,0<w v a):0<∏v,mass w v:=by
  apply Finset.prod_pos;intro v _
  obtain ⟨a,pos⟩:=some_ v
  exact pos.trans_le (Finset.single_le_sum (fun i _=>Nat.zero_le (w v i)) (Finset.mem_univ a))

end Paper7.FourCloneMoment.Columns
#print axioms Paper7.FourCloneMoment.Columns.moment
#print axioms Paper7.FourCloneMoment.Columns.positive
