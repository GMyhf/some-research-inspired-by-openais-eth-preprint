import Paper7.LowerNewtonCoefficientRows

/-! The emitted scalar DAG for the original normalized finite-word program.
One common integral polynomial basis is used at every point of the cell. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton Paper7.LowerNewton.Enumeration
open Paper7.TreeDescent Paper7.HomogeneousCompilation
open scoped BigOperators
variable {r m p : ℕ} {last : Fin r → ℕ}

def representatives (F : ClosedBox last → Fin m → Word p) :
    Fin (rows last p).length → Fin m → ℤ :=
  let data := coefficientRows F
  fun i j => data.value[i][j].val

def compiled (F : ClosedBox last → Fin m → Word p) := LowerNewton.circuit (pack (rows last p)) (representatives F)

noncomputable def integral (F : ClosedBox last → Fin m → Word p) (j : Fin m) : MvPolynomial (Fin r) ℤ :=
  ∑ i : Fin (rows last p).length, MvPolynomial.C (representatives F i j)*fallingPolynomial (rows last p)[i]

theorem degree (F : ClosedBox last → Fin m → Word p) (j : Fin m) :
    (integral F j).totalDegree ≤ r+2*p-2 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  apply (falling_degree r (fun i => last i+1) (rows last p)[i]).trans
  have adm := (membership last p (rows last p)[i]).mp (List.getElem_mem i.isLt)
  simpa using retained_order_bound adm

theorem integral_graph (F : ClosedBox last → Fin m → Word p) (x : Fin r → ℤ) (j : Fin m) :
    (compiled F).evalMap (RingHom.id ℤ) x j=MvPolynomial.eval x (integral F j) := by
  rw [compiled,circuit_value]
  simp only [integral,map_sum,map_mul,MvPolynomial.eval_C,RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [fallingPolynomial,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [pack,Fin.getElem_fin,Vector.getElem_ofFn]
  rw [←descPochhammer_eval_eq_prod_range,Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval x).comp MvPolynomial.C=RingHom.id ℤ := by ext z; simp
  rw [hc,MvPolynomial.eval_X]
  rfl

theorem word_falling (x k : ClosedBox last) :
    (∏ i,∏ h ∈ Finset.range (k i).val, ((x i).val-(h:Word p))) = binomWeight p x k * (factorialWeight k : Word p) := by
  rw [kernel_value,factorialWeight,Nat.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←descPochhammer_eval_eq_prod_range,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm]

theorem original (F : ClosedBox last → Fin m → Word p) (hF : CoordinateGates p F)
    (x : ClosedBox last) (j : Fin m) :
    (compiled F).evalMap (Int.castRingHom (Word p)) (fun i => (x i).val) j=F x j := by
  rw [compiled,circuit_value,expansion F hF x j]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pack,Fin.getElem_fin,Vector.getElem_ofFn,Int.coe_castRingHom]
  have converted := word_falling (p:=p) x (rows last p)[i]
  simp only [Fin.getElem_fin] at converted
  rw [converted]
  let a : Word p := binomWeight p x (rows last p)[i]
  let d : Word p := factorialWeight (rows last p)[i]
  have val : ((representatives F i j : ℤ) : Word p)=(coefficientRows F).value[i][j] := by
    simp [representatives]
  rw [val]
  change (coefficientRows F).value[i][j]*(a*d) = a*column F (rows last p)[i] j
  calc
    _ = a*(d*(coefficientRows F).value[i][j]) := by ring
    _ = _ := congrArg (a*·) (coefficient_row F hF i j)

theorem gate_cost (F : ClosedBox last → Fin m → Word p) :
    (compiled F).gates ≤ 3*(r+m+1)*(rows last p).length :=
  circuit_bound _ _ (true_height last p)

end Paper7.LowerNewton.FactorialSupport
#print axioms Paper7.LowerNewton.FactorialSupport.original
#print axioms Paper7.LowerNewton.FactorialSupport.integral_graph
#print axioms Paper7.LowerNewton.FactorialSupport.degree
#print axioms Paper7.LowerNewton.FactorialSupport.gate_cost
