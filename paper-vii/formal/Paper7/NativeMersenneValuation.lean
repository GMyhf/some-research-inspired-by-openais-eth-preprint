import Paper7.NativeMersennePacket
import Paper7.NativeMersennePins

/-! Exact binary order of each original pinned packet coefficient, before
and after the actual repeated-mode factorials have been accounted for. -/
noncomputable section
namespace Paper7.NativeMersenne
open FinitePrecision NativeCauchy MvPolynomial
open scoped BigOperators

theorem product_order {I:Type*} (s:Finset I) (f:I→ℚ) (hs:∀i∈s,f i≠0):
    padicValRat 2 (∏i∈s,f i)=∑i∈s,padicValRat 2 (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>
    have prev:∀j∈s,f j≠0:=fun j hj=>hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,padicValRat.mul (hs i (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr prev),ih prev]

theorem order_two_pow (n:ℕ):padicValRat 2 ((2:ℚ)^n)=(n:ℤ):=by
  rw [padicValRat.pow (by norm_num: (2:ℚ)≠0),show padicValRat 2 (2:ℚ)=1 from padicValRat.self (p:=2) (by decide),mul_one]

theorem order_multiplicity {I Z:Type*} [Fintype I] [Fintype Z] [DecidableEq Z] (col:I→Z):
    padicValRat 2 (multiplicity col:ℚ)=∑b,(order (countOf col b):ℤ):=by
  rw [multiplicity,Nat.cast_prod,product_order _ _ (fun i _=>by exact_mod_cast Nat.factorial_ne_zero (countOf col i))]
  exact Finset.sum_congr rfl (fun _ _=>padicValRat.of_nat)

theorem exact_packet {Z J H:Type*} [Fintype Z] [DecidableEq Z] [Fintype J] [Fintype H]
    (j:ℕ) (center t:Word (a+1)) (atRow:Fin (2^j-1)→Word (a+1)) (index:Z→ℕ)
    (col:Fin (2^j-1)→Z) (other:H→Word (a+1)) (unusedMode:J→Z→ℚ)
    (cross_:∀i,Odd (gap t (atRow i))):
    let k:ℕ:=2^j-1
    let Q:=complementaryRows center t other unusedMode
    let v:=coeff (histogram col) (linearRows (sourceRows center t atRow index)*Q)
    v≠0 ∧ padicValRat 2 v=(k:ℤ)*(a+1)+(∑i,index (col i):ℕ)+(order k:ℤ)-∑b,(order (countOf col b):ℤ):=by
  dsimp only
  rw [entry_formula j center t atRow index col _ cross_]
  have U:=complementary_odd center t other unusedMode
  obtain ⟨am,va⟩:=amplitude_value center t
  obtain ⟨per,vp⟩:=matrix_order j t atRow index col cross_
  have mult:((multiplicity col:ℕ):ℚ)≠0:=by exact_mod_cast multiplicity_ne_zero col
  have nA:=pow_ne_zero (2^j-1) am;have nU:=odd_nonzero U
  have nB:(2:ℚ)^(∑i,index (col i))≠0:=by positivity
  have n1:=mul_ne_zero nU nA;have n2:=mul_ne_zero n1 nB;have n3:=mul_ne_zero n2 per
  refine ⟨div_ne_zero n3 mult,?_⟩
  rw [padicValRat.div n3 mult,padicValRat.mul n2 per,padicValRat.mul n1 nB,padicValRat.mul nU nA,
    odd_order U,padicValRat.pow am,va,order_two_pow,vp,order_multiplicity,zero_add,Nat.cast_add,Nat.cast_one]

end Paper7.NativeMersenne
#print axioms Paper7.NativeMersenne.exact_packet
