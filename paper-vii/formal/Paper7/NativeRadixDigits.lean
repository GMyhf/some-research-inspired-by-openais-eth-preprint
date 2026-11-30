import Paper7.NativeSignedRadix
import Paper7.AlgebraJetEntrances

namespace Paper7.NativeSignedRadix
open NativeComplexity.IntegerWeightCode Polynomial
open scoped BigOperators Polynomial

theorem eval_append (base:ℤ) (xs ys:List ℤ):
    evalDigits base (xs++ys)=evalDigits base xs+base^xs.length*evalDigits base ys:=by
  induction xs with
  | nil=>simp [evalDigits]
  | cons x xs ih=>
    simp only [List.cons_append,evalDigits,List.length_cons,ih,pow_succ]
    ring

theorem eval_range (base:ℤ) (n:ℕ) (c:ℕ→ℤ):
    evalDigits base ((List.range n).map c)=∑j∈Finset.range n,c j*base^j:=by
  induction n with
  | zero=>simp [evalDigits]
  | succ n ih=>
    rw [List.range_succ,List.map_append,List.map_singleton,eval_append,ih,Finset.sum_range_succ]
    simp only [List.length_map,List.length_range,evalDigits,mul_zero,add_zero]
    ring

theorem polynomial_digits (p:ℤ[X]) (n:ℕ) (large:p.natDegree<n) (base:ℤ):
    evalDigits base ((List.range n).map p.coeff)=p.eval base:=by
  rw [eval_range,Polynomial.eval_eq_sum_range' large]

theorem encoded_bound (base:ℕ) (xs:List ℤ)
    (bounds:∀x∈xs,2*x.natAbs<base):
    2*(evalDigits (base:ℤ) xs).natAbs<base^xs.length:=by
  induction xs with
  | nil=>simp [evalDigits]
  | cons x xs ih=>
    have head:=bounds x (by simp)
    have tail_:=ih (fun a ha=>bounds a (List.mem_cons_of_mem x ha))
    have triangle:=Int.natAbs_add_le x ((base:ℤ)*evalDigits (base:ℤ) xs)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at triangle
    have step_:base*(2*(evalDigits (base:ℤ) xs).natAbs+1)≤base*base^xs.length:=
      Nat.mul_le_mul_left base tail_
    simp only [List.length_cons,evalDigits,pow_succ]
    nlinarith

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.polynomial_digits
#print axioms Paper7.NativeSignedRadix.encoded_bound
