import Paper7.WilliamsIKWPacking
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
namespace Paper7.WilliamsIKW.Extension
open scoped BigOperators
open Finset
def digit {R:Type} [Zero R] [One R] (v:Bool):R:=if v then 1 else 0
def factor {R:Type} [CommRing R] (b:Bool) (x:R):R:=if b then x else 1-x
def value {R:Type} [CommRing R] (f:(Fin m→Bool)→Bool) (x:Fin m→R):R:=
  ∑v:Fin m→Bool,if f v then ∏j:Fin m,factor (v j) (x j) else 0
theorem cube {R:Type} [CommRing R] (f:(Fin m→Bool)→Bool) (x:Fin m→Bool):
    value f (fun j=>digit (R:=R) (x j))=digit (f x):=by
  classical
  have one_ (b:Bool):factor b (digit (R:=R) b)=1:=by cases b <;>simp [factor,digit]
  have diff (v:Fin m→Bool) (ne:v≠x):∏j:Fin m,factor (v j) (digit (R:=R) (x j))=0:=by
    obtain ⟨i,h⟩:∃i,v i≠x i:=Function.ne_iff.mp ne
    apply Finset.prod_eq_zero (Finset.mem_univ i);cases a:v i <;>cases b:x i <;>simp_all [factor,digit]
  unfold value;rw [Finset.sum_eq_single x]
  · simp only [one_,Finset.prod_const_one];rfl
  · intro v _ ne;rw [diff v ne];simp
  · simp
theorem mapped {R S:Type} [CommRing R] [CommRing S] (G:R→+*S) (f:(Fin m→Bool)→Bool) (x:Fin m→R):
    G (value f x)=value f (fun j=>G (x j)):=by
  classical
  unfold value;rw [map_sum];apply Finset.sum_congr rfl;intro v _
  by_cases b:f v=true
  · rw [if_pos b,if_pos b,map_prod];apply Finset.prod_congr rfl;intro j _;cases w:v j <;>simp [factor]
  · rw [if_neg b,if_neg b,map_zero]
def quad {F:Type} [Field F] (a b c:F):_root_.Polynomial F:=Polynomial.C a+Polynomial.C b*Polynomial.X+Polynomial.C c*Polynomial.X^2
theorem degree_quad {F:Type} [Field F] (a b c:F):(quad a b c).natDegree≤2:=by
  apply Polynomial.natDegree_add_le_of_degree_le
  · apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · simpa only [pow_one] using (_root_.Polynomial.natDegree_C_mul_X_pow_le b 1).trans (show 1≤2 by decide)
  · exact Polynomial.natDegree_C_mul_X_pow_le _ _
theorem eval_quad {F:Type} [Field F] (a b c t:F):(quad a b c).eval t=a+b*t+c*t^2:=by simp [quad]
def curve {F:Type} [Field F] (x a b:Fin m→F) (t:F) (j:Fin m):F:=x j+a j*t+b j*t^2
def restriction {F:Type} [Field F] (f:(Fin m→Bool)→Bool) (x a b:Fin m→F):_root_.Polynomial F:=
  value f (fun j=>quad (x j) (a j) (b j))
theorem on_curve {F:Type} [Field F] (f:(Fin m→Bool)→Bool) (x a b:Fin m→F) (t:F):
    (restriction f x a b).eval t=value f (curve x a b t):=by
  exact (mapped (Polynomial.evalRingHom t) f _).trans (congrArg (value f) (funext (fun j=>eval_quad _ _ _ _)))
theorem degree {F:Type} [Field F] (f:(Fin m→Bool)→Bool) (x a b:Fin m→F):
    (restriction f x a b).natDegree≤2*m:=by
  unfold restriction value
  apply Polynomial.natDegree_sum_le_of_forall_le;intro v _
  split
  · apply (Polynomial.natDegree_prod_le ..).trans
    calc ∑j:Fin m,(factor (v j) (quad (x j) (a j) (b j))).natDegree≤∑j:Fin m,2:=by
           apply Finset.sum_le_sum;intro j _;unfold factor;split
           · exact degree_quad .. 
           · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (degree_quad ..))
         _=2*m:=by simp [Nat.mul_comm]
  · simp
end Paper7.WilliamsIKW.Extension
#print axioms Paper7.WilliamsIKW.Extension.cube
#print axioms Paper7.WilliamsIKW.Extension.degree
