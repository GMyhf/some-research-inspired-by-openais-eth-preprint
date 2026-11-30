import Paper7.AlgebraPermissionCompanionPolynomial
import Paper7.NativeRadixDigits

/-! Explicit integer-array Horner reduction by an arbitrary supplied
monic polynomial. No irreducibility or division by a coefficient. -/
namespace Paper7.NativeMonicHorner
open Polynomial PermissionCompanion
open scoped BigOperators Polynomial

variable {n:ℕ}
def insert (c a:Fin (n+1)→ℤ) (z:ℤ) (i:Fin (n+1)):ℤ:=move c a i+if i=0 then z else 0
def reduce (c:Fin (n+1)→ℤ):List ℤ→Fin (n+1)→ℤ
  | []=>fun _=>0
  | z::zs=>insert c (reduce c zs) z
noncomputable def formal:List ℤ→ℤ[X]
  | []=>0
  | z::zs=>C z+X*formal zs

theorem insert_poly (c a:Fin (n+1)→ℤ) (z:ℤ):
    poly (insert c a z)=X*poly a+C z-C (a (Fin.last n))*modulus c:=by
  have added:poly (insert c a z)=poly (move c a)+C z:=by
    classical
    simp only [poly,insert,map_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi;simp [hi]
    · simp
  rw [added,reduction]
  ring

variable {S:Type} [CommRing S] [Algebra ℤ S]
theorem step_value (c a:Fin (n+1)→ℤ) (x:S) (relation:aeval x (modulus c)=0) (z:ℤ):
    aeval x (poly (insert c a z))=x*aeval x (poly a)+algebraMap ℤ S z:=by
  rw [insert_poly,map_sub,map_add,map_mul,map_mul,relation,mul_zero,sub_zero,aeval_X,aeval_C]

theorem reduced_value (c:Fin (n+1)→ℤ) (x:S) (relation:aeval x (modulus c)=0) (zs:List ℤ):
    aeval x (poly (reduce c zs))=aeval x (formal zs):=by
  induction zs with
  | nil=>simp [reduce,poly,formal]
  | cons z zs ih=>
    rw [reduce,step_value c _ x relation,ih,formal,map_add,map_mul,aeval_C,aeval_X]
    ring

theorem formal_append (xs ys:List ℤ):formal (xs++ys)=formal xs+X^xs.length*formal ys:=by
  induction xs with
  | nil=>simp [formal]
  | cons z zs ih=>
    simp only [List.cons_append,formal,List.length_cons,ih,pow_succ]
    ring

theorem formal_range (N:ℕ) (c:ℕ→ℤ):formal ((List.range N).map c)=∑j∈Finset.range N,C (c j)*X^j:=by
  induction N with
  | zero=>simp [formal]
  | succ N ih=>
    rw [List.range_succ,List.map_append,List.map_singleton,formal_append,ih,Finset.sum_range_succ]
    simp only [List.length_map,List.length_range,formal,mul_zero,add_zero]
    ring

theorem formal_coefficients (P:ℤ[X]) (N:ℕ) (large:P.natDegree<N):
    formal ((List.range N).map P.coeff)=P:=by
  rw [formal_range]
  exact (P.as_sum_range_C_mul_X_pow' large).symm

theorem arbitrary_monic (f:ℤ[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
    (P:ℤ[X]) (N:ℕ) (large:P.natDegree<N):
    aeval (AdjoinRoot.root f)
      (poly (reduce (PermissionCompanionPolynomial.coeffs (n:=n) f) ((List.range N).map P.coeff)))=
      aeval (AdjoinRoot.root f) P:=by
  rw [reduced_value _ _ (PermissionCompanionPolynomial.relation f hm degree),formal_coefficients P N large]

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.arbitrary_monic
