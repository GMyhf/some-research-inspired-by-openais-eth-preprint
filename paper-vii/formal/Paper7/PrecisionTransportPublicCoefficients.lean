import Paper7.AlgebraNativeRowPrefixes
import Paper7.NativeHermiteMeshNodes
import Paper7.NativeHermiteNodalRecipe

/-! These public coefficients multiply the Taylor coefficients of F/E_t.
They are computed from the two nodal products, with the original
tapered multiplicity and the actual grid coordinate. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile
open NativeMesh NativePackets NativeCauchy NativeHermiteMachine NativeHermiteMachine.Mesh
  FinitePrecision NativeDfsSchedule.Point.Menu Polynomial Finset
open scoped BigOperators Polynomial Classical
variable {a u M:ℕ}
abbrev h (M u:ℕ):=NativeMesh.height M u
def left (t:Points a u) (j:ℕ):ℤ:=(HermiteInteger.nodal (ints a u) (count (h M u)) t).eval 0*(-ints a u t)^j
def right (t:Points a u) (j:ℕ):ℤ:=HermiteInteger.den (ints a u) (count (h M u)) t*(2:ℤ)^((a+1)*j)
theorem nonzero (t:Points a u) (j:ℕ):right (M:=M) t j≠0:=by
  apply mul_ne_zero _ (pow_ne_zero _ (by decide))
  apply HermiteInteger.den_nonzero
  intro i v eq_;apply NativeMesh.distinct
  change ((ints a u i:ℤ):ℚ)=((ints a u v:ℤ):ℚ);exact_mod_cast eq_
theorem ratio (t:Points a u) (j:Fin (count (h M u) t)):
    coefficient M t j=(left (M:=M) t j.val:ℚ)/(right (M:=M) t j.val:ℚ):=by
  let x:=ints a u;let counters:Points a u→ℕ:=count (h M u)
  have nodes:NativeMesh.value=HermiteInteger.nodes x:=rfl
  unfold coefficient left right
  rw [nodes,HermiteInteger.normalized,eval_mul,eval_C,eval_map]
  have e0 (P:ℤ[X]):P.eval₂ (Int.castRingHom ℚ) 0=((P.eval 0:ℤ):ℚ):=by
    rw [←map_zero (Int.castRingHom ℚ),eval₂_at_apply];rfl
  rw [e0];simp only [HermiteInteger.nodes,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
  change (HermiteInteger.den x counters t:ℚ)⁻¹*(((HermiteInteger.nodal x counters t).eval 0:ℤ):ℚ)*(-(x t:ℚ)/(2:ℚ)^(a+1))^j.val=
    ((((HermiteInteger.nodal x counters t).eval 0:ℤ):ℚ)*(-(x t:ℚ))^j.val)/((HermiteInteger.den x counters t:ℚ)*2^((a+1)*j.val))
  rw [div_pow,pow_mul,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev];ring
theorem scanned (t:Points a u) (j:ℕ):
    let q:=2^(a+1);let n:=orderAt a u (h M u);let k:=number t
    left (M:=M) t j=NativeHermiteMachine.product q k.val (coord a) n 0*(-coord a k.val)^j ∧
    right (M:=M) t j=NativeHermiteMachine.product q k.val (coord a) n (coord a k.val)*(2:ℤ)^((a+1)*j):=by
  let x:=fun j:Fin (2^(a+1))=>coord a j.val;let n:=fun j:Fin (2^(a+1))=>orderAt a u (h M u) j.val
  let k:=number t
  have prod_ (y:ℤ):
      NativeHermiteMachine.product (2^(a+1)) k.val (coord a) (orderAt a u (h M u)) y=
      ∏j∈univ.erase k,(y-x j)^n j:=by
    unfold NativeHermiteMachine.product;rw [←Fin.prod_univ_eq_prod_range]
    rw [←Finset.mul_prod_erase univ _ (Finset.mem_univ k)]
    simp only [ite_true,one_mul];apply Finset.prod_congr rfl;intro j hj
    exact if_neg (fun e=>((Finset.mem_erase.mp hj).1 (Fin.ext e)))
  obtain ⟨num,den⟩:=products t (h M u)
  unfold left right
  dsimp only
  rw [←num,←den,prod_,prod_,node_at]
  simp only [HermiteInteger.nodal,Polynomial.eval_prod,Polynomial.eval_pow,eval_sub,eval_X,eval_C,HermiteInteger.den,zero_sub,ints,x,n,k,node_at,and_self]
end Paper7.NativeRow.PublicFile
#print axioms Paper7.NativeRow.PublicFile.ratio
#print axioms Paper7.NativeRow.PublicFile.scanned
