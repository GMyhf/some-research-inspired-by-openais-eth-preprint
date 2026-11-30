import Paper7.AlgebraHermiteBasis

/-! A division-free integer formula for the heterogeneous Hermite
origin row. The final rational pair has one public, nonzero integer
denominator. All polynomial work can be truncated at the local order. -/

namespace Paper7.HermiteInteger

open Polynomial Finset
open scoped Polynomial BigOperators
attribute [local instance] Classical.propDecidable

variable {I:Type} [Fintype I] [DecidableEq I] (x:I→ℤ) (n:I→ℕ)

noncomputable def nodal (i:I) : ℤ[X] := ∏h∈univ.erase i,(X-C (x h))^(n h)
def den (i:I) : ℤ := ∏h∈univ.erase i,(x i-x h)^(n h)
noncomputable def centered (i:I) : ℤ[X] := (nodal x n i).comp (C (x i)+X)
noncomputable def errorPoly (i:I) : ℤ[X] := C (den x n i)-centered x n i

noncomputable def integerSum (i:I) : ℤ[X] :=
  ∑q∈range (n i),C ((den x n i)^(n i-q))*(errorPoly x n i)^q

noncomputable def numerator (i:I) (j:ℕ) : ℤ :=
  (nodal x n i).eval 0*(NativeBasis.cut (n i) (X^j*integerSum x n i)).eval (-x i)

def denominator (i:I) := (den x n i)^(n i+1)

abbrev nodes (x:I→ℤ) := fun i=>(x i:ℚ)

omit [Fintype I] [DecidableEq I] in
theorem injective (hx:Function.Injective x) : Function.Injective (nodes x) :=
  fun _ _ eq=>hx (Int.cast_injective eq)

theorem den_nonzero (hx:Function.Injective x) (i:I) : den x n i≠0 :=
  prod_ne_zero_iff.mpr (fun _ hmem=>pow_ne_zero _ (sub_ne_zero.mpr (fun eq=>(mem_erase.mp hmem).1 (hx eq).symm)))

local notation "rat" => Polynomial.map (Int.castRingHom ℚ)

theorem normalized (i:I) : NativeBasis.mask (nodes x) n i=C ((den x n i:ℚ)⁻¹)*rat (nodal x n i) := by
  classical
  simp only [NativeBasis.mask,NativeBasis.factor,nodes,nodal,den,mul_pow,prod_mul_distrib,Polynomial.map_prod,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_C,map_X,Int.cast_prod,Int.cast_pow,Int.cast_sub,
    ←map_pow,←map_prod,Int.coe_castRingHom]
  congr 2
  simp only [inv_pow,Finset.prod_inv_distrib]

theorem chart (i:I) :
    (NativeBasis.mask (nodes x) n i).comp (NativeBasis.forward (nodes x) i 1)=
      C ((den x n i:ℚ)⁻¹)*rat (centered x n i) := by
  rw [normalized,mul_comp,C_comp,centered,map_comp]
  simp [NativeBasis.forward,nodes]

theorem clear_sum (hx:Function.Injective x) (i:I) :
    rat (integerSum x n i)=C ((den x n i:ℚ)^(n i))*
      NativeBasis.reciprocal ((NativeBasis.mask (nodes x) n i).comp (NativeBasis.forward (nodes x) i 1)) (n i) := by
  let d:ℚ:=den x n i
  have nz:d≠0:=by dsimp only [d];exact_mod_cast den_nonzero x n hx i
  let E:=rat (errorPoly x n i)
  have err : 1-(NativeBasis.mask (nodes x) n i).comp (NativeBasis.forward (nodes x) i 1)=C d⁻¹*E := by
    rw [chart];change _=C d⁻¹*rat (C (den x n i)-centered x n i)
    erw [Polynomial.map_sub,Polynomial.map_C,mul_sub,←map_mul]
    change 1-C d⁻¹*_=C (d⁻¹*d)-_;rw [inv_mul_cancel₀ nz,map_one]
  erw [NativeBasis.reciprocal,integerSum,Polynomial.map_sum,mul_sum]
  apply sum_congr rfl;intro q hq
  change rat (C ((den x n i)^(n i-q))*errorPoly x n i^q)=_
  erw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,err,mul_pow,←mul_assoc,←map_pow,←map_mul]
  congr 1
  apply congrArg (C:ℚ→+*ℚ[X])
  change ((den x n i^(n i-q):ℤ):ℚ)=d^(n i)*(d⁻¹)^q
  rw [Int.cast_pow,inv_pow,←div_eq_mul_inv,eq_div_iff (pow_ne_zero q nz),←pow_add,Nat.sub_add_cancel (mem_range.mp hq).le]

theorem clear_weight (hx:Function.Injective x) (i:I) (j:Fin (n i)) :
    NativeHermite.weight (nodes x) (injective x hx) n i j=
      (numerator x n i j.val:ℚ)/(denominator x n i:ℚ) := by
  let d:ℚ:=den x n i
  have nz:d≠0:=by dsimp only [d];exact_mod_cast den_nonzero x n hx i
  have w:=NativeBasis.origin_weight (nodes x) (injective x hx) n i 1 one_ne_zero j
  rw [one_pow,div_one,NativeBasis.basis,NativeBasis.localPiece,eval_mul,eval_comp] at w
  have c : rat (NativeBasis.cut (n i) (X^j.val*integerSum x n i))=
      C (d^(n i))*NativeBasis.cut (n i)
        (X^j.val*NativeBasis.reciprocal ((NativeBasis.mask (nodes x) n i).comp (NativeBasis.forward (nodes x) i 1)) (n i)) := by
    erw [NativeBasis.cut,map_modByMonic (Int.castRingHom ℚ) ((monic_X).pow _),Polynomial.map_mul,Polynomial.map_pow,map_X,
      clear_sum x n hx i,mul_left_comm,←smul_eq_C_mul,smul_modByMonic,smul_eq_C_mul,NativeBasis.cut,Polynomial.map_pow,map_X]
  have num : (numerator x n i j.val:ℚ)=
      (rat (nodal x n i)).eval 0*d^(n i)*
        (NativeBasis.cut (n i) (X^j.val*NativeBasis.reciprocal ((NativeBasis.mask (nodes x) n i).comp
          (NativeBasis.forward (nodes x) i 1)) (n i))).eval (-(x i:ℚ)) := by
    simp only [numerator,Int.cast_mul]
    have ev (P:ℤ[X]) (z:ℤ) : ((P.eval z:ℤ):ℚ)=(rat P).eval (z:ℚ):=by
      rw [eval_map];exact (eval₂_at_apply (p:=P) (Int.castRingHom ℚ) z).symm
    rw [ev,ev,c,eval_mul,eval_C,Int.cast_neg,Int.cast_zero];ring
  have at0:(NativeBasis.mask (nodes x) n i).eval 0=d⁻¹*(rat (nodal x n i)).eval 0:=by
    rw [normalized,eval_mul,eval_C]
  rw [w,at0,NativeBasis.backward,nodes]
  simp only [inv_one,map_one,one_mul,eval_sub,eval_X,eval_C,zero_sub]
  rw [num,denominator,Int.cast_pow]
  change d⁻¹*_*_=_/d^(n i+1)
  field_simp [nz,pow_succ];ring

theorem main_weight (x:I→ℤ) (hx:Function.Injective x) (J:ℕ) (i:I) (j:Fin J) :
    MainHermite.weight (nodes x) (injective x hx) J i j=(numerator x (fun _=>J) i j.val:ℚ)/
      (denominator x (fun _=>J) i:ℚ) := clear_weight x (fun _=>J) hx i j

#print axioms clear_weight
#print axioms main_weight

end Paper7.HermiteInteger
