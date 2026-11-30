import Paper7.PrecisionTransportPublicCoefficients
import Paper7.NativeHermiteCoefficientRegisters

/-! The finite reciprocal in the widened quotient jet is the printed
truncated geometric series. Each of its coefficients has this actual
integer pair, with its precisely known dyadic rescaling. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Reciprocal
open NativeMesh NativeCauchy NativeChart TruncatedProbeMenu NativeHermiteMachine NativeHermiteMachine.Mesh
  NativeDfsSchedule.Point.Menu HermiteEmitter Polynomial Finset
open scoped Classical Polynomial BigOperators
def scalar (t:Points a u) (H r:ℕ):Base:=(NativeBasis.reciprocal (localMask t H) (count H t)).coeff r
def num (t:Points a u) (H r:ℕ):ℤ:=(HermiteInteger.integerSum (ints a u) (count H) t).coeff r
def den (t:Points a u) (H:ℕ):ℤ:=(HermiteInteger.den (ints a u) (count H) t)^(count H t)
theorem nz (t:Points a u) (H:ℕ):den t H≠0:=by
  apply pow_ne_zero;apply HermiteInteger.den_nonzero;intro i j eq_
  apply NativeMesh.distinct;exact congrArg (fun z:ℤ=>(z:ℚ)) eq_
theorem composed {R:Type} [CommRing R] (P Q:R[X]) (n:ℕ):
    (NativeBasis.reciprocal P n).comp Q=NativeBasis.reciprocal (P.comp Q) n:=by
  simp only [NativeBasis.reciprocal,Polynomial.sum_comp,pow_comp,sub_comp,one_comp]
theorem mapped {R T:Type} [CommRing R] [CommRing T] (φ:R→+*T) (P:R[X]) (n:ℕ):
    (NativeBasis.reciprocal P n).map φ=NativeBasis.reciprocal (P.map φ) n:=by
  simp only [NativeBasis.reciprocal,Polynomial.map_sum,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one]
theorem exact_pair (t:Points a u) (H r:ℕ):
    rationalMap (scalar t H r)=2^((a+1)*r)*((num t H r:ℚ)/(den t H:ℚ)):=by
  let n:Points a u→ℕ:=count H;let m:=n t;let x:=ints a u;let d:=HermiteInteger.den x n t
  let E:=NativeBasis.mask NativeMesh.value n t;let f:=NativeBasis.forward NativeMesh.value t 1
  let Λ:=period a;let G:=NativeBasis.reciprocal (E.comp f) m
  have dist:Function.Injective x:=by intro i j eq_;exact distinct (congrArg (fun z:ℤ=>(z:ℚ)) eq_)
  have zn:(d:ℚ)^m≠0:=pow_ne_zero _ (by exact_mod_cast HermiteInteger.den_nonzero x n dist t)
  have def_ : f.comp (C Λ*X)=NativeBasis.forward NativeMesh.value t Λ:=by
    dsimp only [f,NativeBasis.forward];rw [add_comp,C_comp,mul_comp,C_comp,X_comp,map_one,one_mul]
  have same:(NativeBasis.reciprocal (localMask t H) m).map rationalMap=G.comp (C Λ*X):=by
    rw [mapped,NativeChart.chart,composed,Polynomial.comp_assoc,def_]
  have one:=congrArg (fun P:ℚ[X]=>P.coeff r) (HermiteInteger.clear_sum x n dist t)
  have math:((num t H r:ℤ):ℚ)=(d:ℚ)^m*G.coeff r:=by
    simpa only [num,coeff_map,Int.coe_castRingHom,coeff_C_mul] using one
  have raw:(G.coeff r)=((num t H r:ℚ)/(den t H:ℚ)):=by
    rw [den,Int.cast_pow];apply (eq_div_iff zn).mpr
    exact (mul_comm _ _).trans math.symm
  change rationalMap ((NativeBasis.reciprocal (localMask t H) m).coeff r)=_
  rw [←coeff_map,same,comp_C_mul_X_coeff,raw]
  change _*((2:ℚ)^(a+1))^r=_
  rw [←pow_mul,mul_comm]
theorem grid (t:Points a u) (H r:ℕ):
    let Q:=2^(a+1);let x:=atFin Q (coord a);let n:=atFin Q (orderAt a u H);let i:=number t
    (localExpr x n i 0).poly.coeff r=num t H r ∧ (HermiteInteger.den x n i)^(n i)=den t H:=by
  intro Q x n i
  obtain ⟨nd,d⟩:=products t H
  have o:n i=count H t:=chosen_order H t;have nt:x i=ints a u t:=node_at t
  change HermiteInteger.nodal x n i=_ at nd
  change HermiteInteger.den x n i=_ at d
  constructor
  · rw [localExpr,Expr.poly,Expr.poly_power,Expr.poly,pow_zero,one_mul,sum_poly]
    simp only [num,HermiteInteger.integerSum,HermiteInteger.errorPoly,HermiteInteger.centered,o,d,nd,nt]
  · rw [d,o];rfl
theorem piece_coeff (t:Points a u) (H j r:ℕ) (room:r<count H t):
    (piece t H j).coeff r=if j≤r then scalar t H (r-j) else 0:=by
  unfold piece NativeBasis.cut
  rw [modByMonic_eq_sub_mul_div _ (monic_X.pow _),coeff_sub,
    coeff_X_pow_mul' _ (count H t) r,if_neg (Nat.not_le_of_lt room),sub_zero,coeff_X_pow_mul']
  rfl
end Paper7.NativeRow.PublicFile.Reciprocal
#print axioms Paper7.NativeRow.PublicFile.Reciprocal.exact_pair
#print axioms Paper7.NativeRow.PublicFile.Reciprocal.piece_coeff
