import Paper7.NativeHermiteMeshFile
import Paper7.AlgebraPrecisionBudget

namespace Paper7.NativeHermiteMachine.Mesh
open NativeDfsSchedule.Point.Menu NativeMesh HermiteEmitter NativeBinary NativeCauchy FinitePrecision

theorem grid_height (a q:ℕ) (hit:q<2^(a+1)):|coord a q|≤(2:ℤ)^a:=by
  rw [coord,abs_le];have hi:((q:ℕ):ℤ)<((2^a:ℕ):ℤ)*2:=by rw [pow_succ] at hit;exact_mod_cast hit
  have p:((2^a:ℕ):ℤ)=(2:ℤ)^a:=by push_cast;rfl
  rw [←p];constructor <;>omega

noncomputable def pair (h:ℕ) (t:Points a u) (j:ℕ):ℤ×ℤ:=
  (HermiteInteger.numerator (ints a u) (count h) t j,HermiteInteger.denominator (ints a u) (count h) t)

theorem emitted (h:ℕ) (t:Points a u) (j:ℕ):
    emit (atFin (2^(a+1)) (coord a)) (atFin (2^(a+1)) (orderAt a u h)) (number t) j=pair h t j:=
  (emit_pair ..).trans (integer_pair t h j)

theorem original_row (E:ℕ) (t:Points a u) (j:Fin (count (height E u) t)):
    let out:=pair (height E u) t j.val;let k:=(a+1)*j.val
    out.2*2^k≠0 ∧ NativeBudget.activeRow E t j=(out.1:ℚ)/((out.2*2^k:ℤ):ℚ):=by
  let h:=height E u;let xs:=ints a u
  have distinct_:Function.Injective xs:=fun q p eq=>NativeMesh.distinct (by exact congrArg (fun z:ℤ=>(z:ℚ)) eq)
  have weight:=HermiteInteger.clear_weight xs (count h) distinct_ t j
  change NativeHermite.weight value distinct (count h) t j=((pair h t j.val).1:ℚ)/((pair h t j.val).2:ℚ) at weight
  dsimp only
  have nz:(pair h t j.val).2≠0:=pow_ne_zero _ (HermiteInteger.den_nonzero xs (count h) distinct_ t)
  refine ⟨mul_ne_zero nz (pow_ne_zero _ (by decide: (2:ℤ)≠0)),?_⟩
  rw [NativeBudget.activeRow,weight,period,←pow_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_div]
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.original_row
