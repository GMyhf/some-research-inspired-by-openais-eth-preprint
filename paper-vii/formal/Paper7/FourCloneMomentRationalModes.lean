import Paper7.FourCloneMomentProbePolynomials
import Mathlib.Algebra.Ring.GeomSum

/-! An explicit finite geometric inverse for every addressed
crossing denominator, uniformly at all integral probes. The
unramified native word may have zero divisors. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbePolynomials
open FinitePrecision NativeCauchy TruncatedProbeMenu Polynomial
open scoped Polynomial BigOperators
variable {R:Type} [CommRing R] {m:ℕ}
def inverseRow (p:ℕ) (t d:Word m):R[X]:=
  let a:=Ring.inverse (oddGap t d:R);let b:=(slope t d/2:ℕ)
  C a*∑j∈Finset.range p,(C (-a*(b:R))*X)^j
theorem inverse_at (φ:Base→+*R) (p:ℕ) (nil:(2:R)^p=0) (t d:Word m) (apart:t≠d) (z:R):
    (inverseRow p t d).eval (2*z)=Ring.inverse (deltaUnit t d z):=by
  let A:R:=oddGap t d;let u:=Ring.inverse A;let b:R:=((slope t d/2:ℕ):R);let v:=(-u*b)*(2*z)
  have odd:IsUnit A:=by simpa only [map_intCast] using (base_odd _ (oddGap_odd apart)).map φ
  have canc:u*A=1:=Ring.inverse_mul_cancel A odd
  have nil_:v^p=0:=by
    have fact:v=2*((-u*b)*z):=by dsimp only [v];ring
    rw [fact,mul_pow,nil,zero_mul]
  have adj:u*deltaUnit t d z=1-v:=by
    rw [deltaUnit,←multiplied (R:=R) t d apart];change u*(A+b*2*z)=1-v
    unfold v;linear_combination canc
  let S:=∑j∈Finset.range p,v^j
  have total:S*(1-v)=1:=(geom_sum_mul_neg v p).trans (by rw [nil_,sub_zero])
  have inv: u*S=Ring.inverse (deltaUnit t d z):=by
    apply (Ring.eq_mul_inverse_iff_mul_eq _ (1:R) _ (delta_unit φ t d apart nil z)).mpr ?_ |>.trans (one_mul _)
    calc u*S*deltaUnit t d z=S*(u*deltaUnit t d z):=by ring
         _=1:=by rw [adj,total]
  unfold inverseRow;simp only [eval_mul,eval_C,eval_finset_sum,eval_pow,eval_X];exact inv
theorem mode_shape (φ:Base→+*R) (p:ℕ) (nil:(2:R)^p=0) (center t d:Word m) (different:t≠d) (step b:ℕ):
    Shape (fun z:R=>mode center t d step b z):=by
  apply mul (⟨kernel center t d,kernel_at center t d⟩:Shape (fun z:R=>probe R center t d z))
  apply pow;apply mul (constant (step:R))
  exact ⟨inverseRow p t d,inverse_at φ p nil t d different⟩
end Paper7.FourCloneMoment.ProbePolynomials
#print axioms Paper7.FourCloneMoment.ProbePolynomials.inverse_at
#print axioms Paper7.FourCloneMoment.ProbePolynomials.mode_shape
