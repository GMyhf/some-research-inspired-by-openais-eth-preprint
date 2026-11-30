import Paper7.WilliamsCertificateWitness
import Paper7.WilliamsAddressRates

namespace Paper7.WilliamsCertificate
open CircuitLanguages CircuitLanguages.Preparation.CountCompiler.ExactWidth ReductionLanguages Filter
theorem widthBounds (A n:ℕ) (pos:0<A):n+1≤width A n ∧ 2≤width A n ∧ width A n≤(2*A+3)*(n+1):=by
  have h:=Nat.le_mul_of_pos_left (n+1) pos;unfold width;refine ⟨?_,?_,?_⟩ <;>nlinarith
theorem polynomialFit (A:ℕ) (pos:0<A) (F:ℕ→ℕ) (fee:PolyBound F):
    ∃k:ℕ,∀n:ℕ,F n≤width A n^k:=by
  obtain ⟨c,d,cap⟩:=fee;refine ⟨c+d,?_⟩;intro n;obtain ⟨low,two,_⟩:=widthBounds A n pos
  rw [pow_add];apply (cap n).trans (Nat.mul_le_mul _ (Nat.pow_le_pow_left low d))
  exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two c))
theorem eventualFee (A:ℕ) (pos:0<A) (f:ℕ→ℕ) (small:Sublinear f) (F T:ℕ→ℕ) (fp:PolyBound F)
    (fee:∀n,T n≤F n*2^(f (width A n))):∀ᶠn:ℕ in atTop,T n≤2^n:=by
  obtain ⟨c,d,bound⟩:=fp
  obtain ⟨δ,dp,addressed⟩:=CircuitWilliams.addresses (2*A+3) 1 (by norm_num)
  obtain ⟨N,cap⟩:=eventually_atTop.mp (arbitrary_fee c d 1 f small δ dp)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n high one
  obtain ⟨lo,_,hi⟩:=widthBounds A n pos;let w:=width A n
  have sol:=cap w ((high.trans (Nat.le_succ n)).trans lo)
  have grow:F n≤c*(w^1+1)^d:=(bound n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [pow_one];omega) _))
  have raw:T n≤c*(w^1+1)^d*2^(f w):=(fee n).trans (Nat.mul_le_mul_right _ grow)
  have num:(T n:ℝ)≤(2:ℝ)^(δ*w):=(show (T n:ℝ)≤(c*(w^1+1)^d*2^(f w):ℕ) by exact_mod_cast raw).trans sol
  have final_:δ*w≤(n:ℝ):=by simpa only [one_mul] using addressed n one w hi
  have value:=(num.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) final_))
  rw [Real.rpow_natCast] at value;exact_mod_cast value

def fullFee (setup S cost:ℕ→ℕ) (K e A:ℕ) (f:ℕ→ℕ) (n:ℕ):ℕ:=
  setup n+1+(2*S n+2+1)+(cost n+1+K*(cost n+1)^e*2^(f (width A n))+5)
theorem full_eventual (A:ℕ) (pos:0<A) (f:ℕ→ℕ) (small:Sublinear f) (K e:ℕ)
    (setup S cost:ℕ→ℕ) (h:PolyBound setup) (g:PolyBound S) (c:PolyBound cost):
    ∀ᶠn:ℕ in atTop,fullFee setup S cost K e A f n≤2^n:=by
  let D:=fun n=>setup n+1+(2*S n+2+1)+(cost n+1+K*(cost n+1)^e+5)
  have poly:PolyBound D:=by
    unfold D
    repeat' first|exact h|exact g|exact c|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  apply eventualFee A pos f small D _ poly;intro n
  let a:=setup n+1+(2*S n+2+1)+(cost n+1)+5;let b:=K*(cost n+1)^e;let z:=2^(f (width A n))
  have lo:a≤a*z:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have pay:a+b*z≤(a+b)*z:=by rw [Nat.add_mul];omega
  convert pay using 1 <;>dsimp only [fullFee,D,a,b,z] <;>ring
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.full_eventual
