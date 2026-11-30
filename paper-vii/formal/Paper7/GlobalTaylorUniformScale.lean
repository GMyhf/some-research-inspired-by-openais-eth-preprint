import Paper7.GlobalTaylorBudget
import Paper7.GlobalTaylorOriginal

/-! Explicit polynomial choices for all three uniform source precisions.
The lcm and its valuation come from the exact reached origin operands. -/
noncomputable section
namespace Paper7.GlobalTaylor.UniformScale
open SharedCircuit Dyadic
variable {I:Type}

def cutoff (s d B H:ℕ):ℕ:=(3*s*B)*((2*s)*d)+(2*B+3)*((s+2)*d)+(H+1).size
def scale (s d B H e:ℕ):ℕ:=cutoff s d B H+(d+1)*((2*s)*e)
def width (s d B H e:ℕ):ℕ:=d*scale s d B H e+cutoff s d B H

theorem bounds {s:ℕ} (p:Program (Gate I) s) (d B H:ℕ)
    (small:∀x∈traceData p,x.den≤2^B):
    let D0:=lcmList (traceData p);let e:=padicValNat 2 D0
    0<cutoff s d B H ∧ e≤3*s*B ∧
    (oddPart D0:ℚ)^((2*s)*d)*((K B:ℚ)^((s+2)*d)+(H:ℚ))<(2:ℚ)^cutoff s d B H ∧
    width s d B H e≤d*scale s d B H (3*s*B)+cutoff s d B H:=by
  let D0:=lcmList (traceData p)
  have Dle:D0≤2^(3*s*B):=(lcm_size _ B small).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B (observed_count p)))
  have eval_:padicValNat 2 D0≤3*s*B:=by
    apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
    exact (Nat.le_of_dvd (lcm_pos _) pow_padicValNat_dvd).trans Dle
  have pos:0<(H+1).size:=Nat.size_pos.mpr (by omega)
  refine ⟨by dsimp [cutoff];omega,eval_,?_,?_⟩
  · let E:=(2*s)*d;let j:=(s+2)*d
    have oo:(oddPart D0:ℚ)≤(2:ℚ)^(3*s*B):=by
      exact_mod_cast (Nat.div_le_self D0 (2^padicValNat 2 D0)).trans Dle
    have oo':(oddPart D0:ℚ)^E≤(2:ℚ)^((3*s*B)*E):=by rw [pow_mul (2:ℚ) (3*s*B) E];exact pow_le_pow_left₀ (by positivity) oo _
    have mm:(K B:ℚ)^j=(2:ℚ)^((2*B+3)*j):=by simp [K,pow_mul]
    have hm:1≤(K B:ℚ)^j:=by rw [mm];exact one_le_pow₀ (by decide)
    have tt:(H:ℚ)+1<(2:ℚ)^(H+1).size:=by exact_mod_cast Nat.lt_size_self (H+1)
    change (oddPart D0:ℚ)^E*((K B:ℚ)^j+H)<_
    calc _≤(2:ℚ)^((3*s*B)*E)*((K B:ℚ)^j+H):=mul_le_mul_of_nonneg_right oo' (by positivity)
         _≤(2:ℚ)^((3*s*B)*E)*((K B:ℚ)^j*((H:ℚ)+1)):=by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0≤(H:ℚ) by positivity)]
         _<(2:ℚ)^((3*s*B)*E)*((K B:ℚ)^j*2^(H+1).size):=by gcongr
         _=_:=by rw [mm];unfold cutoff;rw [pow_add,pow_add];ring
  · apply Nat.add_le_add_right;apply Nat.mul_le_mul_left;apply Nat.add_le_add_left
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ eval_)

end Paper7.GlobalTaylor.UniformScale
#print axioms Paper7.GlobalTaylor.UniformScale.bounds
