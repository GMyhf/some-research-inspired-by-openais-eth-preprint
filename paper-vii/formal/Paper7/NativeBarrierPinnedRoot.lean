import Paper7.NativeBarrierHost
import Paper7.AlgebraCanonicalRanks

namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork SourceSeats Finset AlgebraCapacity CanonicalLift
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I R K:Type} [Fintype I] [CommRing R] [CommRing K] {k r b:ℕ}
variable (γ:Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool) (T:(I→Bool)→R)

theorem original_parity (φ:R→+*K) (two:(2:K)=0):
    φ (contraction (Netw γ copies switch T))=φ (T (fun _=>false)):=by
  rw [original,map_sum]
  have terms (x:I→Bool):φ (T x*(∏i,if x i then (if switch i then (2:R) else 0) else 1))=
      φ (T x)*∏i,if x i then (0:K) else 1:=by
    rw [map_mul,map_prod]
    congr 1
    apply prod_congr rfl
    intro i _
    cases x i <;> cases switch i <;> simp [map_ofNat,two]
  simp_rw [terms]
  rw [sum_eq_single (fun _=>false)]
  · simp
  · intro x _ notzero
    obtain ⟨i,yes⟩:∃i,x i=true:=by
      by_contra! no
      apply notzero
      funext i
      cases e:x i
      · rfl
      · exact (no i e).elim
    have product:(∏i,if x i then (0:K) else 1)=0:=prod_eq_zero (mem_univ i) (by rw [yes];rfl)
    rw [product,mul_zero]
  · simp

end Paper7.NativeBarrierHost

namespace Paper7.NativeBarrier
open AlgebraCapacity CanonicalLift
variable {R K:Type} [CommRing R] [Field K] {p:ℕ}

theorem exact_height (w:CoefficientWord R K p) (n:ℕ) (small:n<p) (u:R) (odd:w.red u=1):
    (2:R)^n∣(2:R)^n*u ∧ ¬(2:R)^(n+1)∣(2:R)^n*u:=by
  refine ⟨dvd_mul_right _ _,?_⟩
  rintro ⟨v,equal⟩
  have unit:IsUnit (u-2*v):=by
    apply coefficient_detect w
    rw [map_sub,map_mul,map_ofNat,coefficient_two w,zero_mul,sub_zero,odd]
    exact one_ne_zero
  have zero:(2:R)^n*(u-2*v)=0:=by
    calc
      _=(2:R)^n*u-(2:R)^(n+1)*v:=by rw [pow_succ];ring
      _=0:=sub_eq_zero.mpr equal
  have power:(2:R)^n=0:=unit.mul_left_injective (by simpa only [zero_mul] using zero)
  exact ((coefficient_visible w n).mpr small) power

end Paper7.NativeBarrier
#print axioms Paper7.NativeBarrierHost.original_parity
#print axioms Paper7.NativeBarrier.exact_height
