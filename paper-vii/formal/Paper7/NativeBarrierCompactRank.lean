import Paper7.NativeBarrierCompactBounds
import Paper7.NativeBarrierObserved
import Paper7.MainLayoutParameters

namespace Paper7.NativeBarrierCompact
open NativeBarrierFamily NativeBarrierGeometry NativeBarrier Filter
open scoped Topology

theorem superpolynomial (A d:ℕ):∃H:ℕ,∀i:Input_,H≤ i.1.h→A*(file i).length^d<CanonicalLift.q i.1.h:=by
  let e:=3*d
  let C:=A*30^d*2^e
  obtain ⟨H,large⟩:=eventually_atTop.mp
    ((MainLayout.power_vs_exp (C+1) e).and (eventually_ge_atTop 1))
  refine ⟨H,?_⟩
  intro i enough
  obtain ⟨exp_,positive⟩:=large i.1.h enough
  have next_:i.1.h+1≤2*i.1.h:=by omega
  have positive_power:0< i.1.h^e:=Nat.pow_pos positive
  have top:C*i.1.h^e<2^i.1.h:=by nlinarith
  apply lt_of_le_of_lt ?_ top
  calc
    A*(file i).length^d≤A*(30*(i.1.h+1)^3)^d:=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left (polynomial_length i) d)
    _=(A*30^d)*(i.1.h+1)^e:=by unfold e;rw [mul_pow,←pow_mul];ring
    _≤(A*30^d)*(2*i.1.h)^e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left next_ e)
    _=C*i.1.h^e:=by unfold C;rw [mul_pow];ring

theorem high_rank {R K:Type} [CommRing R] [Field K] (A d:ℕ):
    ∃H:ℕ,∀i:Input_,H≤ i.1.h→
      ∀_w:AlgebraCapacity.CoefficientWord R K (precision i.1.h+1),
      ∀_φ:TruncatedProbeMenu.Base→+*R,∀k:ℕ,
      Filtered.Factors (observed (R:=R) (NativeBarrierCode.gamma (arity i.1)) (reserve i.1.h i.1.large)) k→
        A*(file i).length^d<k:=by
  obtain ⟨H,dominates⟩:=superpolynomial A d
  refine ⟨H,?_⟩
  intro i large w φ k factor
  have least:=observed_rank (NativeBarrierCode.gamma (arity i.1)) (reserve i.1.h i.1.large) w φ
  have rank_:registerWidth i.1.h (precision i.1.h+1)=CanonicalLift.q i.1.h:=
    (register_jump i.1.h).2 _ (Nat.lt_succ_self _)
  rw [rank_] at least
  exact (dominates i large).trans_le (least.2 factor)

end Paper7.NativeBarrierCompact
#print axioms Paper7.NativeBarrierCompact.high_rank
