import Paper7.QuantumOneWayMass
import Paper7.QuantumOneWayReader

/-! Finite prefixes of a single forward-only stream determine the
original Born event probabilities. The cap used in the estimate is
only an analysis parameter; the controller itself has no cap. -/
noncomputable section
namespace Paper7.QuantumOneWay
open QuantumSurd QuantumDyadic QuantumSampler QuantumCircuit Filter Topology
open QuantumFrontier (Basis)
theorem limit (F:QuantumSampler.Tree n) (ok:Nonnegative F) (pos:0<value (QuantumSampler.total F)) (y:Bits n):
    Tendsto (fun k=>avg k (fun w=>payoff y (run F w))) atTop
      (𝓝 (value (weight F y)/value (QuantumSampler.total F))):=by
  let c:=fun k:ℕ=>k/(n+1)
  have grows:Tendsto c atTop atTop:=le_of_eq (map_div_atTop_eq_nat (n+1) (Nat.succ_pos _))
  have h (k:ℕ):n*c k≤k:=(Nat.mul_le_mul_right (c k) (Nat.le_succ n)).trans (Nat.mul_div_le k (n+1))
  have lower:∀k,massAt (c k) F y≤avg k (fun w=>payoff y (run F w)):=fun k=>(tight F ok pos (c k) k (h k) y).1
  have upper:∀k,avg k (fun w=>payoff y (run F w))≤massAt (c k) F y+n*(1/2:ℝ)^(c k):=fun k=>
    (tight F ok pos (c k) k (h k) y).2.trans (add_le_add_left (min_le_right ..) _)
  have bounded:=(distribution F ok pos y).comp grows
  have tail_:Tendsto (fun k=>n*(1/2:ℝ)^(c k)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(n:ℝ))).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)<1)).comp grows)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le bounded (by simpa only [add_zero] using bounded.add tail_) lower upper
theorem born (gs:List (Gate n)) (x:Basis n) (y:Bits n):
    Tendsto (fun k=>avg k (fun w=>payoff y ((controller (QuantumOutputs.query gs x) n [] (QuantumOutputs.initial gs) w).2)))
      atTop (𝓝 (QuantumMarginal.prob gs x (QuantumOutputs.bits n y))):=by
  simp_rw [(original gs x _).2]
  have positive:0<value (QuantumSampler.total (QuantumOutputs.source gs x)):=by rw [QuantumOutputs.orig_height];positivity
  have law:=limit (QuantumOutputs.source gs x) (QuantumOutputs.positive_ gs x) positive y
  rw [QuantumOutputs.orig_height,show weight (QuantumOutputs.source gs x) y=QuantumOutputs.coefficient gs x y from QuantumOutputs.leaves _ _ _,
    QuantumOutputs.coeff,mul_div_cancel_left₀ _ (by positivity)] at law
  exact law
#print axioms born
end Paper7.QuantumOneWay
end
