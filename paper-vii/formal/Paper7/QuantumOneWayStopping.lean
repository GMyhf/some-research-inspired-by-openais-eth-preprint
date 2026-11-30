import Paper7.QuantumOneWayBorn

/-! Almost-sure halting on the genuine single random stream. On
finite input prefixes the failure mass of the uncapped execution is
dominated by the actual largest local-depth event. -/
noncomputable section
namespace Paper7.QuantumOneWay
open QuantumSurd QuantumDyadic QuantumSampler QuantumCircuit Filter Topology
open QuantumFrontier (Basis)
theorem failure (F:QuantumSampler.Tree n) (ok:Nonnegative F) (pos:0<value (QuantumSampler.total F)) (t k:ℕ) (room:n*t≤k):
    0≤avg k (fun w=>miss (run F w)) ∧ avg k (fun w=>miss (run F w))≤min 1 ((n:ℝ)*(1/2:ℝ)^t):=by
  have nonneg (o:Option (Bits n)):0≤miss o:=by cases o <;>simp [miss]
  have upper (w:List Bool):miss (run F w)≤miss (stream t F w):=by
    cases eq:stream t F w with
    | none=>cases run F w <;>simp [miss]
    | some y=>rw [retained F t w y eq]
  constructor
  · have zero_:=avg_le k (fun _=>0) (fun w=>miss (run F w)) (fun _=>nonneg _);simpa only [constant] using zero_
  · have h:=avg_le k _ _ upper
    rw [exhausted F t k room,←QuantumSampler.actual] at h
    exact h.trans (QuantumSampler.tail F ok pos t)
theorem almost_sure (gs:List (Gate n)) (x:Basis n):
    Tendsto (fun k=>avg k (fun w=>miss ((controller (QuantumOutputs.query gs x) n [] (QuantumOutputs.initial gs) w).2)))
      atTop (𝓝 0):=by
  simp_rw [(original gs x _).2]
  let c:=fun k:ℕ=>k/(n+1)
  have grows:Tendsto c atTop atTop:=le_of_eq (map_div_atTop_eq_nat _ (Nat.succ_pos _))
  have h (k:ℕ):n*c k≤k:=(Nat.mul_le_mul_right (c k) (Nat.le_succ n)).trans (Nat.mul_div_le k _)
  have pos:0<value (QuantumSampler.total (QuantumOutputs.source gs x)):=by rw [QuantumOutputs.orig_height];positivity
  have law:=fun k=>failure (QuantumOutputs.source gs x) (QuantumOutputs.positive_ gs x) pos (c k) k (h k)
  apply squeeze_zero (fun k=>(law k).1) (fun k=>(law k).2.trans (min_le_right ..))
  simpa only [mul_zero] using (tendsto_const_nhds (x:=(n:ℝ))).mul
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)<1)).comp grows)
#print axioms almost_sure
end Paper7.QuantumOneWay
end
