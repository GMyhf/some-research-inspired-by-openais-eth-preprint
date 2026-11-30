import Paper7.NormalBarrierSparseWalshCIDimensionRate

/-! Arbitrary fixed positive tradeoff, exact original input and the
actual run counter. An arbitrary fixed polynomial charge in the
proved word-scale parameter can be absorbed without changing the
sparsity exponent. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Condenser Parameters CircuitEncoding

set_option maxHeartbeats 1500000 in
theorem fast_weighted (α : ℝ) (αpos : 0<α) (z : ℕ) :
    ∃t:ℕ,0<t ∧ ∃K:ℝ,0<K ∧ ∃e:ℕ,∀(w s:ℕ) (c:Circuit (Fin w)),0<s →
    let v:=(prepare w).width
    let y:=circuitExecution t s c
    (y.2:ℝ)*(shape t v c.gates+1:ℕ)^z≤
      K*(s:ℝ)^(1+α)*(sourceSize w c.gates:ℝ)^e := by
  obtain ⟨t,tp,rate⟩:=near_linear α αpos 128
  let A:ℝ:=(8:ℝ)^(1+α)
  let B:ℝ:=(770:ℝ)^(6*(t+1))
  let C:ℝ:=(10:ℝ)^8*(seedConst t+30:ℕ)^(12+z)
  refine ⟨t,tp,A*B*C,by dsimp [A,B,C];positivity,12*(t+1)+exponent t*(12+z),?_⟩
  intro w s c sp
  let v:=(prepare w).width
  let k:=min s (2^v)
  let P:=sourceSize w c.gates
  let S:=shape t v c.gates+1
  let N:=bins t 128 v k
  have step:=circuit_bound t s c tp sp
  have baseNat:(circuitExecution t s c).2*S^z≤N*(10^8*S^(12+z)) := by
    have h:=Nat.mul_le_mul_right (S^z) step
    change (circuitExecution t s c).2*S^z≤(N*(10^8*S^12))*S^z at h
    exact h.trans_eq (by rw [pow_add];ring)
  have sc:(circuitExecution t s c).2 * (S:ℝ)^z≤(N:ℝ)*(10^8*(S:ℝ)^(12+z)) := by exact_mod_cast baseNat
  have wmax:v≤w+1:=(prepared (predicate c)).2.2.1
  have p1:1≤P:=by dsimp [P,sourceSize];omega
  have ss:S≤(seedConst t+30)*P^exponent t:=source_shape t w c.gates v wmax
  have spow: (S:ℝ)^(12+z)≤(seedConst t+30:ℕ)^(12+z)*(P:ℝ)^(exponent t*(12+z)) := by
    have h:=Nat.pow_le_pow_left ss (12+z);rw [mul_pow,←pow_mul] at h;exact_mod_cast h
  have tail_:(10:ℝ)^8*(S:ℝ)^(12+z)≤C*(P:ℝ)^(exponent t*(12+z)) := by
    exact (mul_le_mul_of_nonneg_left spow (by positivity : (0:ℝ)≤10^8)).trans_eq (by dsimp [C];ring)
  have qq:1≤(q t 128 v)^2:=Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  have rows:N≤N*(q t 128 v)^2:=Nat.le_mul_of_pos_right _ (by omega)
  have raw:= (show (N:ℝ)≤(bins t 128 v k:ℝ)*(q t 128 v:ℝ)^2 by exact_mod_cast rows).trans
    (rate v k (lt_min sp (Nat.two_pow_pos _)) (min_le_right ..))
  have ks:(k:ℝ)^(1+α)≤(s:ℝ)^(1+α):=Real.rpow_le_rpow (by positivity) (by exact_mod_cast (min_le_left s (2^v))) (by positivity)
  have v4:v+4≤P:=by dsimp [P,sourceSize];omega
  have sq:=Nat.pow_le_pow_left v4 2
  have one:1≤P^2:=Nat.one_le_pow _ _ (by omega)
  have small:2*budget 128 v≤770*P^2:=by unfold budget;nlinarith only [one,sq]
  have pow_:=Nat.pow_le_pow_left small (6*(t+1))
  conv at pow_ => rhs;rw [mul_pow,←pow_mul,show 2*(6*(t+1))=12*(t+1) by ring]
  have realp:(2*(budget 128 v:ℝ))^(6*(t+1))≤B*(P:ℝ)^(12*(t+1)):=by dsimp [B];exact_mod_cast pow_
  have grids : (N:ℝ)≤(A*(s:ℝ)^(1+α))*(B*(P:ℝ)^(12*(t+1))) := by
    have aplus:0≤A:=by dsimp [A];positivity
    have lhs:A*(k:ℝ)^(1+α)≤A*(s:ℝ)^(1+α):=mul_le_mul_of_nonneg_left ks aplus
    have rplus:0≤(2*(budget 128 v:ℝ))^(6*(t+1)):=pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg (budget 128 v))) _
    have lplus:0≤A*(s:ℝ)^(1+α):=mul_nonneg aplus (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact raw.trans (mul_le_mul lhs realp rplus lplus)
  have nnA:0≤A:=Real.rpow_nonneg (by norm_num) _
  have nnB:0≤B:=pow_nonneg (by norm_num) _
  have lnon:0≤(10:ℝ)^8*(S:ℝ)^(12+z):=mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg S) _)
  have rnon:0≤(A*(s:ℝ)^(1+α))*(B*(P:ℝ)^(12*(t+1))):=
    mul_nonneg (mul_nonneg nnA (Real.rpow_nonneg (Nat.cast_nonneg s) _)) (mul_nonneg nnB (pow_nonneg (Nat.cast_nonneg P) _))
  have result_:=sc.trans (mul_le_mul grids tail_ lnon rnon)
  change (circuitExecution t s c).2*(S:ℝ)^z≤A*B*C*(s:ℝ)^(1+α)*(P:ℝ)^_
  rw [pow_add];exact result_.trans_eq (by ring)

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.fast_weighted
