import Paper7.ReductionLanguageCalls
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Reserve a positive exponent margin before absorbing constants,
polynomial work, and real machine-call composition. The chosen algorithm
may depend on the fixed target exponent. -/
namespace Paper7.ReductionLanguages
open Filter Asymptotics ReductionCalls

theorem powers_small {a b : ℝ} (h : a<b) :
    (fun N : ℕ=>(N:ℝ)^a) =o[atTop] (fun N=>(N:ℝ)^b) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have pos:0<(N:ℝ):=by exact_mod_cast Nat.lt_of_succ_le hN
    exact fun no=>(ne_of_gt (Real.rpow_pos_of_pos pos b) no).elim
  · have zero:=(tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    refine zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have pos:0<(N:ℝ):=by exact_mod_cast Nat.lt_of_succ_le hN
    change (N:ℝ)^(-(b-a))=(N:ℝ)^a/(N:ℝ)^b
    rw [show -(b-a)=a-b by ring,Real.rpow_sub pos]

theorem constant_power (C ε : ℝ) (positive : 0<ε) :
    (fun _ : ℕ=>C) =o[atTop] (fun N=>(N:ℝ)^ε) := by
  simpa only [Function.comp_apply,id_eq] using
    (isLittleO_const_id_atTop C).comp_tendsto
      ((tendsto_rpow_atTop positive).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem nonnegative_part {f g target : ℕ→ℝ}
    (small : g =o[atTop] target) (positive : ∀ᶠN in atTop,0≤f N)
    (bound : ∀ᶠN in atTop,f N≤g N) : f =o[atTop] target := by
  apply IsBigO.trans_isLittleO (g:=g) ?_ small
  apply IsBigO.of_bound 1
  filter_upwards [positive,bound] with N pos le
  simp only [Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg (pos.trans le),one_mul]
  exact le

theorem log_length_power (ε : ℝ) (positive : 0<ε) :
    (fun N : ℕ=>Real.log ((N:ℝ)+1)) =o[atTop] (fun N=>(N:ℝ)^ε) := by
  have logs:= (isLittleO_log_rpow_atTop positive).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply nonnegative_part ((constant_power (Real.log 2) ε positive).add logs)
  · exact Eventually.of_forall (fun N=>Real.log_nonneg (by
      have n:0≤(N:ℝ):=Nat.cast_nonneg N;linarith))
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have one:1≤(N:ℝ):=by exact_mod_cast hN
    have bound:=Real.log_le_log (by positivity : 0<(N:ℝ)+1)
      (show (N:ℝ)+1≤2*N by linarith)
    simpa only [Function.comp_apply,Real.log_mul (by norm_num : (2:ℝ)≠0) (by linarith : (N:ℝ)≠0)] using bound

theorem price_power {rate : ℕ→ℝ} {cost : ℕ→ℕ} (ε : ℝ) (positive : 0<ε)
    (small : rate =o[atTop] (fun N=>(N:ℝ)^ε)) (C : ℝ) (a : ℕ) (Cpos : 1≤C)
    (nonneg : ∀ᶠN in atTop,0≤rate N)
    (bound : ∀ᶠN in atTop,(cost N:ℝ)≤C*((N:ℝ)+1)^a*(2:ℝ)^(rate N)) :
    (fun N=>Real.log ((cost N:ℝ)+1)) =o[atTop] (fun N=>(N:ℝ)^ε) := by
  have total:=((constant_power (Real.log 2+Real.log C) ε positive).add
    ((log_length_power ε positive).const_mul_left (a:ℝ))).add
      (small.const_mul_left (Real.log 2))
  apply nonnegative_part total
  · exact Eventually.of_forall (fun N=>Real.log_nonneg (by
      have n:0≤(cost N:ℝ):=Nat.cast_nonneg _;linarith))
  · filter_upwards [nonneg,bound] with N nn le
    have h:=priced_log C a N (cost N) (rate N) Cpos nn le
    simpa only [mul_comm (Real.log 2)] using h

theorem logarithm_to_power {cost : ℕ→ℕ} (ε : ℝ)
    (small : (fun N=>Real.log ((cost N:ℝ)+1)) =o[atTop] (fun N=>(N:ℝ)^ε)) :
    ∀ᶠN in atTop,(cost N:ℝ)+1≤(2:ℝ)^((N:ℝ)^ε) := by
  have ln:0<Real.log 2:=Real.log_pos (by norm_num)
  filter_upwards [small.bound ln] with N h
  have nonneg:0≤Real.log ((cost N:ℝ)+1):=Real.log_nonneg (by
    have t:0≤(cost N:ℝ):=Nat.cast_nonneg _;linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg nonneg,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ε)] at h
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)).mp
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
  nlinarith

theorem log_sum_power {K B : ℕ→ℕ} (ε : ℝ) (positive : 0<ε)
    (ksmall : (fun N=>Real.log ((K N:ℝ)+1)) =o[atTop] (fun N=>(N:ℝ)^ε))
    (bsmall : (fun N=>Real.log ((B N:ℝ)+1)) =o[atTop] (fun N=>(N:ℝ)^ε)) :
    (fun N=>Real.log (((K N+B N:ℕ):ℝ)+1)) =o[atTop] (fun N=>(N:ℝ)^ε) := by
  apply nonnegative_part ((ksmall.add (constant_power (Real.log ((1:ℝ)+1)) ε positive)).add bsmall)
  · exact Eventually.of_forall (fun N=>Real.log_nonneg (by
      have t:0≤((K N+B N:ℕ):ℝ):=Nat.cast_nonneg _;linarith))
  · exact Eventually.of_forall (fun N=>by simpa only [Nat.one_mul,Nat.cast_one] using log_calls (K N) 1 (B N))

theorem compiled_native_power {Q A : Type} {D : Decider} {L : Language} {answer : Q→A} {price : Q→ℕ}
    (P : CallSimulation D L answer price) (K B : ℕ→ℕ) (rate : ℕ→ℝ) (ε : ℝ) (positive : 0<ε)
    (localBound : ∀x,localWork answer (P.plan x)≤K x.1)
    (one : ∀x,(queries answer (P.plan x)).length≤1)
    (call : ∀x,∀z∈queries answer (P.plan x),price z≤B x.1)
    (C : ℝ) (a : ℕ) (Cpos : 1≤C)
    (nonneg : ∀ᶠN in atTop,0≤rate N)
    (solver : ∀ᶠN in atTop,(B N:ℝ)≤C*((N:ℝ)+1)^a*(2:ℝ)^(rate N))
    (budget : (fun N=>Real.log ((K N:ℝ)+1)+rate N) =o[atTop] (fun N=>(N:ℝ)^ε)) :
    DecidesWithin D L (fun N=>K N+B N) ∧
      ∀ᶠN in atTop,((K N+B N:ℕ):ℝ)+1≤(2:ℝ)^((N:ℝ)^ε) := by
  have logpos (N : ℕ) : 0≤Real.log ((K N:ℝ)+1):=Real.log_nonneg (by
    have t:0≤(K N:ℝ):=Nat.cast_nonneg _;linarith)
  have ks:=nonnegative_part budget (Eventually.of_forall logpos)
    (nonneg.mono (fun N h=>by linarith))
  have rs:=nonnegative_part budget nonneg
    (Eventually.of_forall (fun N=>by have h:=logpos N;linarith))
  refine ⟨?_,logarithm_to_power ε (log_sum_power ε positive ks (price_power ε positive rs C a Cpos nonneg solver))⟩
  simpa only [Nat.one_mul] using P.worst K (fun _=>1) B localBound one call

theorem strong_of_logbudgets (L : Language)
    (algorithms : ∀ε : ℝ,0<ε→∃D : Decider,∃T : ℕ→ℕ,
      DecidesWithin D L T ∧
        (fun N=>Real.log ((T N:ℝ)+1)) =O[atTop] (fun N=>(N:ℝ)^(ε/2))) : Strong L := by
  intro ε positive
  obtain ⟨D,T,correct,budget⟩:=algorithms ε positive
  have bound:=logarithm_to_power ε (budget.trans_isLittleO (powers_small (by linarith : ε/2<ε)))
  refine ⟨D,T,1,correct,le_rfl,?_⟩
  filter_upwards [bound] with N h
  simp only [one_mul]
  linarith

#print axioms compiled_native_power
#print axioms strong_of_logbudgets
end Paper7.ReductionLanguages
