import Paper7.QuantumSamplerTruncatedCharges
import Paper7.QuantumSamplingCost

/-! Uniform averages of the actual finite-clock samples obey one common
polynomial comparison budget. The expensive deterministic marginal bill
is kept separate from the peak workspace observable. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumOneWay QuantumDyadic
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators Classical
theorem prefix_average [GateTariff] (timed:Bool) (D:Decider) (o:Fin D.k) (C e:ℕ) (run_:LocalBudget D o C e) (boot_:BootBudget D o C e)
    (z:CircuitInput) (N:ℕ):
    avg (horizon z N) (costSample timed D o z N)≤marginalBill timed C e z+(overhead C e z.file.length 0:ℝ)+
      ∑s∈Finset.range N,(overhead C e z.file.length (s+1):ℝ)*((z.n:ℝ)*(1/2:ℝ)^s):=by
  let L:=z.file.length;let m:=horizon z N
  let h:=fun s:ℕ=>(overhead C e L (s+1):ℝ)
  let a:=fun s (w:List Bool)=>miss (law z (w.take (z.n*s)))
  let b:ℝ:=(marginalBill timed C e z:ℝ)+(overhead C e L 0:ℝ)
  have cmp:=avg_local m (costSample timed D o z N) (fun w=>b+∑s∈Finset.range N,h s*a s w)
    (fun w hn=>path_layers timed D o C e run_ boot_ z N w hn)
  rw [avg_add,constant,avg_sum] at cmp
  apply cmp.trans;apply add_le_add_left;apply Finset.sum_le_sum
  intro s hs
  have small:=Finset.mem_range.mp hs
  have enough:z.n*s≤m:=Nat.mul_le_mul (Nat.le_succ _) (by omega)
  rw [avg_scale];exact mul_le_mul_of_nonneg_left (short_tail z s m enough) (by dsimp [h];positivity)

theorem shifted_moment (d:ℕ):Summable (fun s:ℕ=>((s:ℝ)+2)^d*(1/2:ℝ)^s):=by
  let main:=fun s:ℕ=>(s:ℝ)^d*(1/2:ℝ)^s
  let geo:=fun s:ℕ=>(1/2:ℝ)^s
  have summable_main:Summable main:=QuantumSamplingCost.moment d
  have summable_geo:Summable geo:=summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have big:= (summable_main.add summable_geo).mul_left (3^d:ℝ)
  apply Summable.of_nonneg_of_le (fun s=>by positivity) _ big
  intro s
  have small:((s:ℝ)+2)^d≤3^d*((s:ℝ)^d+1):=by
    cases s with
    | zero=>
      simp only [Nat.cast_zero,zero_add]
      exact (pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) (by norm_num: (2:ℝ)≤3) d).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (by norm_num:0≤(0:ℝ)) d]))
    | succ s=>
      have val:1≤((s+1:ℕ):ℝ):=by exact_mod_cast Nat.le_add_left 1 s
      have pa:=pow_le_pow_left₀ (by positivity:0≤((s+1:ℕ):ℝ)+2) (show ((s+1:ℕ):ℝ)+2≤3*((s+1:ℕ):ℝ) by linarith) d
      rw [mul_pow] at pa
      exact pa.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have b:=mul_le_mul_of_nonneg_right small (show 0≤(1/2:ℝ)^s by positivity)
  simpa only [main,geo,Pi.add_apply,add_mul,one_mul,mul_assoc] using b
#print axioms prefix_average
#print axioms shifted_moment
end Paper7.QuantumSamplingBranch
end
