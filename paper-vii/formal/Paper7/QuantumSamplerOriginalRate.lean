import Paper7.QuantumSamplerMeanMachine
import Paper7.QuantumCircuitGatePrice

/-! The actual unbounded fair sampler uses the sharply priced recursive
marginal machine. Its expected running time has the two-wire gate
exponent, and the expected peak space has no exponential factor. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumCircuit QuantumOutputs QuantumSampler QuantumOneWay QuantumPrimeRoot NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Filter Topology
open scoped Classical
theorem actual_mean:∃D:Decider,∃o:Fin D.k,∃C e K:ℕ,∃J:ℝ,∃d:ℕ,0≤J ∧ ∀z:CircuitInput,
    (Tendsto (fun k=>avg k (failureMass D o z)) atTop (𝓝 0)) ∧
    (∀y:Bits z.n,Tendsto (fun k=>avg k (fun w=>gains D o (originalState D o z) w (measuredWord z.n y)))
      atTop (𝓝 (QuantumMarginal.prob z.gs z.x (bits z.n y)))) ∧
    (expected true D o z≤(z.n*28*(toll K (doubles z.gs)*(C*(rawSize z.original+1)^e)):ℕ)+J*((z.file.length:ℝ)+1)^d) ∧
    expected false D o z≤J*((z.file.length:ℝ)+1)^d:=by
  obtain ⟨M,m,A,a,K,marginal⟩:=whole_at_gate_rate true
  letI :GateTariff:=⟨toll K⟩
  obtain ⟨D,o,C,e,run_,boot_⟩:=priced_marginals M m A a marginal
  obtain ⟨J,d,nn,proved⟩:=mean_for D o C e run_ boot_
  refine ⟨D,o,C,e,K,J,d,nn,?_⟩;intro z
  obtain ⟨halts,born,clk,space⟩:=proved z
  refine ⟨halts,born,?_,space⟩
  convert clk using 1
  unfold paidTotal core invoice
  rw [Nat.mul_assoc];rfl
#print axioms actual_mean
end Paper7.QuantumSamplingBranch
end
