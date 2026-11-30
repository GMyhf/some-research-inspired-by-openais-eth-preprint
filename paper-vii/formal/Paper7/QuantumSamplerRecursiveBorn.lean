import Paper7.QuantumSamplerBareBorn
import Paper7.QuantumPrimeRecursiveExecution

/-! The one-way fair controller uses the original deterministic D1 tree
inside each actual zero-child marginal and the original D2 prime loop.
All disk words, fair choices and frozen output states are the real ones. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumCircuit QuantumOutputs QuantumSampler QuantumOneWay
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Filter Topology
theorem recursive_sampler:∃D:Decider,∃o:Fin D.k,∀z:CircuitInput,
    (Tendsto (fun k=>avg k (failureMass D o z)) atTop (𝓝 0)) ∧
    (∀t k:ℕ,z.n*t≤k→avg k (failureMass D o z)≤min 1 ((z.n:ℝ)*(1/2:ℝ)^t)) ∧
    ∀y:Bits z.n,Tendsto (fun k=>avg k (fun bs=>gains D o (originalState D o z) bs (measuredWord z.n y)))
      atTop (𝓝 (QuantumMarginal.prob z.gs z.x (bits z.n y))):=by
  obtain ⟨M,m,original⟩:=QuantumPrimeRoot.recursive true
  obtain ⟨D,o,run_,start⟩:=complete_controller M m original
  exact ⟨D,o,fun z=>⟨physical_termination D o run_ start z,fun t k cap=>(probability_tail D o run_ start z t k cap).2,
    fun y=>physical_born D o _ z run_ (entered D o start z) y⟩⟩
#print axioms recursive_sampler
end Paper7.QuantumSamplingBranch
end
