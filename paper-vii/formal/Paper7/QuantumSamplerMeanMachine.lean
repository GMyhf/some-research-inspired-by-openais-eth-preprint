import Paper7.QuantumSamplerObservedPrefixes
import Paper7.QuantumSamplerExpectedBound

/-! One fixed finite-control fair machine has the exact original output
law. Its expected unbounded-run cost is the supremum of the uniform
expectations for the real N-step configurations on their first N coins. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumCircuit QuantumOutputs QuantumSampler QuantumOneWay
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Filter Topology
open scoped Classical
def expected (b:Bool) (D:Decider) (o:Fin D.k) (z:CircuitInput):ℝ:=
  sSup (Set.range (fun N:ℕ=>avg N (costSample b D o z N)))
theorem mean_for [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (run_:LocalBudget D o C e) (boot_:BootBudget D o C e):∃J:ℝ,∃d:ℕ,0≤J ∧ ∀z:CircuitInput,
    (Tendsto (fun k=>avg k (failureMass D o z)) atTop (𝓝 0)) ∧
    (∀y:Bits z.n,Tendsto (fun k=>avg k (fun w=>gains D o (originalState D o z) w (measuredWord z.n y)))
      atTop (𝓝 (QuantumMarginal.prob z.gs z.x (bits z.n y)))) ∧
    (expected true D o z≤paidTotal C e z+J*((z.file.length:ℝ)+1)^d) ∧
    expected false D o z≤J*((z.file.length:ℝ)+1)^d:=by
  obtain ⟨J,d,nn,cost⟩:=bounded_means C e
  have run:FullyRuns D o:=by intro p;obtain ⟨t,_,ret⟩:=run_ p;exact ⟨t,_,ret⟩
  have start:Initializes D o:=by intro z;obtain ⟨t,_,ret⟩:=boot_ z;exact ⟨t,_,ret⟩
  refine ⟨J,d,nn,?_⟩;intro z
  have bounded (b:Bool): expected b D o z≤(marginalBill b C e z:ℝ)+J*((z.file.length:ℝ)+1)^d:=by
    apply csSup_le (Set.range_nonempty _)
    rintro v ⟨N,rfl⟩
    change avg N (costSample b D o z N)≤_
    rw [←observed_average b D o z N];exact cost D o run_ boot_ z b N
  exact ⟨physical_termination D o run start z,fun y=>physical_born D o _ z run (entered D o start z) y,
    by simpa only [marginalBill,if_true] using bounded true,
    by simpa [marginalBill] using bounded false⟩

theorem mean_machines:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∃J:ℝ,∃d:ℕ,0≤J ∧ ∀z:CircuitInput,
    (Tendsto (fun k=>avg k (failureMass D o z)) atTop (𝓝 0)) ∧
    (∀y:Bits z.n,Tendsto (fun k=>avg k (fun w=>gains D o (originalState D o z) w (measuredWord z.n y)))
      atTop (𝓝 (QuantumMarginal.prob z.gs z.x (bits z.n y)))) ∧
    (expected true D o z≤paidTotal C e z+J*((z.file.length:ℝ)+1)^d) ∧
    expected false D o z≤J*((z.file.length:ℝ)+1)^d:=by
  obtain ⟨D,o,C,e,run_,boot_⟩:=concrete
  exact ⟨D,o,C,e,mean_for D o C e run_ boot_⟩
#print axioms mean_machines
end Paper7.QuantumSamplingBranch
end
