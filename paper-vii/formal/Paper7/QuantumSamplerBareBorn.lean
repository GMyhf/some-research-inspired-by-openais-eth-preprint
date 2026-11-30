import Paper7.QuantumSamplerEntryTrace
import Paper7.QuantumPrimeWholeExecution

/-! An actual finite local fair machine on the original gate file
terminates almost surely and outputs the exact Born distribution. A
finite prefix certifies that all its continuations share the physically
frozen result; the probability of uncertified prefixes has a sharp tail. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuantumFairPhysical QuantumCircuit QuantumOutputs QuantumSampler QuantumOneWay Filter Topology
open scoped Classical
def failureMass (D:Decider) (o:Fin D.k) (z:CircuitInput) (bs:List Bool):ℝ:=
  if ∃y:Bits z.n,cylinder D o (originalState D o z) bs (measuredWord z.n y) then 0 else 1

theorem physical_failure (D:Decider) (o:Fin D.k) (run_:FullyRuns D o) (start:Initializes D o) (z:CircuitInput) (bs:List Bool):
    0≤failureMass D o z bs ∧ failureMass D o z bs≤miss (law z bs):=by
  by_cases h:∃y:Bits z.n,cylinder D o (originalState D o z) bs (measuredWord z.n y)
  · cases eq:law z bs <;>simp [failureMass,h,miss]
  · have no:law z bs=none:=by
      cases eq:law z bs with
      | none=>rfl
      | some y=>exact False.elim (h ⟨y,solved D o _ z run_ (entered D o start z) bs y eq⟩)
    simp [failureMass,h,no,miss]

theorem probability_tail (D:Decider) (o:Fin D.k) (run_:FullyRuns D o) (start:Initializes D o)
    (z:CircuitInput) (t k:ℕ) (cap:z.n*t≤k):
    0≤avg k (failureMass D o z) ∧ avg k (failureMass D o z)≤min 1 ((z.n:ℝ)*(1/2:ℝ)^t):=by
  have lower:=avg_le k (fun _=>0) (failureMass D o z) (fun bs=>(physical_failure D o run_ start z bs).1)
  have upper:=avg_le k (failureMass D o z) (fun bs=>miss (law z bs)) (fun bs=>(physical_failure D o run_ start z bs).2)
  have orig (bs:List Bool):law z bs=run (source z.gs z.x) bs:=(QuantumOneWay.original z.gs z.x bs).2
  simp only [orig] at upper
  have pos:0<QuantumSurd.value (QuantumSampler.total (source z.gs z.x)):=by rw [orig_height];positivity
  exact ⟨by simpa only [QuantumOneWay.constant] using lower,upper.trans (failure _ (positive_ z.gs z.x) pos t k cap).2⟩

theorem physical_termination (D:Decider) (o:Fin D.k) (run_:FullyRuns D o) (start:Initializes D o) (z:CircuitInput):
    Tendsto (fun k=>avg k (failureMass D o z)) atTop (𝓝 0):=by
  apply squeeze_zero (fun k=>(probability_tail D o run_ start z 0 k (by simp)).1)
    (fun k=>avg_le k (failureMass D o z) (fun bs=>miss (law z bs)) (fun bs=>(physical_failure D o run_ start z bs).2))
  exact almost_sure z.gs z.x

theorem ordinary_sampler:∃D:Decider,∃o:Fin D.k,∀z:CircuitInput,
    (Tendsto (fun k=>avg k (failureMass D o z)) atTop (𝓝 0)) ∧
    (∀t k:ℕ,z.n*t≤k→avg k (failureMass D o z)≤min 1 ((z.n:ℝ)*(1/2:ℝ)^t)) ∧
    ∀y:Bits z.n,Tendsto (fun k=>avg k (fun bs=>gains D o (originalState D o z) bs (measuredWord z.n y)))
      atTop (𝓝 (QuantumMarginal.prob z.gs z.x (bits z.n y))):=by
  obtain ⟨M,m,A,a,compute_⟩:=QuantumPrimeRoot.whole true
  have evaluator (i:QuantumKernelRequest.Source):∃t W,FileCall.Returns M m (Fields.word i.source)
      (Fields.word (QuantumPrimeRoot.answerFile true i)) t W:=by
    obtain ⟨t,_,ret⟩:=compute_ i;exact ⟨t,_,ret⟩
  obtain ⟨D,o,run_,start⟩:=complete_controller M m evaluator
  exact ⟨D,o,fun z=>⟨physical_termination D o run_ start z,fun t k cap=>(probability_tail D o run_ start z t k cap).2,
    fun y=>physical_born D o _ z run_ (entered D o start z) y⟩⟩
#print axioms ordinary_sampler
end Paper7.QuantumSamplingBranch
end
