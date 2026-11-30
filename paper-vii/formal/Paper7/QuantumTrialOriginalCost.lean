import Paper7.QuantumTrialOrdinaryFile
import Paper7.QuantumOriginalSampler
import Paper7.QuantumSamplingCost
import Paper7.QuantumCircuitEncoding
import Paper7.QuantumOutputHeight

/-! Charge the actual ordinary decision machine to the size of the
original circuit and the number of fair bits already read. Its
marginals are the same original prefix queries used by the sampler. -/
noncomputable section
namespace Paper7.QuantumTrialSource
open QuantumSurd QuantumComparison QuantumOutputs QuantumFrontier QuantumCircuit QuantumMarginal QuantumCyclotomic
open QuantumDyadic QuantumTrialProgram CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def budget (gs:List (Gate n)):=n+6*gs.length
theorem local_size (gs:List (Gate n)) (x:Basis n) (s:List Bool) (b:Bool):(data_ (query gs x s) b).natAbs≤2^(budget gs):=by
  unfold query;split
  · have h:=QuantumBounds.marginal_height gs x (boundary s n) (measured s n)
    cases b <;>simp only [two,data_,height,budget] at * <;>omega
  · cases b <;>simp [data_]
theorem measured (gs:List (Gate n)) (x z:Basis n):budget gs≤6*(QuantumCircuitFile.write gs x z).length:=by
  rw [QuantumCircuitFile.length_];unfold budget
  have h:gs.length*4≤gs.length*(4+2*n.size):=Nat.mul_le_mul_left _ (by omega)
  omega
theorem prefix_size (h:ℕ) (p a:QuantumSurd.Pair) (bs:List Bool):(file h p a bs).1+1≤176*(h+bs.length+1):=by
  rw [stage_length];unfold width_ magnitude exponent;omega
theorem original_stage:∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃C e:ℕ,
    (∀n:ℕ,∀gs:List (Gate n),∀x z:Basis n,∀s bs:List Bool,
      let L:=(QuantumCircuitFile.write gs x z).length;let p:=query gs x s;let a:=query gs x (s++[false])
      ∃t,t≤C*(L+bs.length+1)^e ∧ let tx:=file (budget gs) p a bs;let c:=WordSimulation.MultiTape.run M.machine (M.initial tx) t
      M.stopped c ∧ c.head o=0 ∧ ∀z b,c.tape o z b=Relativized.RawWriter.sourceCell (f tx) z b) ∧
    ∀n:ℕ,∀gs:List (Gate n),∀x:Basis n,∀s bs:List Bool,
      let p:=query gs x s;let a:=query gs x (s++[false]);let tx:=file (budget gs) p a bs
      decide_ (Fields.bits (f tx))=cell p a bs.length (extendIndex 0 bs):=by
  obtain ⟨M,o,f,A,e,run_,out⟩:=ordinary
  refine ⟨M,o,f,A*(1056^e),e,?_,?_⟩
  · intro n gs x z s bs
    let L:=(QuantumCircuitFile.write gs x z).length;let p:=query gs x s;let a:=query gs x (s++[false]);let tx:=file (budget gs) p a bs
    have s0:=prefix_size (budget gs) p a bs;have s1:=measured gs x z
    have size_:tx.1+1≤1056*(L+bs.length+1):=by dsimp only [tx];change budget gs≤6*L at s1;omega
    obtain ⟨t,ht,ok⟩:=run_ tx
    refine ⟨t,ht.trans ?_,ok⟩
    exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left size_ e)).trans_eq (by rw [mul_pow];ring)
  · intro n gs x s bs;exact (out (budget gs) _ _ bs (local_size gs x s) (local_size gs x (s++[false]))).2
#print axioms original_stage
end Paper7.QuantumTrialSource
end
