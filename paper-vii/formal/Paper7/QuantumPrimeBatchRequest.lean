import Paper7.QuantumPrimeRootSource
import Paper7.QuantumRawPayloadRest
import Paper7.QuantumKernelRadixSum
import Paper7.CircuitBlocksD2PrimeRequests

/-! The actual six-field prime subcall contains an arbitrarily long
circuit payload. Recover its entire bytes and issue the matching D1 file.
A source may retain arbitrarily many single-qubit gates at fixed edge count. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumKernelPrime QuantumKernelRequest QuantumLocalArchive NativeDfsControl.Files
open CircuitBlocks.Boundary.Monomial WordSimulation.MultiTape CircuitLanguages ReductionLanguages
def dims (s:Bool) (j:Job):Fin 6→ℕ:=Batch.numbers (edges s j.i) (lefts s j.i) (rights s j.i) j.modulus
def primeSource (s:Bool) (j:Job):=Fields.bits (Batch.source (edges s j.i) (lefts s j.i) (rights s j.i) j.modulus j.i.source)
theorem recovered (s:Bool):Prints (primeSource s) Job.file:=by
  let read:=raw_field (dims s) (fun j:Job=>j.i.source) (by decide:6≤252) 3
  exact read.both (QuantumRawPayload.whole (by decide:6≤252) (dims s) (fun j:Job=>j.i.source))
theorem prime_root (s:Bool):Computes (primeSource s) (fun j=>(root s j).source):=((recovered s).then_ (printed s)).computes
def message (s:Bool) (j:Job) (prime:j.modulus.Prime) (a:Fin (lefts s j.i+rights s j.i)) (σ:Fin (edges s j.i)→Bool):Visit s:=
  ⟨⟨⟨j.i,a,σ⟩,(original s j).b⟩,original s j,rfl,prime⟩
theorem payload (s:Bool) (j:Job) (prime:j.modulus.Prime) (v:Fin (lefts s j.i+rights s j.i)) (σ:Fin (edges s j.i)→Bool):
    let q:=message s j prime v σ
    q.source=pair (root s j).descriptor (pair (CircuitEncoding.Code.field q.q.width v.val) (q.q.spins (!q.q.isLeft))) ∧
    QuantumKernelRadix.scalar q.toLocal=QuantumKernelRadix.weight s j.i (radix s j.i+1) v σ:=by
  exact ⟨rfl,rfl⟩
#print axioms prime_root
end Paper7.QuantumPrimeRoot
end
