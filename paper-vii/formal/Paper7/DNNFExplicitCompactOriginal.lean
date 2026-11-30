import Paper7.DNNFExplicitCompactPrinters
import Paper7.DNNFExplicitCompactSize
import Paper7.DNNFExplicitCompactMachine
import Paper7.DNNFExplicitUniformCircuit

/-! Complete compact binary files for exactly the four-map graph and
the central circuit of the original pinned CNF. -/
namespace Paper7.DNNF.Explicit.CompactFile
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def originalEdges (N : ℕ):=encode edge (Printed.entries N)
def originalCircuit (N : ℕ):=encode row (CircuitFile.rows (Printed.entries N))
def edgePrinter:=edges (.var 0:Term 1)
def circuitPrinter:=circuit (.var 0:Term 1)
theorem generated_edges:Generates (binaryPrinter edgePrinter) (outputPort edgePrinter) originalEdges:=
  binary edgePrinter originalEdges (fun N=>edge_file (.var 0) (fun _=>N))
theorem generated_circuit:Generates (binaryPrinter circuitPrinter) (outputPort circuitPrinter) originalCircuit:=
  binary circuitPrinter originalCircuit (fun N=>circuit_file (.var 0) (fun _=>N))

theorem raw_edges (N:ℕ):decode edge (originalEdges N)=some (Printed.entries N,[]) ∧
    (Printed.entries N).length≤4*(N*N) ∧
    (originalEdges N).length≤wordBound (4*(N*N))+4*wordBound N*(4*(N*N)):=by
  have bound:=Printed.entries_length N
  have widths:wordBound (Printed.entries N).length≤wordBound (4*(N*N)):=by
    unfold wordBound;exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (BitStream.width_mono (Nat.add_le_add_right bound 1))) 1
  exact ⟨by simpa only [originalEdges,List.append_nil] using decoded edge edge_segment (Printed.entries N) [],
    bound,(edge_size N).trans (Nat.add_le_add widths (Nat.mul_le_mul_left _ bound))⟩
theorem raw_circuit (N:ℕ):let rs:=CircuitFile.rows (Printed.entries N)
    decode row (originalCircuit N)=some (rs,[]) ∧ rs.length≤28*(N*N)+1 ∧
    (originalCircuit N).length≤wordBound (28*(N*N)+1)+3*wordBound (N+5)*(28*(N*N)+1):=by
  have bound:=CircuitFile.size N
  have widths:wordBound (CircuitFile.rows (Printed.entries N)).length≤wordBound (28*(N*N)+1):=by
    unfold wordBound;exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (BitStream.width_mono (Nat.add_le_add_right bound 1))) 1
  exact ⟨by simpa only [originalCircuit,List.append_nil] using decoded row row_segment (CircuitFile.rows (Printed.entries N)) [],
    bound,(circuit_size N).trans (Nat.add_le_add widths (Nat.mul_le_mul_left _ bound))⟩
theorem actual_count (N:ℕ) [NeZero N] (x:Square N→Bool):
    ((decode row (originalCircuit N)).bind (fun p=>(CircuitFile.execute (x ∘ Printed.vertex N) p.1 []).head?))=some true ↔
    PinnedCNF.modelCount (Printed.formula N x)=1:=by
  rw [(raw_circuit N).1];exact CircuitFile.semantic N x

end Paper7.DNNF.Explicit.CompactFile
#print axioms Paper7.DNNF.Explicit.CompactFile.generated_circuit
#print axioms Paper7.DNNF.Explicit.CompactFile.actual_count
