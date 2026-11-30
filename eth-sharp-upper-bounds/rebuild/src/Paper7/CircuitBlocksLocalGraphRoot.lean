import Paper7.CircuitBlocksOriginalLocalRing
import Paper7.CircuitBlocksLocalPhysicalPorts

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical

theorem at_graph (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (X:Fin (wires O p*2)→Bool):
    (amount O p j o (X∘blockEdge O p j):ℤ)=(graph O p o).lval (.inl j) (X∘edgeId O p):=by
  rw [block_value,amount,←entry_count O p j o (X∘blockEdge O p j)]
  exact entry_count O p j o (X∘blockEdge O p j)

theorem block_root:∃D:Decider,∃a:Fin D.k,∃C e:ℕ,∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g)
    (j:Fin b) (o:Fin g) (X:Fin (wires O p*2)→Bool),b≤w+g→∀p0 ell rank:ℕ,
    let S:=(Code.write (GateQueries.circuit p o)).length;let I:=interfaces O p;let N:=S+w+I+p0+ell+rank
    ∃t,t≤2^hidden O p j*(C*(N+1)^e) ∧ RingFile (device engine2 D a)
      (Fields.unary b++sourceFile O p o++Code.field (Code.width w g) j.val++packet (lhsMask O p (.inl j)) X)
      p0 ell rank t (C*(N+1)^e) ((graph O p o).lval (.inl j) (X∘edgeId O p)).toNat:=by
  obtain ⟨D,a,C,e,run_⟩:=original_ring
  refine ⟨D,a,C,e,?_⟩;intro w g b O p j o X labels p0 ell rank
  let Y:=X∘blockEdge O p j
  have n:=congrArg Int.toNat (at_graph O p j o X)
  change amount O p j o Y=((graph O p o).lval (.inl j) (X∘edgeId O p)).toNat at n
  rw [←n,block_packet,List.append_assoc,List.append_assoc]
  exact run_ O p j o Y labels p0 ell rank

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.block_root

