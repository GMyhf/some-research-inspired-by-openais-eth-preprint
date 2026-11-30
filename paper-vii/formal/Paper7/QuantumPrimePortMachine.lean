import Paper7.QuantumPrimePortFunction
import Paper7.QuantumPrimeBatchRequest
import Paper7.CircuitBlocksD2RootValidity

/-! The original root call receives its own combined address and exactly
the ordered incident bits. The same fixed local machine answers every
vertex for every prime. Its workspace bound uses the original file size
and the actual local computation, with no whole assignment on tape. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsLeaf.OwnerFile
open PermissionJetRingRegisters PermissionCoordinateInput
open QuantumKernelRequest QuantumKernelPrime CircuitBlocks.Boundary.Monomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem query_size (h:Direct.Problem) (σ:Fin h.g.E→Bool) (i:Fin (h.g.V+h.g.H)):
    (h.ask i (OwnerFile.Query.mk h.geom σ i).ports).length≤81*(h.source.length+1):=by
  let g:=h.g;let n:=h.source.length
  have edges:g.E≤n:=Direct.OriginalGraph.field_size g 0
  have left:g.V≤n:=Direct.OriginalGraph.field_size g 1
  have right:g.H≤n:=Direct.OriginalGraph.field_size g 2
  have archive:g.descriptor.length≤n:=by
    change _≤(Files.pair (tuple g.fields) (Files.pair g.graph.raw g.descriptor)).length
    rw [Product.pair_size,Product.pair_size];omega
  let q:OwnerFile.Query:=⟨h.geom,σ,i⟩
  have spins:q.ports.length≤g.E:=SourceGraph.port_length q
  change (Files.pair g.descriptor (Files.pair (CircuitEncoding.Code.field g.width i.val) q.ports)).length≤81*(n+1)
  rw [Product.pair_size,Product.pair_size,CircuitEncoding.Code.field_length]
  change 2*g.descriptor.length+(2*(7*(g.V+g.H)+24*g.E+1)+q.ports.length+1)+1≤81*(n+1)
  omega

theorem actual_valid (s:Bool):∃D:Decider,∃d:Fin D.k,∃A e:ℕ,∀(j:Job) (_:j.modulus.Prime),
    let P:=A*((problem s j).source.length+1)^e
    (problem s j).valid D d P P:=by
  obtain ⟨D,d,C,c,execute⟩:=local_space s
  have complexity:PolyBound (fun n=>C*(81*(n+1)+1)^c):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=complexity
  refine ⟨D,d,A,e,?_⟩
  intro j prime;dsimp only;intro σ i
  let h:=problem s j;let v:=message s j prime i σ
  have source_:v.source=h.ask i (OwnerFile.Query.mk h.geom σ i).ports:=rfl
  have same:tensor v.params.p v.params.ell 1 v.params.prime (QuantumKernelRadix.scalar v.toLocal)=
      words h.g.p h.g.ell (h.entry i (OwnerFile.Query.mk h.geom σ i).ports):=by
    rw [SourceGraph.tensor_words]
    change words _ _ (SourceGraph.coefficient _ _ (weights s j.i i σ))=words _ _ (SourceGraph.coefficient _ _ (integerEntry s j.i i (ports s j.i i σ)))
    rw [actual_integer];rfl
  obtain ⟨t,fee,real⟩:=execute v
  dsimp only at real
  rw [source_,same] at real
  have sz:=query_size h σ i
  have lim:C*(v.source.length+1)^c≤A*(h.source.length+1)^e:=by
    rw [source_];exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) c)).trans (pay h.source.length)
  exact ⟨t,fee.trans lim,space_mono real (by rw [source_] at lim;exact lim)⟩
#print axioms actual_valid
end Paper7.QuantumPrimeRoot
end
