import Paper7.QuantumDoubledGraphGroups
import Paper7.CircuitBlocksBoundaryPlainPlan

/-! A single ordinary machine takes only the original measurement mask,
basis strings, and chronological circuit. It prints all edges of the
ket/bra graph as the canonical compact D1 endpoint and sign records. -/
noncomputable section
namespace Paper7.QuantumDoubledGeometry
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointScan QuantumDoubledNames QuantumRawEdgeRows
open QuantumMeasuredFlags QuantumMeasuredSelections QuantumMeasuredSource QuantumMeasuredBare NativePhysicalSlots.Stream NativeGraphTrial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def limit (t:Term k):Term k:=(Term.constant 16).times (t.plus (.constant 1))
def plan:Plan 1:=select_ (QuantumGraphCounters.head_ tot N) (QuantumDoubledStream.gateCount tot (len tot N) N (stop tot N))
theorem printed (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    let bs:=bytes gs x z J;let v:=fun _:Fin 1=>bs.length;let m:=rows 0 (memory bs) (bare.rows v)
    text_ ((limit T).eval v) m (kmax.eval v) plan v=rawEdges (Lname gs x z J) (Rname gs x z J) (fun _=>false) (fun _=>false):=by
  let bs:=bytes gs x z J;let t:=bs.length;let u:=fun _:Fin 1=>t;let v:=extend u n;let L:=(QuantumCircuitFile.write gs x z).length
  let m:=rows 0 (memory bs) (bare.rows u);let C:=kmax.eval u;let U:=(limit T).eval u
  have c:Checked gs J L t ((stop tot N).eval v) C m:=actual gs x z J
  have size:t=2*n+1+L:=(layout gs x z J).1
  have full:(len tot N).eval v=L:=by change t-(2*n+1)=L;omega
  have enough:U=16*(t+1):=rfl
  have g:stages gs≤L:=(stages_le _).trans (QuantumMatrixPass.bounds gs x z).2
  have f:opens gs J≤n:=by rw [size_,Fintype.card_coe];exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have cap:nodes gs+nodes gs+opens gs J<U:=by unfold nodes;omega
  change text_ U m C plan u=_
  rw [plan,selected_ _ _ _ _ _ n _ (by omega) (by
    intro j _;exact header tot N (extend u j) m C c)]
  apply QuantumDoubledStream.exact_gate tot (len tot N) N (stop tot N) v m U C _ rfl cap x z
  rw [full];exact c
theorem binary_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun t=>A*(t+1)^e) ∧
    ∀(n:ℕ)(gs:List (Gate n))(x z:Basis n)(J:Finset (Fin n)),
    Fields.bits (f (Fields.word (bytes gs x z J)))=rawEdges (Lname gs x z J) (Rname gs x z J) (fun _=>false) (fun _=>false):=by
  obtain ⟨D,o,f,A,d,runs,output⟩:=CircuitBlocks.Boundary.Emit.plain_plan bare plan (limit T) kmax
  refine ⟨D,o,f,A,d,runs,?_⟩;intro n gs x z J
  let bs:=bytes gs x z J;let src:=Fields.word bs
  have h:=output src (show 0<16*(src.1+1) by omega)
  simp only [src,Fields.bits_word] at h;exact h.trans (printed gs x z J)
#print axioms binary_file
end Paper7.QuantumDoubledGeometry
end
