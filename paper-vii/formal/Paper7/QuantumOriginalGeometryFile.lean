import Paper7.QuantumRawGraphGroups
import Paper7.QuantumGraphCounters
import Paper7.CircuitBlocksBoundaryPlainPlan

/-! One fixed ordinary transducer starts on the bare circuit plus the
basis boundaries. It emits precisely the compact D1 geometry of the
original amplitude graph: four chronologically ordered edges for
every two-wire instruction, with real MSB endpoint fields. -/
noncomputable section
namespace Paper7.QuantumOriginalGeometry
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointBank QuantumEndpointScan QuantumRawEdgeRows
open NativePhysicalSlots.Stream NativeGraphTrial NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def limit (l:Term k):Term k:=(Term.constant 5).times (l.plus (.constant 1))
def plan:Plan 1:=select_ (QuantumGraphCounters.head_ (.var 0) (.var 1))
  (select_ (QuantumGraphCounters.count_ (.var 0) (.var 2)) (QuantumRawEdgePort.all_ (.var 0) (.var 1) (.var 2)))
theorem original (gs:List (Gate n)) (x z:Basis n):
    let bs:=write gs x z;let l:=bs.length;let v:=fun _:Fin 1=>l;let m:=readM gs x z
    text_ ((limit L).eval v) m (bound.eval v) plan v=rawEdges (endpoint gs x z true) (endpoint gs x z false) (fun _=>false) (fun _=>false):=by
  let bs:=write gs x z;let l:=bs.length;let g:=stages gs;let v:=fun _:Fin 1=>l;let w:=extend v n;let u:=extend w g
  let m:=readM gs x z;let U:=(limit L).eval v;let C:=bound.eval v
  have index_:U=5*(l+1):=by simp only [U,limit,Term.times_value,Term.plus,Term.eval,Bin.eval];rfl
  have sl:=QuantumMatrixPass.bounds gs x z
  have ns:n≤l:=sl.1;have gs_:g≤l:=(stages_le _).trans sl.2
  have data_:Ready gs l C m:=QuantumEndpointScan.original gs x z
  have room:l≤C:=Nat.le_add_right l _
  change text_ U m C plan v=_
  rw [plan,selected_ _ _ _ _ _ n _ (by omega) (by
    intro j _;exact QuantumGraphCounters.source gs x z (.var 0) (.var 1) (extend v j) C rfl room)]
  rw [selected_ _ _ _ _ _ g _ (by omega) (by
    intro j _;exact QuantumGraphCounters.total (.var 0) (.var 2) (extend w j) m C data_)]
  apply QuantumRawEdgePort.graph_ (.var 0) (.var 1) (.var 2) u m U C data_ rfl rfl _ x z
  change 3*g+n<U;omega
theorem binary_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A d:ℕ,PrintsWithin D o f (fun l=>A*(l+1)^d) ∧
    ∀(n:ℕ) (gs:List (Gate n)) (x z:Basis n),
      Fields.bits (f (Fields.word (write gs x z)))=rawEdges (endpoint gs x z true) (endpoint gs x z false) (fun _=>false) (fun _=>false):=by
  obtain ⟨D,o,f,A,d,full,values⟩:=CircuitBlocks.Boundary.Emit.plain_plan shared plan (limit L) bound
  refine ⟨D,o,f,A,d,full,?_⟩;intro n gs x z
  let bs:=write gs x z;let src:=Fields.word bs
  have h:=values src (show 0<5*(src.1+1) by omega)
  simp only [src,Fields.bits_word] at h
  exact h.trans (original gs x z)
#print axioms binary_file
end Paper7.QuantumOriginalGeometry
end
