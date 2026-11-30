import Paper7.QuantumRootGeometryData
import Paper7.QuantumPairTableSource
import Paper7.QuantumMatrixIntegers

/-! The root lookup descriptor is produced entirely from the circuit
and mask. The actual ordinary source, compact endpoints, measured
dimensions, incidence history and both signed tensor banks are kept
as ordinary byte strings for future local requests. -/
noncomputable section
namespace Paper7.QuantumLocalArchive
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointScan QuantumPairTable QuantumMatrixBlocks
open QuantumRootGeometry NativeDfsControl.Files NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
abbrev Q:=QuantumMeasuredParameters.Input
def raw (i:Q):=write i.gs i.x i.z
def length (i:Q):=(raw i).length
def file (F:Family 1) (K:Term 1) (i:Q):=let v:=fun _:Fin 1=>length i
  NativeFamilyWindowFile.cells (rows 0 (memory (raw i)) (F.rows v)) (K.eval v)
def ranks (i:Q):=file QuantumEndpointBank.shared QuantumEndpointBank.bound i
def matrices (i:Q):=file QuantumMatrixPass.fileProgram (QuantumMatrixPass.limit QuantumMatrixPass.L) i
def gates (i:Q):=file QuantumPairTable.data (QuantumPairTable.top (.var 0)) i
def archive (both:Bool) (i:Q):=pair i.source (pair (QuantumRootGeometry.root both i) (pair (ranks i) (pair (matrices i) (gates i))))
theorem built (both:Bool):Prints QuantumMeasuredParameters.Input.source (archive both):=by
  let orig:=copy QuantumMeasuredParameters.Input.source
  have r:Prints QuantumMeasuredParameters.Input.source raw:=orig.second
  have machine (F:Family 1) (K:Term 1):Prints QuantumMeasuredParameters.Input.source (file F K):=by
    obtain ⟨D,o,f,A,e,clock,out⟩:=QuantumMatrixPass.uniform_ F K
    apply r.then_;exact ⟨D,o,f,A,e,clock,fun i=>(Fields.word_bits _).symm.trans (congrArg Fields.word (out (raw i)))⟩
  exact orig.both ((QuantumRootGeometry.file both).both ((machine _ _).both ((machine _ _).both (machine _ _))))
theorem rank_ (i:Q):Ready i.gs (length i) (QuantumEndpointBank.bound.eval (fun _:Fin 1=>length i)) (memory (ranks i)):=by
  have orig:=QuantumEndpointScan.original i.gs i.x i.z
  exact QuantumMeasuredFlags.transfer orig le_rfl (QuantumMatrixPass.cell_file _ _)
theorem matrix_ (i:Q) (p:Fin i.gs.length) (w:Fin i.n):Holds (QuantumMatrixPass.width (length i)) (QuantumMatrixPass.result (length i) p.val w.val)
    (memory (matrices i)) ((prepared (i.gs.take (p.val+1)) i.x).2.mat w):=by
  exact below _ _ _ _ _ _ (QuantumMatrixPass.compiled i.gs i.x i.z p w) (QuantumMatrixPass.cell_file _ _) (QuantumMatrixPass.span_ i.gs i.x i.z p w)
theorem gate_ (i:Q) (p:Fin i.gs.length) (a b:Fin i.n) (h:a≠b) (g:Double) (ev:i.gs[p.val]?=some (.double a b h g)):
    At (length i) p.val g (memory (gates i)):=by
  let l:=length i;let v:=fun _:Fin 1=>l;let m:=rows 0 (memory (raw i)) (QuantumPairTable.data.rows v)
  let K:=(QuantumPairTable.top (.var 0)).eval v
  have true_:At l p.val g m:=found i.gs i.x i.z p a b h g ev
  have same:=QuantumMatrixPass.cell_file m K
  exact protect i.gs i.x i.z p g m (memory (gates i)) true_ same
#print axioms built
#print axioms gate_
end Paper7.QuantumLocalArchive
end
