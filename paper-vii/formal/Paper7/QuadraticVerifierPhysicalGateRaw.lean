import Paper7.QuadraticVerifierPhysicalGateSearch
import Paper7.QuadraticVerifierPhysicalGateMachines

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open NativeBinary CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter ReductionLanguages

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def lengthParam:Term 1:=.var 0
def rawProgram:=search lengthParam
def rawSelection:=selectionAt (common lengthParam) (savedAt lengthParam)
def sourceRig:OutputMachine:=normalizer.thenRun (familyRig rawProgram rawSelection)

theorem spelled (s : Source w g):FamilyFile.original rawProgram rawSelection (Fields.word (listedFile s))=s.records:=by
  let x:=Fields.word (listedFile s);let V:=fun _:Fin 1=>x.1
  change FamilyFile.result (search lengthParam) (selectionAt (common lengthParam) (savedAt lengthParam)) V (Streaming.sym false (Fields.bits (Fields.word (listedFile s))))=_
  rw [Fields.bits_word,select_read];have dim:lengthParam.eval V=s.prefix_:=rfl
  have h:=search_result lengthParam V s (memory (listedFile s)) dim (fun _ _=>rfl)
  simpa only [Source.Found,(bounds lengthParam V).1,maximum_eq,dim] using h

theorem raw_source:InputBounded sourceRig:=family_raw rawProgram rawSelection spelled

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.raw_source
