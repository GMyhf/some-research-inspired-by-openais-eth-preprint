import Paper7.GlobalParityReflectedRecords
import Paper7.PermissionFixedEmptyPath

/-! A single ordinary transducer writes both original self-delimiting
fields, including the reflected record of every host port, from the
one bare compact source formula. The fixed positive child counts the
same source modulo two in every permitted high return precision. -/
noncomputable section
namespace Paper7.GlobalParityReflectedQuery
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder
open PermissionExposedQueryWire PermissionExposedPairStream PermissionExposedDoubleWire
open PermissionFixedSingleFrame PermissionFixedSingleFile PermissionExposedNamedIncidence
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
variable {n:ℕ} (F:CNF (Fin n)) (sm:∀v,Fintype.card (Fiber F v)≤3) (th:∀c∈F,c.length≤3)
abbrev G:=core F (zero_ _)
def request:Request:=(PermissionExposedNativeQueries.signedFile F sm th (zero_ _),
  GlobalParityReflectedRecords.record (G F) (small F sm _) (narrow F th _))
theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀(q:ℕ) (F:CNF (Fin q)) (sm:∀v,Fintype.card (Fiber F v)≤3) (th:∀c∈F,c.length≤3),
      q≤(write F).length→Fields.bits (f (Fields.word (write F)))=wire (request F sm th):=by
  let P:=GlobalParityReflectedRecords.program;let s:=PermissionExposedNativeHost.start;let n:=PermissionExposedNativeHost.length_
  let A:=family_ P s n;let v:=ports n
  obtain ⟨C,e,run_⟩:=FamilyFile.files A v
  refine ⟨FamilyFile.transducer A v,FamilyFile.output A v,fun x=>Fields.word (FamilyFile.original A v x),C,e,run_,?_⟩
  intro q F sm th fee;rw [Fields.bits_word,bytes_ F th fee];apply congrArg wire
  apply Prod.ext
  · exact PermissionExposedNativeQueries.sheet_ F sm th (zero_ _)
  · dsimp only [request_,request,PermissionExposedHostData.file,Prod.snd,Prod.fst]
    apply GlobalParityReflectedRecords.computed (G F) (small F sm _) (narrow F th _)
def geo:=PermissionExposedNativeSlots.geo (G F) (small F sm _) (narrow F th _)
theorem lowest (used:Function.Surjective (owner F)) (pol:ExposureSeats.Units (geo F sm th).slot→Bool) (depth p H dt:ℕ):
    (GlobalParityNativeAddress.word (G F) (geo F sm th) pol depth (PermissionExposedRun.precision (G F) p H dt-1)).val%2=
    Nat.card {x//Holds F x}%2:=by
  rw [GlobalParityNativeAddress.original,PermissionFixedEmptyPath.sample_count F used]
#print axioms ordinary
#print axioms lowest
end Paper7.GlobalParityReflectedQuery
end

