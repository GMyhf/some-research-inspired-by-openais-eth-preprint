import Paper7.NormalBarrierTruncatedDirectory
import Paper7.NormalBarrierFieldParameters
import Paper7.NativeDfsRootBaseRing

/-! The actual local private-sum machine exports all original jet
coefficients. The auxiliary U coordinates are read at zero and every
V coefficient is physically written, including its high positions. -/
noncomputable section
namespace Paper7.NormalBarrier.TruncatedDirectory
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeValueOracle WordClass.Physical NativeDfsLagrange.Original PermissionJetRingRegisters
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

def Query.arr (a : Query) := array (PermissionModulusLift.lifted a.directory.scale)
  (PermissionModulusLift.monic a.directory.scale) (real_degree a.directory.scale) a.job.value
def Query.answer (a : Query) := PermissionCoordinateInput.words a.directory.precision a.directory.ell
  (fun j=>a.arr j 0)
def Query.returnFile (a : Query) := pair a.job.answer a.source

theorem exported : Prints Query.returnFile Query.answer := by
  let s:=Query.returnFile
  have old:Prints s (fun a=>a.source):=(copy s).second
  have context:=old.then_ (EntryDirectory.context_.reindex Query.file)
  have scale:Num s (fun a=>a.directory.scale):=context.first
  have p:Num s (fun a=>a.directory.precision):=context.second.first
  have ell:Num s (fun a=>a.directory.ell):=context.second.second
  have size:=FieldParameters.maximum (constant s (tally 2)) scale
  have degree:Num s (fun a=>PermissionModulusSchedule.degree a.directory.scale):=
    Capped.totalize (MainUniform.Numbers.mul (MainUniform.Numbers.const s 4)
      (FieldParameters.logarithm size).computes)
  exact ReturnWord.ordinary s (fun a=>a.directory.precision) (fun a=>a.directory.ell)
    (fun a=>PermissionModulusSchedule.degree a.directory.scale) Query.arr p ell degree (copy s).first
    (fun a=>(PermissionModulusSchedule.capacity a.directory.scale).2.2.1)

theorem complete : DensePacketRing.Timed Query.source Query.answer
    (fun a=>2^(a.directory.programs a.index).hidden+1) :=
  timed.after exported.computes (fun _=>Nat.succ_pos _)

end Paper7.NormalBarrier.TruncatedDirectory
#print axioms Paper7.NormalBarrier.TruncatedDirectory.complete
