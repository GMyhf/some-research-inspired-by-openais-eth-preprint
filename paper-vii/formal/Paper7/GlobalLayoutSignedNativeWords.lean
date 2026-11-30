import Paper7.GlobalLayoutSignedNative
/-! Assemble the public header and recover the root word from the reply. -/
noncomputable section
namespace Paper7.GlobalLayout.SignedMedia
open SignedSource CNFPorts NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeValueOracle
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeBinary WordClass.Advice
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeNetwork NativeOrder
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw PermissionDiagonalOrder.total
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

set_option maxHeartbeats 85000
theorem restore:Prints paired (FixedGeometry.reply∘r):=by
  have rootFile:=((copy paired).first.then_ prep).then_ (FixedLegal.boot.reindex actual)
  exact (copy paired).second.first.both (rootFile.both (copy paired).second.second)

theorem recovered:Prints paired (fun j=>(CNFDirect.problem (pad j)).out):=by
  apply (restore.then_ (NativeDecode.rootWord.reindex r)).congr
  intro j;change (FixedLegal.level (actual j)).before.file=_
  rw [FixedLegal.before];exact seed_file _

end Paper7.GlobalLayout.SignedMedia
#print axioms Paper7.GlobalLayout.SignedMedia.recovered
