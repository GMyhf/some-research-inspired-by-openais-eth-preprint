import Paper7.GlobalLayoutNativeForm
noncomputable section
namespace Paper7.GlobalLayout.SignedMedia
open SignedSource CNFPorts NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeValueOracle
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeBinary WordClass.Advice
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeNetwork NativeOrder
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

attribute [local irreducible] GlobalParitySignedModels.whole GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw PermissionDiagonalOrder.total PermissionExposedNamedFile.padded
set_option maxHeartbeats 130000
def input (j:Job):OriginalForm:=given (SignedSource.F j) (SignedSource.ready j)
abbrev plain (j:Job):=SignedSource.ordinary j
abbrev pad (j:Job):=(input j).pad
abbrev actual (j:Job):=(input j).actual
abbrev r (j:Job):=(input j).r
def answer (j:Job):Files.Word:=(input j).answer
def paired (j:Job):Files.Word:=pair (SignedSource.source j) (answer j)
def target (j:Job):Files.Word:=Fields.natField (count_ j)
theorem originalInput (j:Job):(input j).input=plain j:=rfl
theorem fromSigns:Prints SignedSource.source (OriginalForm.src∘input):=
  SignedSource.prepare.congr (fun j=>congrArg CNFPorts.source (originalInput j).symm)
theorem prep:Prints SignedSource.source (FixedLegal.source∘actual):=fromSigns.then_ (prepareForm.reindex input)
theorem solve (hyp:CountsInFP):Prints SignedSource.source answer:=fromSigns.then_ ((solveForm hyp).reindex input)
theorem originalCount (j:Job):(input j).val=count_ j:=rfl
theorem preserved (j:Job):Nat.card (OrdinaryPermissions.model (pad j).val.F)=count_ j:=
  (preserveForm (input j)).trans (originalCount j)
theorem count_room (j:Job):count_ j<2^CNFLocal.precision (pad j):=by
  rw [←preserved];exact strictCount (pad j)
theorem realCount (j:Job):let b:=(r j).level
    contraction (Placed.net b.s b.L b.H)=(count_ j:b.ring):=
  (originalForm (input j)).trans (congrArg (fun n:ℕ=>(n:(r j).level.ring)) (originalCount j))
end Paper7.GlobalLayout.SignedMedia
#print axioms Paper7.GlobalLayout.SignedMedia.solve
#print axioms Paper7.GlobalLayout.SignedMedia.realCount
