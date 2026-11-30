import Paper7.PermissionFixedIndexedPrinter
import Paper7.PermissionFixedShapeHeader
import Paper7.PermissionFixedPhysicalMap
import Paper7.PermissionFixedTotalModels
import Paper7.PermissionFixedTotalPrinter
import Paper7.AlgebraPermissionRightHostFile

/-! From the charged public shape and the original sign-bearing bits, one
fixed ordinary machine returns the padded formula and its complete compact
right-endpoint geometry. Its unique free models are the original witnesses. -/
namespace Paper7.PermissionFixedTotalHost
open PermissionFixedTotalModels PermissionFixedTotalModels.Instance PermissionFixedPhysicalMap
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Relativized Counter
open WordSimulation WordSimulation.MultiTape WordSimulation.PackedLog.Reply.PublicFile
open PermissionFixedShapePrinter
def shape (I:Instance):List Bool:=List.replicate I.s true
def raw (I:Instance):Input:=Fields.word (Tagged.pairWord (shape I) I.public_)
def native (C e:ℕ) (I:Instance):Input:=Fields.word (PermissionIndexedFile.write (I.target C e))
noncomputable def host (C e:ℕ) (I:Instance):Input:=Fields.word (PermissionRightHostFile.file (I.target C e))
theorem named_ (C e:ℕ):Computed (fun I=>Fields.word (shape I)) (fun I=>Fields.word (CircuitEncoding.Code.write (I.circ C e))):=by
  apply compose (y:=fun I=>source I.s)
  · obtain ⟨K,d,run_⟩:=Raw.files PermissionFixedShapeHeader.gen
    apply from_total _ _ _ _ _ K d run_;intro I
    rw [PermissionFixedShapeHeader.actual,Fields.word_bits]
    change source (shape I).length=_;rw [shape,List.length_replicate]
  · obtain ⟨M,o,K,d,run_⟩:=PermissionFixedTotalPrinter.ordinary C e
    exact ⟨M,o,K,d,fun I=>(run_ I.s).1⟩
theorem indexed (C e:ℕ):Computed raw (native C e):=by
  let file_ (I:Instance):=CircuitEncoding.Code.write (I.circ C e)
  have joined:=append_public shape file_ Instance.public_ (named_ C e)
  obtain ⟨M,o,f,K,d,run_,last⟩:=PermissionFixedIndexedPrinter.original
  apply compose joined (from_total _ _ M o f K d run_ ?_)
  intro I;exact last I.arity (I.circ C e) I.buf I.public_ I.space (I.named_fit C e)
theorem whole (C e:ℕ):Computed raw (host C e):=by
  obtain ⟨M,o,f,K,d,run_,out⟩:=PermissionRightHostFile.ordinary
  apply compose (indexed C e) (from_total _ _ M o f K d run_ ?_)
  intro I
  let F:=I.base C e;let G:=I.target C e
  have used:=PermissionFixedPhaseDegree.used F
  have three:=PermissionFixedPhaseDegree.three F (PermissionFixedNamedCNF.arity (I.circ C e) I.buf I.public_ I.space)
  have got:=out _ G (PermissionFixedNamedBridge.Instance.fits G used) used three
  rw [←Fields.word_bits (f (native C e I))];exact congrArg Fields.word got
theorem original:∃C e:ℕ,Computed raw (host C e) ∧ ∀I:Instance,Nat.card {x//DefinitionalCNF.Holds (I.target C e) x}=I.count:=by
  obtain ⟨C,e,val⟩:=Instance.counted;exact ⟨C,e,whole C e,val⟩
#print axioms original
end Paper7.PermissionFixedTotalHost

