import Paper7.OrdinaryMenuFixedHostTheorem
import Paper7.OrdinaryMenuBarePhysicalDecoder

/-! One total language simultaneously decodes every raw permission job, every graph at its original order, and every parsimonious counting reduction with the original complete-query bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open LiteralFiles LiteralFiles.OriginalAllSizes OrdinaryMenuDiagonal OrdinaryMenuDiagonal.PermissionRaw
open GlobalParityHamiltonianHard PermissionModulusSchedule
attribute [local irreducible] Prints Computes PermissionRaw.source AllRoots.questions AllRoots.ownFile

theorem universal_language:
    ∃T:Files.Word→Bool,DigitClass T ∧ BareAt T ∧
      Prints PermissionRaw.source (fun j=>FoldFiles.frames (AllRoots.questions j)) ∧
      Prints (AllRoots.answered T) (fun j=>Fields.natField (AllRoots.exactCount j)) ∧
      Prints (AllRoots.answered T∘AllRoots.ownFile)
        (fun g=>Fields.natField (Nat.card (Supported g.adjacency))) ∧
      ∀F:Input→ℕ,SharpP F→∃a:Input→Matrix.RegularHost,∃h:Input→Host,
        (∀x,(h x).val=Matrix.result (a x) ∧ restricted (h x).val ∧ (root (h x)).models=F x) ∧
        Prints Fields.bits (fun x=>(a x).val.raw) ∧
        Prints Fields.bits (fun x=>FoldFiles.frames (batch (h x))) ∧
        (∀x,(batch (h x)).length≤(2*2^(root (h x)).l.a)*((root (h x)).l.M*(2*2^(root (h x)).l.a-1)+1)*
          degree (root (h x)).l.variables_*maximum (h x)) ∧
        Prints (fun x=>pair (Fields.bits x) ((batch (h x)).map T)) (fun x=>Fields.natField (F x)):=by
  obtain ⟨T,power,valid,hard⟩:=fixed_counting_language
  obtain ⟨questions,raw,own⟩:=physical_decoder valid
  exact ⟨T,power,valid,questions,raw,own,hard⟩

#print axioms universal_language
end Paper7.OrdinaryMenuPublic.FixedSigns
