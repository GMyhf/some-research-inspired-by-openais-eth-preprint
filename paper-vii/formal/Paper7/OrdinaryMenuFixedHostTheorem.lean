import Paper7.OrdinaryMenuOriginalBarePhysical
import Paper7.OrdinaryMenuBareFixedReduction

/-! The same total language reads every original permission host and recovers every counting function on the parsimonious regular planar images. The actual list on each image obeys the printed query bound before replies arrive. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.FixedSigns
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open LiteralFiles LiteralFiles.OriginalAllSizes OrdinaryMenuDiagonal OrdinaryMenuDiagonal.PermissionRaw
open PermissionModulusSchedule

theorem fixed_counting_language:
    ∃T:Files.Word→Bool,DigitClass T ∧ BareAt T ∧
      ∀F:Input→ℕ,SharpP F→∃a:Input→Matrix.RegularHost,∃h:Input→Host,
        (∀x,(h x).val=Matrix.result (a x) ∧ restricted (h x).val ∧ (root (h x)).models=F x) ∧
        Prints Fields.bits (fun x=>(a x).val.raw) ∧
        Prints Fields.bits (fun x=>FoldFiles.frames (batch (h x))) ∧
        (∀x,(batch (h x)).length≤(2*2^(root (h x)).l.a)*((root (h x)).l.M*(2*2^(root (h x)).l.a-1)+1)*
          degree (root (h x)).l.variables_*maximum (h x)) ∧
        Prints (fun x=>pair (Fields.bits x) ((batch (h x)).map T)) (fun x=>Fields.natField (F x)):=by
  obtain ⟨T,small,large,power⟩:=Original.exact_class
  refine ⟨T,power,bare_at small large,?_⟩
  intro F sharp
  obtain ⟨a,h,counts,graphs,asks,post⟩:=complete_batch F sharp
  exact ⟨a,h,counts,graphs,asks,fun x=>original_bound (h x),post T (fun q _=>large q)⟩

#print axioms fixed_counting_language
end Paper7.OrdinaryMenuPublic.FixedSigns
