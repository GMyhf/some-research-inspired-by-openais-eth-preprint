import CertificateTapeLookup
import Paper7.WordClassPhysicalLists
import Paper7.OrdinaryMenuFilterFiles

noncomputable section
namespace Paper7.DiagonalFrontend.FiberSuccessorTape
open NativeDfsControl.Files NativeValueOracle WordClass.Physical
open MainUniform Numbers

variable {A : Type} (raw : A→Word) (N : A→Nat)
variable (mask : (a : A)→Fin (N a)→Bool)

/-- A final reserved candidate stands for wrap to the root. Thus the
first selected position always exists, including for an empty fiber
or when the original occurrence is already last in its fiber. -/
def first (guarantee : ∀ a, 0<(NativePhysicalSlots.slots (mask a)).length)
    (a : A) : Fin (N a) :=
  NativePhysicalSlots.physical (mask a) ⟨0,guarantee a⟩

/-- Fixed, ordinary machine for a search over the physically measured
range. In particular it does not receive the list of valid candidates
or a precomputed smallest rank. The `flags` printer must actually
compute each candidate match from the indexed source. -/
theorem first_file (size : Num raw N)
    (flags : Flag (indexed raw N) (fun q=>mask q.1 q.2))
    (guarantee : ∀ a, 0<(NativePhysicalSlots.slots (mask a)).length) :
    Num raw (fun a=>(first N mask guarantee a).val) := by
  have bank := WordClass.Physical.vector raw N mask size flags
  exact OrdinaryMenuPublic.MaskFiles.locate mask size bank (fun a=>⟨0,guarantee a⟩)
    (constant raw [])

theorem successor_file (size : Num raw N)
    (flags : Flag (indexed raw N) (fun q=>mask q.1 q.2))
    (guarantee : ∀ a, 0<(NativePhysicalSlots.slots (mask a)).length)
    (answer : (a : A)→Fin (N a)→Nat)
    (valueFile : Num (indexed raw N) (fun q=>answer q.1 q.2)) :
    Num raw (fun a=>answer a (first N mask guarantee a)) := by
  let choose : A→At N := fun a=>⟨a,first N mask guarantee a⟩
  exact ((copy raw).both (first_file raw N mask size flags guarantee)).then_
    (valueFile.reindex choose)

#print axioms first_file
#print axioms successor_file
end Paper7.DiagonalFrontend.FiberSuccessorTape
