import NativeDescriptorMonomials
import NativeIncidenceEnvelope

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files
open NativeIncidenceEnvelope
open NativeHighTerm (mask)
open NativeSupportNormalize (records)

def keepScope (a : Row) : Scope :=
  ⟨a.n,fun i=>decide (i∈scope a.ts)⟩

/-- Full monomial probe source: raw original test row, no advised scope,
    selected assignments, or precomputed monomial counts. -/
theorem measured_row : Computes Row.file (fun a=>bank (keepScope a) a.ts) := by
  let p := copy Row.file
  have prep : Computes Row.file (fun a=>pair (keepScope a).raw (records a.ts)) :=
    computes_scope.both p.second.computes
  exact prep.then_ (measured_bank.reindex
    (fun a : Row => ⟨keepScope a,a.ts⟩))

theorem sought_variable_used (a : Row) (j : (keepScope a).small) :
    ∃ t∈a.ts,(keepScope a).slots.get j ∈ t := by
  let k := (keepScope a).slots.get j
  have h : k∈(keepScope a).slots := List.get_mem ..
  have keep := (NativePhysicalSlots.member (keepScope a).keep k).mp h
  exact (scope_mem a.ts k).mp (of_decide_eq_true keep)

#print axioms measured_row
#print axioms sought_variable_used
end SharpETH.Compact.NativeDescriptorMonomials