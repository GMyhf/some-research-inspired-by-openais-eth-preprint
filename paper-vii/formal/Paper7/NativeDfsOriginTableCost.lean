import Paper7.NativeDfsOriginTableInitial
import Paper7.NativeFamilyAddressBounds
import Paper7.NativeGraphOriginalSize

/-! Bound the entire local accumulator by the measured original
parent header, including the true mesh height and radius. -/
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages

namespace Parent
theorem fields_bounded (q:Parent) (i:Fin 7):q.params i≤q.source.length:=by
  change q.params i≤(Fields.bits (RawFamily.binarySource (by decide:7≤252) q.params [])).length
  rw [Fields.bits,List.length_ofFn,NativeGraphQuery.wire_size]
  fin_cases i <;> simp only [params,NativeGraphQuery.fieldSum,List.length_nil] <;> omega

theorem accumulator_bound:∃A e:ℕ,∀q:Parent,q.C*(q.B+q.p)≤A*(q.source.length+1)^e:=by
  obtain ⟨A,e,pay⟩:=(NativeFamilyBounds.termFee sizeT).polynomial
  refine ⟨A,e,?_⟩
  intro q
  have small:=NativeFamilyBounds.term_bound sizeT q.params q.source.length (fields_bounded q)
  rw [size_measured,Nat.mul_comm] at small
  exact small.trans (pay q.source.length)

end Parent
end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.Parent.accumulator_bound
