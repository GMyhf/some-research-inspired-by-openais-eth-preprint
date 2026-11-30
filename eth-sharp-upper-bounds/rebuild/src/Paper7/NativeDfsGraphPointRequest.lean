import Paper7.NativeDfsGraphPointPayload
import Paper7.NativeDfsScheduledChild

/-! The source field now names a concrete residue slot. The machine
derives its retained coordinate and passes the preserved, compact
incidence records to the ordinary graph constructor. -/
noncomputable section
namespace Paper7.NativeDfsSchedule.Point
open NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphFrame NativeGraphTrial NativeBinary NativeDfsNetwork.Scan
open NativeMesh NativePole WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter PermissionBarePhysicalField
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def graphFields:Fin 8→Cell 8:=![input (.var 0),input (.var 1),input (.var 2),input (.var 3),input (.var 4),input (.var 5),I,input (.var 7)]
theorem coordinate {l j:ℕ}:NativePrinted.levels l j≤NativePrinted.exponent l j:=by
  have last:=Finset.single_le_sum (f:=NativePrinted.levels l) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  exact last.trans (Nat.le_mul_of_pos_left _ (by decide:0<2))

def layer {l j:ℕ} (t:Points (NativePrinted.exponent l j) (NativePrinted.levels l j)):Fin (NativePrinted.exponent l j):=
  ⟨level _ t.val,t.property.2.trans_le coordinate⟩

theorem graph_request:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀(v:Fin 8→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool),0<v 4→v 4≤v 3→
    NativePrinted.leafThreshold (v 3) (v 3/v 4).log2<v 0→0<(v 3/v 4).log2→
    ∀t:Points (NativePrinted.exponent (v 3/v 4).log2 (v 5)) (NativePrinted.levels (v 3/v 4).log2 (v 5)),v 6=t.val.val→
    f (RawFamily.binarySource (by decide:8≤252) v (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:8≤252) (dims (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (layer t).val (v 7)) (rawEdges x y Y X):=by
  let hk:8≤252:=by decide
  let plan:=fieldFrame hk graphFields sourceBits
  obtain ⟨Z,o,f,A,b,T,writes⟩:=physical hk computed plan sourceBudget lastRow
  refine ⟨Z,o,f,A,b,T,?_⟩;intro v x y Y X pos live active large t loc
  let xs:=rawEdges x y Y X;let m:=rows 0 (memory xs) (computed.rows v);let C:=lastRow.eval v;let U:=sourceBudget.eval v
  let ns:=dims (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (layer t).val (v 7)
  obtain ⟨rs,_⟩:=values v (memory xs) pos live active large t loc
  have coord_:Exact I v m C (layer t).val:=rs 3
  have gf (i:Fin 8):Exact (graphFields i) v m C (ns i):=by fin_cases i <;>first | exact coord_ | exact entered ..
  have small:(layer t).val<U:=(layer t).isLt.trans_le ((NativePrinted.exponent_bound ..).trans ((Nat.log2_le_self _).trans ((Nat.div_le_self ..).trans (enough v 3).le)))
  have room (i:Fin 8):ns i<U:=by fin_cases i <;>first | exact small | exact enough v _
  have printed:=writes v xs ((Nat.zero_le _).trans_lt (enough v 0))
  have frame_:=field_frame hk graphFields sourceBits U v m C ns gf room
  rw [incidence v x y Y X pos live] at frame_
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (printed.trans frame_)).trans (Fields.word_bits _))
end Paper7.NativeDfsSchedule.Point
#print axioms Paper7.NativeDfsSchedule.Point.graph_request
