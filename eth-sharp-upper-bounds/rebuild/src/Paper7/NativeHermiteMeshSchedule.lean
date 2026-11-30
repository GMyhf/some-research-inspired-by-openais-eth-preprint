import Paper7.NativeDfsPointMenu
import Paper7.NativeDfsPointFile

/-! The centered-grid radius, level cutoff, maximum slope and local
order are read from the schedule computed at the current graph. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open NativeDfsSchedule NativeDfsSchedule.Point NativeDfsNetwork.Scan NativePhysicalSlots.Stream NativePhysicalSlots.File
open NativeMesh NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Public PermissionBarePhysicalField
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def dimensions (a u h i j m:ℕ):Fin 7→ℕ:=![2^a,a,u,h,i,j,m]
def scheduleFields:Fin 7→Cell 8:=![K,exponentCell (.var 5),levelCell (.var 5),H,input (.var 6),input (.var 7),multiplicity]

theorem scheduled:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin D o f (fun N=>A*(N+1)^b) ∧
    ∀(v:Fin 8→ℕ) (raw:List Bool),0<v 4→v 4≤v 3→NativePrinted.leafThreshold (v 3) (v 3/v 4).log2<v 0→0<(v 3/v 4).log2→
    ∀t:Points (NativePrinted.exponent (v 3/v 4).log2 (v 5)) (NativePrinted.levels (v 3/v 4).log2 (v 5)),v 6=t.val.val→
    let a:=NativePrinted.exponent (v 3/v 4).log2 (v 5);let u:=NativePrinted.levels (v 3/v 4).log2 (v 5);let h:=height (v 0) u
    f (RawFamily.binarySource (by decide:8≤252) v raw)=RawFamily.binarySource (by decide:7≤252) (dimensions a u h t.val.val (v 7) (count h t)) []:=by
  let hk:7≤252:=by decide
  let limit:=addLimits scheduleFields
  obtain ⟨D,o,f,A,b,clock,write⟩:=physical (by decide:8≤252) computed (fieldFrame hk scheduleFields skip_) limit lastRow
  refine ⟨D,o,f,A,b,clock,?_⟩;intro v raw pos live act large t at_ a u h
  let ram:=rows 0 (memory raw) (computed.rows v);let C:=lastRow.eval v;let ns:=dimensions a u h t.val.val (v 7) (count h t)
  obtain ⟨rs,_⟩:=values v (memory raw) pos live act large t at_
  have k_:Exact K v ram C (2^a):=rs 2
  have a_:Exact (exponentCell (.var 5)) v ram C a:=rs 1
  have u_:Exact (levelCell (.var 5)) v ram C u:=rs 0
  have h_:Exact H v ram C h:=rs 5
  have m_:Exact multiplicity v ram C (count h t):=rs 6
  have loc:Exact (input (.var 6)) v ram C t.val.val:=at_ ▸ entered (.var 6) v ram C
  have ok (i:Fin 7):Exact (scheduleFields i) v ram C (ns i):=by
    fin_cases i <;> first | exact k_ | exact a_ | exact u_ | exact h_ | exact loc | exact m_ | exact entered ..
  have bound (i:Fin 7):ns i<limit.eval v:=(ok i).1.trans_le (within scheduleFields v i)
  have out:=field_frame hk scheduleFields skip_ (limit.eval v) v ram C ns ok bound
  rw [skipped] at out
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word ((write v raw ((Nat.zero_le _).trans_lt (bound 0))).trans out)).trans (Fields.word_bits _))
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.scheduled
