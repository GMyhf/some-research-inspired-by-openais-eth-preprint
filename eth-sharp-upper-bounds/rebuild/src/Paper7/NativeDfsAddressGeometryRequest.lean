import Paper7.NativeDfsGraphPointRequest
import Paper7.NativeDfsPointScan

/-! Measure the chosen mesh point and preserve the original incidence
records while preparing the ordinary packet-count computation. -/
noncomputable section
namespace Paper7.NativeDfsSchedule.Point.Cursor
open NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphFrame NativeGraphQuery NativeGraphTrial NativeBinary NativeMesh NativeDfsNetwork.Scan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter PermissionBarePhysicalField
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def numeric:Fin 14→Cell 8:=
  ![input (.var 0),input (.var 1),input (.var 2),exponentCell (.var 5),childWidth,input (.constant 0),input (.constant 0),
    I,K,input (.constant 0),input (.constant 0),input (.constant 0),input (.constant 0),input (.constant 0)]
def envelope (E V B w:ℕ) (t:Points a u):Fin 14→ℕ:=
  given E V B a (w+NativeBudget.extra E t) 0 0 (NativePole.level (NativePackets.origin a) t.val) (2^a) 0 0 0 0 0
def budget:Term 8:=sourceBudget.plus (addLimits numeric)
def body:Plan 8:=NativeGraphEmbed.place sourceBits Term.var (.constant 0) sourceBudget

theorem survey:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀(v:Fin 8→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool),0<v 4→v 4≤v 3→
    NativePrinted.leafThreshold (v 3) (v 3/v 4).log2<v 0→0<(v 3/v 4).log2→
    ∀t:Points (NativePrinted.exponent (v 3/v 4).log2 (v 5)) (NativePrinted.levels (v 3/v 4).log2 (v 5)),v 6=t.val.val→
    f (RawFamily.binarySource (by decide:8≤252) v (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:14≤252) (envelope (v 0) (v 1) (v 2) (v 7) t) (rawEdges x y Y X):=by
  let hk:14≤252:=by decide
  obtain ⟨Z,o,f,A,b,prep,writes⟩:=physical (by decide:8≤252) computed (fieldFrame hk numeric body) budget lastRow
  refine ⟨Z,o,f,A,b,prep,?_⟩;intro v x y Y X pos live act large t at_
  let xs:=rawEdges x y Y X;let m:=rows 0 (memory xs) (computed.rows v);let C:=lastRow.eval v
  let q:=envelope (v 0) (v 1) (v 2) (v 7) t
  obtain ⟨rs,_⟩:=values v (memory xs) pos live act large t at_
  have exp_:Exact (exponentCell (.var 5)) v m C (NativePrinted.exponent (v 3/v 4).log2 (v 5)):=rs 1
  have height_:Exact K v m C (2^(NativePrinted.exponent (v 3/v 4).log2 (v 5))):=rs 2
  have level_:Exact I v m C (NativePole.level _ t.val):=rs 3
  have work_:Exact childWidth v m C (v 7+NativeBudget.extra (v 0) t):=rs 7
  have ok (i:Fin 14):Exact (numeric i) v m C (q i):=by
    fin_cases i <;>first | exact exp_ | exact height_ | exact level_ | exact work_ | exact entered ..
  have room:sourceBudget.eval v≤budget.eval v:=Nat.le_add_right .. 
  have small (i:Fin 14):q i<budget.eval v:=(ok i).1.trans_le ((within numeric v i).trans (Nat.le_add_left ..))
  have copied:=NativeGraphEmbed.printed sourceBits (fun i=>Term.var i) (.constant 0) sourceBudget v m m C C (budget.eval v)
    (Nat.zero_add C).symm (fun j _=>by change m (0+j:ℕ)=m j;rw [Nat.zero_add]) room
  change text_ (budget.eval v) m C body v=text_ (sourceBudget.eval v) m C sourceBits v at copied
  have fr:=field_frame hk numeric body (budget.eval v) v m C q ok small
  rw [copied,incidence v x y Y X pos live] at fr
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word ((writes v xs ((Nat.zero_le _).trans_lt (small 0))).trans fr)).trans (Fields.word_bits _))
end Paper7.NativeDfsSchedule.Point.Cursor
#print axioms Paper7.NativeDfsSchedule.Point.Cursor.survey
