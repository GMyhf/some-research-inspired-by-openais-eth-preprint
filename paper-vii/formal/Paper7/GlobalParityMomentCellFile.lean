import Paper7.GlobalParityMomentTranscript
import Paper7.NativeDfsFileArguments
import Paper7.NativePhysicalStreamFile

/-! A fixed ordinary machine takes the received moment bits. It constructs
the trace-one tower multiplication table and emits the requested binary
matrix coefficient on its actual output tape. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl.Files GlobalParityBinaryTower GlobalParityFieldArithmetic GlobalParityFieldMachine
open PermissionModulusPredicate QuadraticVerifier.RankReduction.Tape NativeBinary NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Cell where
  i:ℕ
  d:ℕ
  x:Fin d→(tower i).K
  r:Fin d
  a:Fin (width i)
  b:Fin (width i)
def Cell.ns (q:Cell):Fin 5→ℕ:=![width q.i,q.d,q.r.val,q.a.val,q.b.val]
def Cell.bytes (q:Cell):=transcript q.i q.x
def Cell.value (q:Cell):=bit (coefficient (tower q.i) (q.x q.r) q.a q.b)
def CM:Term 5:=.var 0
def tableAt:Term 5:=(Term.var 1).times CM
def endTable:Term 5:=afterTable tableAt CM
def coefficientTest:Test 5:=cellTest CM tableAt (.var 2) (.var 3) (.var 4)
def coefficientMachine:Family 5:=.seq (circuit tableAt CM) (coefficientTest.program endTable)
theorem computed_cell (q:Cell):
    rows 0 (memory q.bytes) (coefficientMachine.rows q.ns) (endTable.eval q.ns:ℕ)=q.value:=by
  let i:=q.i;let M:=width i;let v:=q.ns;let K:=endTable.eval v;let B:=tableAt.eval v
  let m:=memory q.bytes;let m1:=rows 0 m ((circuit tableAt CM).rows v)
  have sz:CM.eval v=M:=rfl
  have table_:B=q.d*M:=by dsimp only [B,tableAt];rw [Term.times_value];rfl
  have keep:=known i tableAt CM v m sz
  have safe:B≤K:=by
    change B≤(afterTable tableAt CM).eval v;rw [room];exact Nat.le_add_right ..
  have slots (j:Fin M):q.r.val*M+j.val<B:=by
    rw [table_];have c:=Nat.mul_le_mul_right M q.r.isLt;rw [Nat.succ_mul] at c;omega
  have read_ (j:Fin M):q.r.val*M+j.val<K ∧ m1 (q.r.val*M+j.val:ℕ)=bit ((tower i).coords (q.x q.r) j):=
    ⟨(slots j).trans_le safe,(keep.1 _ (slots j)).trans (at_coordinate i q.x q.r j)⟩
  have correct:=cell_checked i CM tableAt (.var 2) (.var 3) (.var 4) v K m1 sz (q.x q.r) q.a q.b rfl rfl read_ keep.2
  obtain ⟨read,_⟩:=coefficientTest.exec endTable v m1 K le_rfl correct.1 m1 (fun j _=>rfl)
  change rows 0 m (coefficientMachine.rows v) (K:ℕ)=q.value
  simp only [coefficientMachine,Family.rows,rows_append];exact read.trans correct.2
def cellInput (q:Cell):=RawFamily.binarySource (by decide:5≤252) q.ns q.bytes
theorem cell_file:Prints (fun q=>Fields.bits (cellInput q)) (fun q=>[q.value]):=by
  let bound:=endTable.plus (.constant 1)
  obtain ⟨D,o,f,C,e,clock,done_⟩:=physical (by decide:5≤252) coefficientMachine
    (interval endTable (.constant 1)) (.constant 1) bound
  apply (copy (fun q=>Fields.bits (cellInput q))).raw clock
  intro q
  have send_:=done_ q.ns q.bytes (show 0<1 by decide)
  have field:=interval_ endTable (.constant 1) 1 q.ns (rows 0 (memory q.bytes) (coefficientMachine.rows q.ns)) (bound.eval q.ns) le_rfl le_rfl
  apply send_.trans (field.trans _)
  change [rows 0 (memory q.bytes) (coefficientMachine.rows q.ns) (endTable.eval q.ns:ℕ)]=[q.value]
  rw [computed_cell]
#print axioms cell_file
end Paper7.GlobalParityMoment
end
