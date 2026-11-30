import Paper7.DNNFExplicitCircuitProgram
import Paper7.DNNFExplicitCircuitDecoder
import Paper7.DNNFExplicitCounterRuntime
import Paper7.DNNFExplicitPrintedFormula

namespace Paper7.DNNF.Explicit.CircuitFile
open WordSimulation.MultiTape CounterCode Stmt

def codeControl := Stmt.control (Compact.bits statement)
def instructions := Compact.program statement
def entry := Compact.label statement 0
def exitLabel := Compact.label statement statement.size

def machine := Generation.CounterRuntime.machine codeControl instructions entry

def initial (N : ℕ) := Generation.CounterRuntime.initial codeControl entry (BinaryLoader.binary N)

def finalStore (N : ℕ) := CounterBank.bank ⟨N,N,0,0,0⟩ 0 0 0 (file (Printed.entries N))
def final (N : ℕ) := Generation.CounterRuntime.final codeControl instructions exitLabel (BinaryLoader.binary N) (finalStore N)

theorem clock_bound (N : ℕ) :
    N.size*(4*N+3)+5+(2048*(N+1)^4+7)≤2064*(N+1)^4 := by
  have size:N.size≤N:=Nat.size_le.mpr Nat.lt_two_pow_self
  have bound:=Nat.mul_le_mul_right (4*N+3) size
  nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^4)]

theorem uniform (N : ℕ) :
    ∃u,u≤2064*(N+1)^4 ∧ WordSimulation.MultiTape.run machine (initial N) u=final N ∧
      machine.table.get (code (read (final N)))=none ∧
      ∀z h,(final N).tape 13 z h=CounterBank.digits (Streaming.sym none (file (Printed.entries N)) z) h := by
  obtain ⟨t,bound,does⟩:=program_run N
  have actual:=Compact.ordinary (b:=1) CounterBank.digits none does
  have ordinary:WordSimulation.MultiTape.run (CounterCode.machine (Generation.CounterRuntime.controller codeControl) instructions)
      (Generation.CounterRuntime.smallStart codeControl instructions entry (BinaryLoader.value (BinaryLoader.binary N) 0)) t=
      Generation.CounterRuntime.endSmall codeControl instructions exitLabel (finalStore N):=by
    simpa only [BinaryLoader.binary_value,Generation.CounterRuntime.smallStart,Generation.CounterRuntime.endSmall,
      Generation.CounterRuntime.controller,Compact.target,codeControl,instructions,entry,exitLabel,finalStore] using actual.1
  obtain ⟨u,cap,result,stop⟩:=Generation.CounterRuntime.run codeControl instructions entry exitLabel
    (BinaryLoader.binary N) t (finalStore N) ordinary (Compact.halt statement)
  have billed:u≤N.size*(4*N+3)+5+(2048*(N+1)^4+7):=by
    have loaded:=BinaryLoader.binary_work N
    omega
  refine ⟨u,billed.trans (clock_bound N),result,stop,?_⟩
  intro z h
  exact Generation.CounterRuntime.output codeControl instructions exitLabel _ (finalStore N) z h

theorem input_heads (N : ℕ) (i : Fin 14) : (initial N).head i=0 := Generation.CounterRuntime.input_heads _ _ _ _

theorem input_tapes (N : ℕ) (i : Fin 14) (z : ℤ) (h : Fin 2) :
    (initial N).tape i z h=if i=0 then BinaryLoader.input (BinaryLoader.binary N) z h else false :=
  Generation.CounterRuntime.input_tapes _ _ _ _ _ _

theorem input_control (N : ℕ) : (initial N).register=(initial 0).register := rfl

theorem size (N : ℕ) : (rows (Printed.entries N)).length≤28*(N*N)+1 := by
  rw [rows_length]
  have h:=Printed.entries_length N
  omega

theorem decoded (N : ℕ) :
    readRows (28*(N*N)+1) (file (Printed.entries N))=some (rows (Printed.entries N)) :=
  read_rows _ _ (size N)

theorem semantic (N : ℕ) [NeZero N] (x : Square N→Bool) :
    (execute (x ∘ Printed.vertex N) (rows (Printed.entries N)) []).head?=some true ↔
      PinnedCNF.modelCount (Printed.formula N x)=1 := by
  classical
  have edges:(Printed.entries N).all (fun e=>x (Printed.vertex N e.1) || x (Printed.vertex N e.2))=true↔
      (graph N).pos x:=by
    rw [List.all_eq_true]
    simpa only [List.forall_mem_map,Printed.edge,Bool.or_eq_true] using Printed.entries_pos N x
  rw [complete,Option.some.injEq]
  change (Printed.entries N).all (fun e=>x (Printed.vertex N e.1) || x (Printed.vertex N e.2))=true↔_
  rw [edges,Printed.formula_count]
  split_ifs <;> simp_all

#print axioms uniform
#print axioms decoded
#print axioms semantic
end Paper7.DNNF.Explicit.CircuitFile
