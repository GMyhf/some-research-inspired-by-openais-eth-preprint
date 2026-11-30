import Paper7.CircuitOracleCompactMarkGate
import Paper7.CircuitOracleGateLimits

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Gates SharedCircuit Preparation Control

def table:=loopPiece (running 11) gate
theorem table_run (p : Program (Op w) n) (s : Bank) (N : ℕ) (pw:0<s.width) (bw:s.width≤N)
    (budget:s.remaining=(File.records s.width p).length) (bound:s.remaining≤N) (f:s.field=0) (j:s.args=0):
    Reads table (File.records s.width p) s {s with remaining:=0} (marks (CompactFile.groups s.width p).flatten)
      (n*(gateFee N+2)):=by
  induction p generalizing s with
  | empty=>
    have eq:{s with remaining:=0}=s:=by cases s;simp_all [File.records]
    rw [eq,Nat.zero_mul]
    exact ended 11 gate s (by change s.remaining=0;exact budget)
  | @push n p g ih=>
    let ar:=File.gate s.width g
    let v:=s.consume ar.length
    have len:s.remaining=ar.length+(File.records s.width p).length:=by simpa only [File.records,List.length_append] using budget
    have gb:ar.length≤N:=by omega
    have ok:v.remaining=(File.records v.width p).length:=by change s.remaining-ar.length=(File.records s.width p).length;omega
    have remaining:v.remaining≤N:=by change s.remaining-ar.length≤N;omega
    have started:=gate_run s g N pw bw gb f j
    have tail:=ih v pw bw ok remaining f j
    have positive:=File.gate_positive s.width g
    change 1≤ar.length at positive
    have path:=iter 11 (by change s.remaining≠0;omega) started tail
    simpa only [table,File.records,CompactFile.groups,List.flatten_cons,marks,List.flatMap_append,ar,show v.width=s.width from rfl,
      Nat.succ_mul,Nat.add_comm (gateFee N+2) (n*(gateFee N+2))] using path

def reserve:Piece 13:=load.thenDo (.arith (Padded.consume 0 11))
theorem reserved (s : Bank) (clear:s.field=0):
    Reads reserve [] s (s.consume s.width) [] (7*s.width+2+1+(3*s.width+1)):=by
  have first:=loaded s clear
  let u:Bank:={s with field:=s.width}
  have tail:Reads (.arith (Padded.consume 0 11)) [] u (s.consume s.width) [] (3*s.width+1):=by
    apply arith
    intro o
    let a:WordSimulation.MultiTape.CounterCode.Stmt.Store Bool 13:=⟨registers u,o⟩
    have traced:=Padded.consumed a (0:Fin 13) 11 (by decide)
    have eq:(a.set 0 0).set 11 (a.reg 11-a.reg 0)=⟨registers (s.consume s.width),o⟩:=by
      apply WordSimulation.MultiTape.CounterCode.Stmt.Store.extensional
      · intro i;fin_cases i <;>simp +decide [a,u,registers,Bank.consume,clear,WordSimulation.MultiTape.CounterCode.Stmt.Store.set,WordSimulation.MultiTape.CounterCode.update]
      · rfl
    rw [eq] at traced;exact traced
  exact join first tail
end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.table_run
