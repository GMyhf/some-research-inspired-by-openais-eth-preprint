import Paper7.CircuitOracleThinCountBase
import Paper7.CircuitOracleThinEscaped
import Paper7.CircuitLanguageCounterLoop

/-! Generate all T+1 count packets, in most-significant-digit order,
with a run-time countdown register. The same fixed generator handles
all original inputs and writes real record delimiters. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open CountBank Preparation Preparation.Scratch.Map WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def indices (T h : ℕ) := List.ofFn (fun i : Fin h=>T-i.val)
theorem indices_next (T h : ℕ) : indices T (h+1)=indices T h++[T-h] := by
  rw [indices,List.ofFn_succ',List.concat_eq_append];rfl
def item (m : Payload.Program) (x : ReductionLanguages.Input) (j : ℕ) := packet (request m (sourceWord x) j) (Payload.clock m x.1)
def bankAt (n j : ℕ) (out : Word) : Data 13 := {(start n j) with word:=out}
def line (m : Payload.Program) := (Escaped.piece (writer m)).thenDo (.write [false])
def round (m : Payload.Program) := (line m).thenDo (.arith (.dec 10))
def more (s : Snap 13) := !(s.zero 10)
def all (m : Payload.Program) := ((CountBank.init m.2.2.2).thenDo (Control.loopPiece more (round m))).thenDo (line m)
def limit (m : Payload.Program) (n : ℕ) := (Finset.range (Payload.clock m n+1)).sup (fee m n)
def work (m : Payload.Program) (n : ℕ) := (2*n+1+1+feeInit n m.2.2.2)+1+
  (Payload.clock m n)*(2*limit m n+5+2)+1+(2*limit m n+3)

theorem line_done (m : Payload.Program) (x : ReductionLanguages.Input) (A : Word→Bool) (j : ℕ) (l : Word)
    (fits : j≤Payload.clock m x.1) :
    Runs (line m) x A (bankAt x.1 j l) (bankAt x.1 j (l++record (item m x j))) (2*limit m x.1+3) := by
  have E:=Escaped.runs _ (local_writer m) l (printed m x j A)
  have start_ : Escaped.data l (start x.1 j)=bankAt x.1 j l := by simp [Escaped.data,start,bankAt,pairs]
  rw [start_] at E
  have L:=run_write [false] x A (bankAt x.1 j (l++pairs (item m x j)))
  have Q:=run_join E L
  have le : fee m x.1 j≤limit m x.1 := Finset.le_sup (f:=fee m x.1) (Finset.mem_range.mpr (by omega))
  apply run_more (show Runs (line m) x A _ (bankAt x.1 j (l++record (item m x j))) (2*fee m x.1 j+1+2) from ?_) (by omega)
  simpa only [line,Escaped.data,bankAt,record,List.append_assoc,List.length_singleton] using Q

theorem round_done (m : Payload.Program) (x : ReductionLanguages.Input) (A : Word→Bool) (j : ℕ) (l : Word)
    (fits : j+1≤Payload.clock m x.1) : Runs (round m) x A (bankAt x.1 (j+1) l)
      (bankAt x.1 j (l++record (item m x (j+1)))) (2*limit m x.1+5) := by
  let w:=l++record (item m x (j+1))
  let s:=bank x.1 (j+1) 0 (empty w)
  have D : Does (.dec 10) s 1 (s.set 10 (s.reg 10-1)) := Does.dec s (10:Fin 13)
  have clean : s.set 10 (s.reg 10-1)=bank x.1 j 0 (empty w) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,bank,outer,Placement.fill,layout,empty,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [clean] at D
  exact run_join (line_done m x A (j+1) l fits) (run_arith x A 0 D)

theorem batch (m : Payload.Program) (x : ReductionLanguages.Input) (A : Word→Bool) :
    let T:=Payload.clock m x.1
    let file:=media (item m x) (indices T (T+1))
    Runs (all m) x A Data.empty (bankAt x.1 0 file) (work m x.1) := by
  let T:=Payload.clock m x.1
  let out j:=media (item m x) (indices T j)
  let d j:=bankAt x.1 (T-j) (out j)
  have guard (j : ℕ) (valid : j<T) : Control.guardAt more x (d j)=true := by
    change (!decide (T-j=0))=true;simp [show T-j≠0 by omega]
  have done : Control.guardAt more x (d T)=false := by change (!decide (T-T=0))=false;simp
  have append (j : ℕ) : out (j+1)=out j++record (item m x (T-j)) := by
    simp [out,media,indices_next,records]
  have body (j : ℕ) (valid : j<T) : Runs (round m) x A (d j) (d (j+1)) (2*limit m x.1+5) := by
    have Q:=round_done m x A (T-(j+1)) (out j) (by change T-(j+1)+1≤T;omega)
    rw [show T-(j+1)+1=T-j by omega,←append] at Q;exact Q
  have R:=Control.rounds more (round m) x A T _ d guard done body
  have pre:=CountBank.prepared m.2.2.2 x A
  have first : d 0=start x.1 T := by simp [d,out,media,indices,records,bankAt,start]
  have final : d T=bankAt x.1 0 (out T) := by simp [d]
  rw [first,final] at R
  have last:=line_done m x A 0 (out T) (Nat.zero_le _)
  have finish : out (T+1)=out T++record (item m x 0) := by rw [append,Nat.sub_self]
  rw [←finish] at last
  exact run_join (run_join pre R) last

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.batch
