import Paper7.CircuitOracleCircuitPacketWriter

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitRecords
open CountBank Preparation Preparation.Scratch.Map WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
open ThinCount (bankAt indices indices_next more)

def item (x : ReductionLanguages.Input) (j : ℕ):=CircuitScan.packet j (sourceWord x)
def line:=(Escaped.piece writer).thenDo (.write [false])
def round:=line.thenDo (.arith (.dec 10))
def all:=(CircuitScan.parser.thenDo (Control.loopPiece more round)).thenDo line
def work (s B w : ℕ):=CircuitScan.readFee s B w+1+w*(2*fee s w+5+2)+1+(2*fee s w+3)
theorem monotone (s : ℕ):Monotone (fee s):=by
  intro j w ok;unfold fee fieldFee BinaryCounter.fee BinaryCounter.digitFee;gcongr

theorem row (x : ReductionLanguages.Input) (A : Word→Bool) (j w : ℕ) (l : Word) (fits:j≤w):
    Runs line x A (bankAt x.1 j l) (bankAt x.1 j (l++record (item x j))) (2*fee x.1 w+3):=by
  have E:=Escaped.runs _ local_writer l (written x j A)
  have start_:Escaped.data l (start x.1 j)=bankAt x.1 j l:=by simp [Escaped.data,start,bankAt,pairs]
  rw [start_] at E
  have L:=run_write [false] x A (bankAt x.1 j (l++pairs (item x j)))
  have both:=run_join E L
  have le:=monotone x.1 fits
  apply run_more (show Runs line x A _ (bankAt x.1 j (l++record (item x j))) (2*fee x.1 j+1+2) from ?_) (by omega)
  simpa only [line,Escaped.data,bankAt,record,List.append_assoc,List.length_singleton] using both

theorem next (x : ReductionLanguages.Input) (A : Word→Bool) (j w : ℕ) (l : Word) (fits:j+1≤w):
    Runs round x A (bankAt x.1 (j+1) l) (bankAt x.1 j (l++record (item x (j+1)))) (2*fee x.1 w+5):=by
  let out:=l++record (item x (j+1))
  let s:=bank x.1 (j+1) 0 (empty out)
  have D:Does (.dec 10) s 1 (s.set 10 (s.reg 10-1)):=Does.dec s (10:Fin 13)
  have clean:s.set 10 (s.reg 10-1)=bank x.1 j 0 (empty out):=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,bank,outer,Placement.fill,layout,empty,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [clean] at D
  have combined:=run_join (row x A (j+1) w l fits) (run_arith x A 0 D)
  exact combined

theorem batch (C : Gates.Circuit w) (A : Word→Bool):let xs:=Gates.File.write C;let x:=Fields.word xs
    let file:=media (fun j=>CircuitScan.packet j xs) (indices w (w+1))
    Runs all x A Data.empty (bankAt x.1 0 file) (work x.1 (CircuitEncoding.Code.width w C.gates) w):=by
  let x:=Fields.word (Gates.File.write C)
  let out j:=media (item x) (indices w j)
  let d j:=bankAt x.1 (w-j) (out j)
  have guard (j : ℕ) (ok:j<w):Control.guardAt more x (d j)=true:=by
    change (!decide (w-j=0))=true;simp [show w-j≠0 by omega]
  have done:Control.guardAt more x (d w)=false:=by change (!decide (w-w=0))=false;simp
  have append (j : ℕ):out (j+1)=out j++record (item x (w-j)):=by simp [out,media,indices_next,records]
  have body (j : ℕ) (ok:j<w):Runs round x A (d j) (d (j+1)) (2*fee x.1 w+5):=by
    have q:=next x A (w-(j+1)) w (out j) (by omega)
    rw [show w-(j+1)+1=w-j by omega,←append] at q;exact q
  have loops:=Control.rounds more round x A w _ d guard done body
  have first:d 0=start x.1 w:=by simp [d,out,media,indices,records,bankAt,start]
  have final:d w=bankAt x.1 0 (out w):=by simp [d]
  rw [first,final] at loops
  have last:=row x A 0 w (out w) (Nat.zero_le _)
  have finish:out (w+1)=out w++record (item x 0):=by rw [append,Nat.sub_self]
  rw [←finish] at last
  have path:=run_join (run_join (CircuitScan.dimensions C A) loops) last
  have file_:sourceWord x=Gates.File.write C:=Fields.bits_word _
  unfold out at path
  have f:item x=(fun j=>CircuitScan.packet j (Gates.File.write C)):=by funext j;unfold item;rw [file_]
  rw [f] at path
  exact path
end Paper7.CircuitLanguages.Relativized.Counter.CircuitRecords
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitRecords.batch


