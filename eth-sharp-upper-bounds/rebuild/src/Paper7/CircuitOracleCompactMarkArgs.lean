import Paper7.CircuitOracleCompactMarkOperands
import Paper7.CircuitOracleCompactMarkUnary

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Gates Preparation Control WordSimulation.MultiTape

def argStart:=step .literal {args:=.left}
def constArg:=argStart.thenDo (literal 1)
def refArg:=argStart.thenDo (field .live .rest)
def arg:=choose looking refArg constArg
def args:=loopPiece (running 12) arg
def argFee (B : ℕ):=14*B+19
theorem argument (s : Bank) (p : Arg w n) (pos:0<s.width) (empty:s.field=0):
    let bytes:=File.arg s.width p;let result:Bank:={(s.consume bytes.length) with args:=s.args-1}
    Reads arg bytes s result (marks (CompactFile.arg s.width p)) (argFee s.width):=by
  cases p with
  | inl b=>
    have tag:=one .literal {args:=.left} false s
    let u:=Edits.apply {args:=.left} s
    have c:=literals [b] u
    have seq:=join tag c
    have branch:=select (P:=refArg) (Q:=constArg) (b:=false) seq
    apply more (T:=1+(5+1+7)) _ (by unfold argFee;omega)
    simpa only [arg,refArg,constArg,argStart,File.arg,CompactFile.arg,marks,List.flatMap_singleton,TokenMarks,marked,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Edits.apply,Move.nat,u,Bank.consume,List.length_cons,List.length_nil,List.singleton_append,Nat.sub_sub] using branch
  | inr wire=>
    let B:=s.width
    let v:=CircuitEncoding.Code.field B (CircuitEncoding.Code.address wire)
    have tag:=one .literal {args:=.left} true s
    let u:=Edits.apply {args:=.left} s
    have len:v.length=B:=CircuitEncoding.Code.field_length ..
    have f:=field_run .live .rest v u len pos empty
    have seq:=join tag f
    have branch:=select (P:=refArg) (Q:=constArg) (b:=true) seq
    apply more (T:=1+(5+1+(14*B+9))) _ (by unfold argFee B;omega)
    simpa only [arg,refArg,constArg,argStart,File.arg,CompactFile.arg,CompactFile.ptr,marks,TokenMarks,marked,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Edits.apply,Move.nat,u,v,B,Bank.consume,List.length_cons,List.singleton_append,Nat.sub_sub,Nat.add_comm 1] using branch

theorem arguments (s : Bank) (ps : List (Arg w n)) (pos:0<s.width) (empty:s.field=0) (count:s.args=ps.length):
    let bytes:=ps.flatMap (File.arg s.width)
    Reads args bytes s {(s.consume bytes.length) with args:=0} (marks (ps.flatMap (CompactFile.arg s.width)))
      (ps.length*(argFee s.width+2)):=by
  induction ps generalizing s with
  | nil=>
    have hold:{(s.consume 0) with args:=0}=s:=by cases s;simp_all [Bank.consume]
    simp only [List.flatMap_nil,List.length_nil,Nat.zero_mul]
    rw [hold];exact ended 12 arg s (by simpa +decide [registers] using count)
  | cons p ps ih=>
    let bs:=File.arg s.width p
    let v:Bank:={(s.consume bs.length) with args:=s.args-1}
    have first:=argument s p pos empty
    have tail:=ih v pos empty (by change s.args-1=ps.length;rw [count];simp)
    have trace:=iter 12 (by change s.args≠0;rw [count];simp) first tail
    have end_:{(v.consume (ps.flatMap (File.arg s.width)).length) with args:=0}=
        {(s.consume (bs++ps.flatMap (File.arg s.width)).length) with args:=0}:=by
      simp [v,Bank.consume,Nat.sub_sub]
    change Reads (loopPiece (running 12) arg) _ _ {(v.consume (ps.flatMap (File.arg s.width)).length) with args:=0} _ _ at trace
    rw [end_] at trace
    simpa only [args,List.flatMap_cons,List.flatMap_append,marks,bs,show v.width=s.width from rfl,List.length_cons,Nat.succ_mul,
      Nat.add_comm (argFee s.width+2) (ps.length*(argFee s.width+2))] using trace

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.arguments

