import Paper7.NativeValueQueryPlan
import Paper7.NativeDfsFileOperations

/-! Two final zero cells close every arbitrary raw query stream. On
an actual list of closed queries they add exactly two empty queries;
the decision suffix physically drops their two answer cells. -/
namespace Paper7.NativeValueOracle.RecordCompletion
open NativeDfsControl.Files NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation Scratch.Map

def read_ (pending:Word):Word→List Word
  | []=>[pending,[]]
  | [true]=>[pending++[false]]
  | false::rest=>pending::read_ [] rest
  | true::b::rest=>read_ (pending++[b]) rest

theorem closes (pending bits:Word):records (read_ pending bits)=Scratch.Map.pairs pending++bits++[false,false]:=by
  induction pending, bits using read_.induct with
  | case1 pending=>simp [read_,records,record,Scratch.Map.pairs]
  | case2 pending=>simp [read_,records,record,Scratch.Map.pairs,List.flatMap_append,List.append_assoc]
  | case3 pending rest ih=>
    change (Scratch.Map.pairs pending++[false])++records (read_ [] rest)=_
    rw [ih];simp [Scratch.Map.pairs,List.append_assoc]
  | case4 pending b rest ih=>
    rw [read_,ih];simp [Scratch.Map.pairs,List.flatMap_append,List.append_assoc]

theorem consumes (pending one rest:Word):read_ pending (Scratch.Map.pairs one++false::rest)=(pending++one)::read_ [] rest:=by
  induction one generalizing pending with
  | nil=>simp [Scratch.Map.pairs,read_]
  | cons b bs ih=>
    change read_ (pending++[b]) (Scratch.Map.pairs bs++false::rest)=_
    rw [ih,List.append_assoc];rfl

theorem actual (calls:List Word):read_ [] (records calls)=calls++[[],[]]:=by
  induction calls with
  | nil=>rfl
  | cons h t ih=>
    change read_ [] ((Scratch.Map.pairs h++[false])++records t)=_
    rw [List.append_assoc];change read_ [] (Scratch.Map.pairs h++false::records t)=_
    rw [consumes,ih];rfl

theorem trim {α:Type u} (s:α→Word) (b c:α→Bool):Prints (fun a=>s a++[b a,c a]) s:=by
  let cut:=source.size.minus (.constant 2)
  apply primitive _ _ ((source.take cut).copy_);intro a
  let x:=s a++[b a,c a];let n:=x.length
  have len:cut.eval (fun _:Fin 1=>n)=(s a).length:=by
    change (s a++[b a,c a]).length-2=(s a).length;simp
  have pre:=((NativeDfsControl.Files.original x).split (xs:=s a) (ys:=[b a,c a]) cut len).1
  exact (pre.raise (Nat.le_succ _)).copied (n+1) (by have:=pre.room;omega)

end Paper7.NativeValueOracle.RecordCompletion
#print axioms Paper7.NativeValueOracle.RecordCompletion.actual
#print axioms Paper7.NativeValueOracle.RecordCompletion.trim
