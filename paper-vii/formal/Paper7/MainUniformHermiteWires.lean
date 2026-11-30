import Paper7.MainUniformHermiteLayer

/-! A physical writer for the two actual indexed records of each
node/order pair, including its complete signed rational literal. -/
noncomputable section
namespace Paper7.MainUniform.Hermite.Layer
open NativeDfsControl NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation

def pointerWidth (q:Query):ℕ:=Nat.clog 2 (2*(q.Q*q.J)+2)
def wire (w:ℕ) (r:List Dag.Row):Files.Word:=r.flatMap (Dag.Row.bytes w)

theorem printed_term (t:Term 6):Prints header (fun q=>tally (t.eval (dims q))):=
  term header (by decide:6≤252) dims fields t

theorem address_width:Prints header (fun q=>tally (pointerWidth q)):=by
  let size_:Term 6:=((Term.constant 2).times ((Term.var 0).times (.var 1))).plus (.constant 2)
  have n:Prints header (fun q=>tally (2*(q.Q*q.J)+2)):=(printed_term size_).congr (by
    intro q;simp only [size_,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl)
  exact NativePublicNumbers.logarithm_from header _ (fun _=>by omega) n

theorem rank_file:Prints header (fun q=>tally (rank q)):=by
  let r:Term 6:=((Term.var 2).times (.var 1)).plus (.var 4)
  apply (printed_term r).congr;intro q;simp only [r,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl

theorem output_block:Computes header (fun q=>wire (pointerWidth q) (block q)):=by
  have enough (q:Query):2*(q.Q*q.J)+2≤2^pointerWidth q:=Nat.le_pow_clog (by decide) _
  have bound (q:Query):2*rank q+1<2^pointerWidth q:=by have:=rank_small q;have:=enough q;omega
  have bit_ (n:Query→ℕ) (small:∀q,n q<2^pointerWidth q) (written:Prints header (fun q=>tally (n q))):=
    NativePublicNumbers.binary_from header pointerWidth n small address_width written
  have i:Prints header (fun q=>CircuitEncoding.Code.field (pointerWidth q) (rank q)):=
    bit_ rank (fun q=>by have:=bound q;omega) rank_file
  have a:Prints header (fun q=>CircuitEncoding.Code.field (pointerWidth q) (2*rank q)):=
    bit_ _ (fun q=>by have:=bound q;omega) (rank_file.tallyTimes 2)
  have b:Prints header (fun q=>CircuitEncoding.Code.field (pointerWidth q) (2*rank q+1)):=
    bit_ _ bound (rank_file.tallyTimes 2).successor
  have lhs:=((constant header [true,false,false]).append i).computes
  have fraction:=((constant header [true]).computes.append computed)
  have plus:=((((constant header [false,false,true]).append a).append (constant header [false,true])).append b).computes
  apply ((lhs.append fraction).append plus).congr;intro q
  simp only [wire,block,product,add,scalar,Dag.Row.bytes,Dag.Atom.bytes,answer,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.cons_append,List.nil_append,List.append_assoc]

end Paper7.MainUniform.Hermite.Layer
#print axioms Paper7.MainUniform.Hermite.Layer.output_block
