import Paper7.CircuitBlocksDeployedContraction
import Paper7.CircuitBlocksDeployedSource
import Paper7.CircuitBlocksDeployedNumber
import Paper7.NativeDfsCombinedPort
/-! Read the combined binary vertex name and retain the increasing physical
incidence word. Block and equality vertices share exactly this request. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source SharedCircuit TruthCNF BlockEntry CircuitEncoding Emit NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf NativeDfsNetwork.PortWords NativeDfsNetwork.Directory.Creation
open Monomial Monomial.SourceGraph WordSimulation.MultiTape CounterCode.Stmt.Emitter
attribute [local irreducible] Files.Prints

structure Question where
  x:Partition
  σ:Fin x.M→Bool
  i:Fin (x.L+x.R)

def Question.spins (q:Question):=rowEntry q.x.data.x q.x.data.y (fun _ b=>b) (fun _ b=>b) q.σ q.i
def Question.wide (q:Question):=originWidth (q.x.L+q.x.R) q.x.M
def Question.source (q:Question):=pair q.x.original (pair (Code.field q.wide q.i.val) q.spins)
def Question.result (q:Question):=false::q.x.mag q.i q.spins
def Question.block (q:Question):Bool:=decide (q.i.val<q.x.b)

theorem visit_ports (q:Question) (a:ℕ) (prime:a.Prime):
    (visit ⟨q.x.data,a,q.x.original⟩ q.x.sign q.x.mag prime q.σ q.i).spins=q.spins:=by
  let z:Task:=⟨q.x.data,a,q.x.original⟩
  exact (OwnerFile.combined_port (problem z (entries q.x.sign q.x.mag)).geom (fun _ b=>b) q.σ q.i).symm

theorem spins_size (q:Question):q.spins.length≤q.x.M:=by
  rw [←visit_ports q 2 Nat.prime_two]
  apply port_length

theorem port_row {e l r:ℕ} (x:Fin e→Fin l) (y:Fin e→Fin r) (σ:Fin e→Bool) (j:Fin l):
    rowEntry x y (fun _ b=>b) (fun _ b=>b) σ (Fin.castAdd r j)=selected false x y j.val σ:=by
  rw [rowEntry,Fin.addCases_left]

theorem selected_block (q:Question) (h:q.i.val<q.x.b):
    let j:Fin q.x.b:=⟨q.i.val,h⟩
    q.spins=List.ofFn (fun k=>q.σ (blockEdge q.x.O q.x.P j k)):=by
  let j:Fin q.x.b:=⟨q.i.val,h⟩
  have eq:q.i=Fin.castAdd q.x.R (vertexId q.x.O q.x.P (.inl j)):=Fin.ext rfl
  apply (congrArg (rowEntry q.x.data.x q.x.data.y (fun _ b=>b) (fun _ b=>b) q.σ) eq).trans
  apply (port_row q.x.data.x q.x.data.y q.σ (vertexId q.x.O q.x.P (.inl j))).trans
  exact (left_word q.x (.inl j) q.σ).trans (block_packet ..)

theorem get_number:Prints Question.source (fun q=>tally q.i.val):=by
  have small (q:Question):q.i.val≤q.wide:=by
    have h:=q.i.isLt;change q.i.val≤7*(q.x.L+q.x.R)+24*q.x.M+1;omega
  exact read_from Question.source Question.wide _ small (fun q=>(small q).trans_lt (Nat.lt_two_pow_self)) (copy Question.source).second.first

theorem get_parameter (i:Fin 5):Prints Question.source (fun q=>tally (q.x.env i)):=
  (copy Question.source).first.then_ ((parameter i).reindex Question.x)

theorem get_mark:Prints Question.source (fun q=>[q.block]):=by
  let count:Question→Fin 2→ℕ:=fun q=>![q.x.b,q.i.val]
  have fields (i:Fin 2):Prints Question.source (fun q=>tally (count q i)):=by
    fin_cases i
    · exact get_parameter 3
    · exact get_number
  let expr:Term 2:=(Term.var 0).minus (.var 1)
  have printed:=term Question.source (by decide) count fields expr
  apply (printed.ifEmpty (constant _ [false]) (constant _ [true])).congr
  intro q
  change (if (tally (q.x.b-q.i.val)).length=0 then [false] else [true])=[decide (q.i.val<q.x.b)]
  simp only [Files.tally,List.length_replicate]
  by_cases test:q.i.val<q.x.b
  · rw [if_neg (by omega),decide_eq_true test]
  · rw [if_pos (by omega),decide_eq_false test]

abbrev Block:={q:Question//q.i.val<q.x.b}
def Block.name (q:Block):Fin q.val.x.b:=⟨q.val.i.val,q.property⟩
def Block.actual (q:Block):=bareQuery q.val.x.O q.val.x.P q.name q.val.x.output
  (fun k=>q.val.σ (blockEdge q.val.x.O q.val.x.P q.name k))
def Block.le (q:Block):=BitStream.low (q.val.x.w+1) (q.val.x.amount_ q.val.i q.val.spins) []

theorem block_request:Prints (Question.source∘Subtype.val) Block.actual:=by
  let src:=Question.source∘(Subtype.val:Block→Question)
  have width:Prints src (fun q=>tally (Code.width q.val.x.w q.val.x.g)):=(get_parameter 4).reindex Subtype.val
  have num:Prints src (fun q=>tally q.val.i.val):=get_number.reindex Subtype.val
  have field:=NativePublicNumbers.binary_from src (fun q=>Code.width q.val.x.w q.val.x.g) (fun q=>q.val.i.val)
    (fun q=>q.property.trans_le (q.val.x.labels.trans ((Nat.le_add_right _ 2).trans (Code.room ..).le))) width num
  have old:Prints src (fun q=>q.val.x.original):=(copy Question.source).first.reindex Subtype.val
  have spins:Prints src (fun q=>q.val.spins):=(copy Question.source).second.second.reindex Subtype.val
  apply (old.append (field.append spins)).congr;intro q
  rw [selected_block q.val q.property]
  simp only [Block.actual,Block.name,bareQuery,query,Partition.original,Emit.bare,List.append_assoc]

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.block_request
