import Paper7.AlgebraDenseOrdinaryInsertion
import Paper7.AlgebraBridgeOrdinaryGraphOps

/-! The insertion state is physically represented by a membership bank
and a successor matrix. These programs read and rewrite those files.
The proof-only list chooses a representative of the unique computed
membership and successor relation; it is never supplied as an oracle. -/
noncomputable section
namespace Paper7.PermissionDenseOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace State
variable {α:Type} {src:α→Word} {p:α→Instance} {s:(x:α)→State (p x)}

theorem dimension_file (h:Computes src (fun x=>(s x).raw)):
    N src (fun x=>(p x).graph.n):=h.first.second.first
theorem degree_file (h:Computes src (fun x=>(s x).raw)):
    N src (fun x=>(p x).degree):=h.first.first
theorem tip_file (h:Computes src (fun x=>(s x).raw)):
    N src (fun x=>(s x).tip.val):=h.second.first
theorem members_file (h:Computes src (fun x=>(s x).raw)):
    Computes src (fun x=>table (s x).members):=h.second.second.first
theorem successor_file (h:Computes src (fun x=>(s x).raw)):
    Computes src (fun x=>(s x).successor.raw):=h.second.second.second

abbrev At:=Σp:Instance,State p×Fin p.graph.n
def query (x:At):Word:=pair x.2.1.raw (tally x.2.2.val)
def row (x:At):FirstTrue:=
  ⟨⟨x.1.graph.n,x.1.positive,x.2.1.successor.edge x.2.2⟩,
    ⟨x.2.1.order.formPerm x.2.2,by simp [successor]⟩⟩

theorem row_file:Computes query (fun x=>(row x).raw):=by
  have src:Computes query query:=(copy query).computes
  have dim:N query (fun x=>x.1.graph.n):=dimension_file src.first
  let ctx:=fun x:Σp:At,Fin p.1.graph.n=>pair (query x.1) (tally x.2.val)
  have all_:Computes ctx ctx:=(copy ctx).computes
  have cells:Computes ctx (fun x=>[x.1.2.1.successor.edge x.1.2.2 x.2]):=
    GraphFile.read_edge ctx (fun x=>x.1.2.1.successor)
      (successor_file all_.first.first) (fun x=>x.1.2.2) Sigma.snd
      all_.first.second all_.second
  exact dim.both (table_write query (fun x=>x.1.graph.n)
    (fun x=>x.2.1.successor.edge x.2.2) dim cells)

theorem row_chosen (x:At):(row x).chosen=x.2.1.order.formPerm x.2.2:=by
  apply FirstTrue.forced
  intro i hi
  exact (of_decide_eq_true hi).symm

theorem next_file:N query (fun x=>(x.2.1.order.formPerm x.2.2).val):=
  (row_file.then_ (FirstTrue.original.reindex row)).congr
    (fun x=>congrArg (fun i:Fin x.1.graph.n=>tally i.val) (row_chosen x))

end State

namespace Insert
abbrev Job:=Σp:Instance,Insert p
def raw (j:Job):Word:=pair j.2.state.raw (tally j.2.vertex.val)

theorem member_file:Computes
    (fun z:Σj:Job,Fin j.1.graph.n=>pair (raw z.1) (tally z.2.val))
    (fun z=>[(z.1.2.grown.members z.2)]):=by
  let ctx:=fun z:Σj:Job,Fin j.1.graph.n=>pair (raw z.1) (tally z.2.val)
  have src:Computes ctx ctx:=(copy ctx).computes
  have old:=table_read (fun z:Σj:Job,Fin j.1.graph.n=>z.1.1.graph.n)
    (fun z=>z.1.2.state.members) Sigma.snd src.second
    (State.members_file src.first.first)
  apply (or_ (equals src.second src.first.second) old).congr
  intro z
  simp only [State.members,z.1.2.grown_members,Bool.decide_or,Fin.val_inj]

theorem cell_file:Computes
    (fun z:Σj:Job,Fin j.1.graph.n×Fin j.1.graph.n=>
      pair (raw z.1) (pair (tally z.2.1.val) (tally z.2.2.val)))
    (fun z=>[z.1.2.grown.successor.edge z.2.1 z.2.2]):=by
  let ctx:=fun z:Σj:Job,Fin j.1.graph.n×Fin j.1.graph.n=>
    pair (raw z.1) (pair (tally z.2.1.val) (tally z.2.2.val))
  have src:Computes ctx ctx:=(copy ctx).computes
  have oldFile:=State.successor_file src.first.first
  have row:N ctx (fun z=>z.2.1.val):=src.second.first
  have col:N ctx (fun z=>z.2.2.val):=src.second.second
  have tip:N ctx (fun z=>z.1.2.state.tip.val):=State.tip_file src.first.first
  have vertex:N ctx (fun z=>z.1.2.vertex.val):=src.first.second
  have same:=GraphFile.read_edge ctx (fun z=>z.1.2.state.successor)
    oldFile (fun z=>z.2.1) (fun z=>z.2.2) row col
  have moved:=GraphFile.read_edge ctx (fun z=>z.1.2.state.successor)
    oldFile (fun z=>z.1.2.state.tip) (fun z=>z.2.2) tip col
  apply (Loops.choose (equals row tip) (equals vertex col)
    (Loops.choose (equals row vertex) moved same)).congr
  intro z
  simp only [State.successor,z.1.2.grown_next,Fin.val_inj,decide_eq_true_eq]
  split_ifs <;>rfl

theorem original:Computes raw (fun j=>j.2.grown.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun j=>j.1.graph.n):=State.dimension_file src.first
  have members:=table_write raw (fun j=>j.1.graph.n) (fun j=>j.2.grown.members) dim member_file
  have matrix:=GraphFile.write raw (fun j=>j.2.grown.successor) dim cell_file
  exact src.first.first.both (src.second.both (members.both matrix))

end Insert
end Paper7.PermissionDenseOrdinary
#print axioms Paper7.PermissionDenseOrdinary.State.next_file
#print axioms Paper7.PermissionDenseOrdinary.Insert.original
