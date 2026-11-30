import Paper7.AlgebraCoreOrdinaryRemainder

/-! Actual fields for the complete planted internal graph. Both core
endpoint locations and both trailer endpoint locations are computed
from the original directed input; none is supplied as a certificate. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure Planted where
  plant:Plant
  start:Fin plant.input.core.n

namespace Planted
def raw (p:Planted):Word:=pair p.plant.raw (tally p.start.val)
def core (p:Planted):GraphFile:=p.plant.input.core
def embedding (p:Planted):State p.plant.input.problem:=Embedding.result p.plant.input.problem
def trailer (p:Planted):Trailer:=p.plant.trailer
def image (p:Planted):Fin p.core.n↪Fin p.plant.input.host.n:=p.plant.input.injection
def first (p:Planted):Fin p.plant.input.host.n:=p.plant.input.first
def last (p:Planted):Fin p.plant.input.host.n:=p.plant.input.last
def fromCore (p:Planted):Fin p.plant.input.host.n:=p.image p.plant.finish
def intoCore (p:Planted):Fin p.plant.input.host.n:=p.image p.start
def fromTail (p:Planted):Fin p.plant.input.host.n:=p.trailer.number p.trailer.chosen
def intoTail (p:Planted):Fin p.plant.input.host.n:=p.trailer.number (p.trailer.permutation.val p.trailer.chosen)

theorem core_file:Computes raw (fun p=>p.core.raw):=(copy raw).computes.first.first.second.first
theorem embedding_file:Computes raw (fun p=>p.embedding.raw):=
  (copy raw).computes.first.first.then_ (Directed.original.reindex (fun p:Planted=>p.plant.input))
theorem trailer_file:Computes raw (fun p=>p.trailer.raw):=
  (copy raw).computes.first.then_ (Plant.trailer_file.reindex Planted.plant)
theorem first_file:N raw (fun p=>p.first.val):=(copy raw).computes.first.first.second.second.second.first
theorem last_file:N raw (fun p=>p.last.val):=(copy raw).computes.first.first.second.second.second.second.first
theorem fromCore_file:N raw (fun p=>p.fromCore.val):=
  (copy raw).computes.first.then_ (Plant.source_file.reindex Planted.plant)
theorem intoCore_file:N raw (fun p=>p.intoCore.val):=
  (embedding_file.both (copy raw).computes.second).then_ (State.lookup_file.reindex
    (fun p:Planted=>(⟨p.plant.input.problem,p.embedding,p.start⟩:State.At)))
theorem fromTail_file:N raw (fun p=>p.fromTail.val):=
  trailer_file.then_ (Trailer.end_file.reindex trailer)
theorem intoTail_file:N raw (fun p=>p.intoTail.val):=
  trailer_file.then_ (Trailer.begin_file.reindex trailer)

abbrev At:=Σp:Planted,Fin p.plant.input.host.n×Fin p.plant.input.host.n
def query (z:At):Word:=pair (raw z.1) (pair (tally z.2.1.val) (tally z.2.2.val))

def coreCells (z:At):GraphFile:=⟨z.1.core.n,fun i j=>
  decide (z.1.image i=z.2.1) && decide (z.1.image j=z.2.2) && z.1.core.edge i j⟩

theorem coreCells_file:Computes query (fun z=>(coreCells z).raw):=by
  have src:Computes query query:=(copy query).computes
  have dim:N query (fun z=>z.1.core.n):=src.first.then_ (core_file.reindex Sigma.fst) |>.first
  let ctx:=fun z:Σq:At,Fin q.1.core.n×Fin q.1.core.n=>
    pair (query z.1) (pair (tally z.2.1.val) (tally z.2.2.val))
  have all_:Computes ctx ctx:=(copy ctx).computes
  have state:=all_.first.first.then_ (embedding_file.reindex (fun z:Σq:At,Fin q.1.core.n×Fin q.1.core.n=>z.1.1))
  let rowI:=fun z:Σq:At,Fin q.1.core.n×Fin q.1.core.n=>
    (⟨z.2.1.val,lt_of_lt_of_le z.2.1.isLt z.1.1.plant.input.problem.core_le⟩:Fin z.1.1.plant.input.host.n)
  let rowJ:=fun z:Σq:At,Fin q.1.core.n×Fin q.1.core.n=>
    (⟨z.2.2.val,lt_of_lt_of_le z.2.2.isLt z.1.1.plant.input.problem.core_le⟩:Fin z.1.1.plant.input.host.n)
  have readI:=GraphFile.read_edge ctx (fun z=>z.1.1.embedding.matrix) (State.matrix_file state)
    rowI (fun z=>z.1.2.1) all_.second.first all_.first.second.first
  have readJ:=GraphFile.read_edge ctx (fun z=>z.1.1.embedding.matrix) (State.matrix_file state)
    rowJ (fun z=>z.1.2.2) all_.second.second all_.first.second.second
  have a:Computes ctx (fun z=>[decide (z.1.1.image z.2.1=z.1.2.1)]):=readI.congr
    (fun z=>congrArg (fun b=>[b]) (State.matrix_at
      (⟨z.1.1.plant.input.problem,z.1.1.embedding,z.2.1⟩:State.At) z.1.2.1))
  have b:Computes ctx (fun z=>[decide (z.1.1.image z.2.2=z.1.2.2)]):=readJ.congr
    (fun z=>congrArg (fun b=>[b]) (State.matrix_at
      (⟨z.1.1.plant.input.problem,z.1.1.embedding,z.2.2⟩:State.At) z.1.2.2))
  have original_:=all_.first.first.then_ (core_file.reindex (fun z:Σq:At,Fin q.1.core.n×Fin q.1.core.n=>z.1.1))
  have c:=GraphFile.read_edge ctx (fun z=>z.1.1.core) original_
    (fun z=>z.2.1) (fun z=>z.2.2) all_.second.first all_.second.second
  exact GraphFile.write query coreCells dim (and_ (and_ a b) c)

theorem corePart_file:Computes query
    (fun z=>[decide (∃i j,z.1.image i=z.2.1 ∧ z.1.image j=z.2.2 ∧ z.1.core.edge i j=true)]):=by
  have has:=table_exists (fun z:At=>z.1.core.n*z.1.core.n) (fun z=>(coreCells z).cells) coreCells_file.second
  apply has.congr
  intro z
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(finProdFinEquiv.symm k).1,(finProdFinEquiv.symm k).2,by
      simpa only [GraphFile.cells,coreCells,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hk⟩
  · rintro ⟨i,j,h⟩
    refine ⟨finProdFinEquiv (i,j),?_⟩
    simpa only [GraphFile.cells,Equiv.symm_apply_apply,coreCells,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

end Planted
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Planted.corePart_file
