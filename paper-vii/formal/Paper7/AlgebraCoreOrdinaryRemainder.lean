import Paper7.AlgebraCoreOrdinaryDirected
import Paper7.AlgebraCoreOrdinaryTrailerFile

/-! Compute the actual unused arena vertices from the constructed
embedding matrix. The trailer is then built in their canonical compact
numbering, with its source obtained from the supplied core endpoint. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open scoped Classical

namespace Directed
def remainder (p:Directed):Finset (Fin p.host.n):=
  p.arena\({p.first,p.last}∪univ.map p.injection)
def residual (p:Directed):Selection:=
  ⟨p.problem.host,p.problem.positive,fun v=>decide (v∈p.remainder)⟩
theorem residual_members (p:Directed):p.residual.mask.members=p.remainder:=by
  ext v
  simp only [residual,Mask.members,Selection.mask,mem_filter,mem_univ,true_and,decide_eq_true_eq]

abbrev At:=Σp:Directed,Fin p.host.n
def query (z:At):Word:=pair (raw z.1) (tally z.2.val)

theorem image_file:Computes query (fun z=>[decide (∃x:Fin z.1.core.n,z.1.injection x=z.2)]):=by
  have src:Computes query query:=(copy query).computes
  have dim:N query (fun z=>z.1.core.n):=src.first.second.first.first
  let ctx:=fun z:Σq:At,Fin q.1.core.n=>pair (query z.1) (tally z.2.val)
  have all_:Computes ctx ctx:=(copy ctx).computes
  have state:Computes ctx (fun z=>(Embedding.result z.1.1.problem).raw):=
    all_.first.first.then_ (original.reindex (fun z:Σq:At,Fin q.1.core.n=>z.1.1))
  let row:=fun z:Σq:At,Fin q.1.core.n=>(⟨z.2.val,lt_of_lt_of_le z.2.isLt z.1.1.problem.core_le⟩:Fin z.1.1.host.n)
  have read_:=GraphFile.read_edge ctx (fun z=>(Embedding.result z.1.1.problem).matrix)
    (State.matrix_file state) row (fun z=>z.1.2) all_.second all_.first.second
  have cell:Computes ctx (fun z=>[decide (z.1.1.injection z.2=z.1.2)]):=read_.congr (fun z=>
    congrArg (fun b=>[b]) (State.matrix_at
      (⟨z.1.1.problem,Embedding.result z.1.1.problem,z.2⟩:State.At) z.1.2))
  have bank:=table_write query (fun z=>z.1.core.n) (fun z x=>decide (z.1.injection x=z.2)) dim cell
  apply (table_exists (fun z:At=>z.1.core.n) (fun z x=>decide (z.1.injection x=z.2)) bank).congr
  intro z
  simp only [decide_eq_true_eq]

theorem remainder_cell:Computes query (fun z=>[decide (z.2∈z.1.remainder)]):=by
  have src:Computes query query:=(copy query).computes
  have arena:=table_read (fun z:At=>z.1.host.n) (fun z v=>decide (v∈z.1.arena)) Sigma.snd
    src.second src.first.second.second.first
  have first:=equals src.second src.first.second.second.second.first
  have last:=equals src.second src.first.second.second.second.second.first
  apply (and_ arena (negate (or_ (or_ first last) image_file))).congr
  intro z
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [remainder,Fin.val_inj,and_assoc]

theorem residual_file:Computes raw (fun p=>p.residual.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have graph:Computes raw (fun p=>p.problem.host.raw):=problem_file.first
  have dim:N raw (fun p=>p.host.n):=src.first.first
  exact graph.both (table_write raw (fun p=>p.host.n) (fun p v=>decide (v∈p.remainder)) dim remainder_cell)
end Directed

structure Plant where
  input:Directed
  finish:Fin input.core.n
  last_inside:input.last∈input.arena
  room:4*input.degree+1 < input.remainder.card

namespace Plant
def raw (p:Plant):Word:=pair p.input.raw (tally p.finish.val)
def trailer (p:Plant):Trailer:=
  ⟨p.input.residual,p.input.injection p.finish,p.input.last,p.input.degree,
    p.input.problem.host_symm,fun x hx=>p.input.host_degree x
      (mem_sdiff.mp (p.input.residual_members ▸ hx)).1,
    p.input.host_degree _ (p.input.placed p.finish).1,
    p.input.host_degree _ p.last_inside,by simpa only [p.input.residual_members] using p.room⟩

theorem source_file:N raw (fun p=>(p.input.injection p.finish).val):=by
  have src:Computes raw raw:=(copy raw).computes
  have state:=src.first.then_ (Directed.original.reindex Plant.input)
  exact (state.both src.second).then_ (State.lookup_file.reindex
    (fun p:Plant=>(⟨p.input.problem,Embedding.result p.input.problem,p.finish⟩:State.At)))

theorem trailer_file:Computes raw (fun p=>p.trailer.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have degree:N raw (fun p=>p.input.degree):=src.first.second.second.second.second.second
  have target:N raw (fun p=>p.input.last.val):=src.first.second.second.second.second.first
  have selection:=src.first.then_ (Directed.residual_file.reindex Plant.input)
  exact degree.both (selection.both (source_file.both target))

theorem original:Computes raw (fun p=>p.trailer.output):=
  trailer_file.then_ (Trailer.original.reindex trailer)

end Plant
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Directed.residual_file
#print axioms Paper7.PermissionCoreOrdinary.Plant.original
