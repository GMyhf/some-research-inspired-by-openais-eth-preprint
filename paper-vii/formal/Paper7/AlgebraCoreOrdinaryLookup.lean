import Paper7.AlgebraCoreOrdinaryEmbedding

/-! Read the actually stored embedding row and recover its unique
assigned host vertex by the ordinary first-true matrix scan. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace State
variable {α:Type} {src:α→Word} {p:α→Problem} {s:(x:α)→State (p x)}
theorem host_file (h:Computes src (fun x=>(s x).raw)):
    Computes src (fun x=>(p x).host.raw):=h.first.first
theorem core_file (h:Computes src (fun x=>(s x).raw)):
    Computes src (fun x=>(p x).core.raw):=h.first.second.first
theorem arena_file (h:Computes src (fun x=>(s x).raw)):
    Computes src (fun x=>table (fun v=>decide (v∈(p x).arena))):=h.first.second.second.first
theorem first_file (h:Computes src (fun x=>(s x).raw)):
    N src (fun x=>(p x).first.val):=h.first.second.second.second.first
theorem last_file (h:Computes src (fun x=>(s x).raw)):
    N src (fun x=>(p x).last.val):=h.first.second.second.second.second.first
theorem done_file (h:Computes src (fun x=>(s x).raw)):
    N src (fun x=>(s x).done):=h.second.first
theorem matrix_file (h:Computes src (fun x=>(s x).raw)):
    Computes src (fun x=>(s x).matrix.raw):=h.second.second

abbrev At:=Σp:Problem,State p×Fin p.core.n
def query (q:At):Word:=pair q.2.1.raw (tally q.2.2.val)
def index (q:At):Fin q.1.host.n:=⟨q.2.2.val,lt_of_lt_of_le q.2.2.isLt q.1.core_le⟩

theorem matrix_at (q:At) (v:Fin q.1.host.n):
    q.2.1.matrix.edge (index q) v=decide (q.2.1.assign q.2.2=v):=by
  simp only [matrix,index,q.2.2.isLt,dif_pos]

def row (q:At):FirstTrue:=⟨⟨q.1.host.n,q.1.positive,q.2.1.matrix.edge (index q)⟩,
  ⟨q.2.1.assign q.2.2,by
    change q.2.1.matrix.edge (index q) (q.2.1.assign q.2.2)=true
    rw [matrix_at]
    simp only [decide_true]⟩⟩

theorem chosen (q:At):(row q).chosen=q.2.1.assign q.2.2:=by
  apply FirstTrue.forced
  intro i hi
  change q.2.1.matrix.edge (index q) i=true at hi
  rw [matrix_at] at hi
  exact (of_decide_eq_true hi).symm

theorem row_file:Computes query (fun q=>(row q).raw):=by
  have src:Computes query query:=(copy query).computes
  have dim:N query (fun q=>q.1.host.n):=(host_file src.first).first
  let ctx:=fun z:Σq:At,Fin q.1.host.n=>pair (query z.1) (tally z.2.val)
  have all_:Computes ctx ctx:=(copy ctx).computes
  have cells:Computes ctx (fun z=>[z.1.2.1.matrix.edge (index z.1) z.2]):=
    GraphFile.read_edge ctx (fun z=>z.1.2.1.matrix) (matrix_file all_.first.first)
      (fun z=>index z.1) Sigma.snd all_.first.second all_.second
  exact dim.both (table_write query (fun q=>q.1.host.n)
    (fun q=>q.2.1.matrix.edge (index q)) dim cells)

theorem lookup_file:N query (fun q=>(q.2.1.assign q.2.2).val):=
  (row_file.then_ (FirstTrue.original.reindex row)).congr
    (fun q=>congrArg (fun x:Fin q.1.host.n=>tally x.val) (chosen q))

end State
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.State.lookup_file
