import Paper7.AlgebraBridgeOrdinaryTables
import Paper7.AlgebraPermissionBridgeReach

/-! One actual simultaneous reachability expansion. All incoming
arcs and the old membership bits are read from the supplied files.
The finite-control batch loops write and scan the real conjunctions. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

def spread (g:GraphFile) (p:Fin g.n→Bool) (y:Fin g.n):Bool:=
  p y || decide (∃x,(p x && g.edge x y)=true)

structure Masked where
  graph:GraphFile
  marks:Fin graph.n→Bool

namespace Masked
def raw (p:Masked):Word:=pair p.graph.raw (table p.marks)
def advanced (p:Masked):Fin p.graph.n→Bool:=spread p.graph p.marks
abbrev At:=Σp:Masked,Fin p.graph.n
def query (p:At):Word:=pair p.1.raw (tally p.2.val)
abbrev EdgeQuery:=Σp:At,Fin p.1.graph.n
def edgeQuery (p:EdgeQuery):Word:=pair (query p.1) (tally p.2.val)

theorem conjunction:Computes edgeQuery
    (fun p=>[p.1.1.marks p.2 && p.1.1.graph.edge p.2 p.1.2]):=by
  let src:Computes edgeQuery edgeQuery:=(copy edgeQuery).computes
  let g:=fun p:EdgeQuery=>p.1.1.graph
  have graph:Computes edgeQuery (fun p=>(g p).raw):=src.first.first.first
  have marks:Computes edgeQuery (fun p=>table p.1.1.marks):=src.first.first.second
  have x:N edgeQuery (fun p=>p.2.val):=src.second
  have y:N edgeQuery (fun p=>p.1.2.val):=src.first.second
  exact and_ (table_read (fun p=>(g p).n) (fun p=>p.1.1.marks) Sigma.snd x marks)
    (GraphFile.read_edge edgeQuery g graph Sigma.snd (fun p=>p.1.2) x y)

theorem incoming:Computes query
    (fun p=>[decide (∃x,(p.1.marks x && p.1.graph.edge x p.2)=true)]):=by
  have graph:Computes query (fun p=>p.1.graph.raw):=(copy query).computes.first.first
  have count_:N query (fun p=>p.1.graph.n):=GraphFile.dimension query _ graph
  exact table_exists (fun p:At=>p.1.graph.n) (fun p x=>p.1.marks x && p.1.graph.edge x p.2)
    (table_write query (fun p=>p.1.graph.n) (fun p x=>p.1.marks x && p.1.graph.edge x p.2)
      count_ conjunction)

theorem entry:Computes query (fun p=>[p.1.advanced p.2]):=by
  have marks:Computes query (fun p=>table p.1.marks):=(copy query).computes.first.second
  have ix:N query (fun p=>p.2.val):=(copy query).computes.second
  exact or_ (table_read (fun p:At=>p.1.graph.n) (fun p=>p.1.marks) Sigma.snd ix marks) incoming

theorem step:Computes Masked.raw (fun p=>table p.advanced):=
  table_write Masked.raw (fun p=>p.graph.n) Masked.advanced
    (GraphFile.dimension Masked.raw Masked.graph (copy Masked.raw).computes.first) entry

end Masked

def wave (g:GraphFile) (a:Fin g.n):ℕ→Fin g.n→Bool
  | 0=>fun y=>decide (y=a)
  | j+1=>spread g (wave g a j)

theorem wave_membership (g:GraphFile) (a y:Fin g.n) (j:ℕ):
    wave g a j y=true ↔ y∈PermissionBridgeReach.rows g.edge a j:=by
  induction j generalizing y with
  | zero=>simp [wave,PermissionBridgeReach.rows]
  | succ j ih=>
    simp only [wave,spread,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,
      PermissionBridgeReach.rows,PermissionBridgeReach.spread_iff,ih]

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Masked.step
#print axioms Paper7.PermissionBridgeOrdinary.wave_membership
