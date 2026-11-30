import Paper7.AlgebraBridgeOrdinaryReach
import Paper7.AlgebraPermissionBridgeCycles

/-! Actual graph-file rewriting: coordinate expansion, shadowing and
directed or undirected edge deletion. The rewrite machine reads each
source cell, tests computed coordinates and prints every new cell. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

theorem table_every {α:Type} {s:α→Word} (n:α→ℕ) (f:(x:α)→Fin (n x)→Bool)
    (dim:N s n) (raw:Computes s (fun x=>table (f x))):
    Computes s (fun x=>[decide (∀i,f x i=true)]):=by
  let ctx:=fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val)
  have get:Computes ctx (fun p=>[f p.1 p.2]):=
    table_read (fun p:Σx,Fin (n x)=>n p.1) (fun p=>f p.1) Sigma.snd
      (copy ctx).computes.second ((copy ctx).computes.first.then_ (raw.reindex Sigma.fst))
  have negs:=table_write s n (fun x i=>!(f x i)) dim (negate get)
  apply (negate (table_exists n (fun x i=>!(f x i)) negs)).congr
  intro x
  apply congrArg (fun b=>[b])
  apply Bool.eq_iff_iff.mpr
  simp

namespace GraphFile
theorem write {α:Type} (s:α→Word) (g:α→GraphFile) (dim:N s (fun x=>(g x).n))
    (entry:Computes
      (fun p:Σx,Fin (g x).n×Fin (g x).n=>pair (s p.1) (pair (tally p.2.1.val) (tally p.2.2.val)))
      (fun p=>[(g p.1).edge p.2.1 p.2.2])):
    Computes s (fun x=>(g x).raw):=by
  let A:=Σx,Fin ((g x).n*(g x).n)
  let ctx:=fun p:A=>pair (s p.1) (tally p.2.val)
  let pos:=fun p:A=>finProdFinEquiv.symm p.2
  have original_:Computes ctx (fun p=>s p.1):=(copy ctx).computes.first
  have size_:N ctx (fun p=>(g p.1).n):=original_.then_ (dim.reindex Sigma.fst)
  have index:N ctx (fun p=>p.2.val):=(copy ctx).computes.second
  have positive (p:A):0<(g p.1).n:=Nat.zero_lt_of_lt (pos p).2.isLt
  have row:N ctx (fun p=>(pos p).1.val):=quot index size_ positive
  have col:N ctx (fun p=>(pos p).2.val):=rem_ index size_ positive
  let request:=fun p:A=>(⟨p.1,pos p⟩:Σx,Fin (g x).n×Fin (g x).n)
  have cell:Computes ctx (fun p=>[(g p.1).cells p.2]):=
    (original_.both (row.both col)).then_ (entry.reindex request)
  exact dim.both (table_write s (fun x=>(g x).n*(g x).n) (fun x=>(g x).cells) (mul dim dim) cell)

def shadow (g:GraphFile):GraphFile:=⟨g.n,PermissionBridgeReach.shadow g.edge⟩

theorem shadow_file:Computes raw (fun g=>g.shadow.raw):=by
  let A:=Σg:GraphFile,Fin g.n×Fin g.n
  let ctx:=fun p:A=>pair p.1.raw (pair (tally p.2.1.val) (tally p.2.2.val))
  have original_:Computes ctx (fun p=>p.1.raw):=(copy ctx).computes.first
  have row:N ctx (fun p=>p.2.1.val):=(copy ctx).computes.second.first
  have col:N ctx (fun p=>p.2.2.val):=(copy ctx).computes.second.second
  have left:=read_edge ctx Sigma.fst original_ (fun p=>p.2.1) (fun p=>p.2.2) row col
  have right:=read_edge ctx Sigma.fst original_ (fun p=>p.2.2) (fun p=>p.2.1) col row
  exact write raw shadow (dimension raw id (copy raw).computes) (or_ left right)
end GraphFile

structure ArcQuery where
  graph:GraphFile
  first:Fin graph.n
  second:Fin graph.n

namespace ArcQuery
def raw (p:ArcQuery):Word:=pair p.graph.raw (pair (tally p.first.val) (tally p.second.val))
def deleted (p:ArcQuery):GraphFile:=⟨p.graph.n,PermissionBridgeReach.delete p.graph.edge p.first p.second⟩
def removed (p:ArcQuery):GraphFile:=⟨p.graph.n,PermissionBridgeReach.removePair p.graph.edge p.first p.second⟩
abbrev At:=Σp:ArcQuery,Fin p.graph.n×Fin p.graph.n
def query (p:At):Word:=pair p.1.raw (pair (tally p.2.1.val) (tally p.2.2.val))

theorem read_edge:Computes query (fun p=>[p.1.graph.edge p.2.1 p.2.2]):=
  GraphFile.read_edge query (fun p=>p.1.graph) (copy query).computes.first.first
    (fun p=>p.2.1) (fun p=>p.2.2) (copy query).computes.second.first (copy query).computes.second.second

theorem forward:Computes query (fun p=>[decide (p.2.1=p.1.first ∧ p.2.2=p.1.second)]):=by
  have src:Computes query query:=(copy query).computes
  apply (and_ (equals src.second.first src.first.second.first)
    (equals src.second.second src.first.second.second)).congr
  intro p;simp only [Bool.decide_and,Fin.val_inj]

theorem backward:Computes query (fun p=>[decide (p.2.1=p.1.second ∧ p.2.2=p.1.first)]):=by
  have src:Computes query query:=(copy query).computes
  apply (and_ (equals src.second.first src.first.second.second)
    (equals src.second.second src.first.second.first)).congr
  intro p;simp only [Bool.decide_and,Fin.val_inj]

theorem deleted_file:Computes raw (fun p=>p.deleted.raw):=
  GraphFile.write raw deleted (GraphFile.dimension raw ArcQuery.graph (copy raw).computes.first)
    (and_ read_edge (negate forward))

theorem removed_file:Computes raw (fun p=>p.removed.raw):=by
  apply GraphFile.write raw removed (GraphFile.dimension raw ArcQuery.graph (copy raw).computes.first)
  apply (and_ read_edge (negate (or_ forward backward))).congr
  intro p;simp only [removed,PermissionBridgeReach.removePair,Bool.decide_or]

end ArcQuery
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.GraphFile.shadow_file
#print axioms Paper7.PermissionBridgeOrdinary.ArcQuery.deleted_file
#print axioms Paper7.PermissionBridgeOrdinary.ArcQuery.removed_file
