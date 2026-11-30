import Paper7.EscapeSparseMultiply
import Paper7.AlgebraBridgeOrdinaryGraphOps
import Paper7.NativeValueWordCompare

/-! The dense numerical instance file contains the graph, the root, operand
precision and basis dimension, all coefficients of one and multiplication,
and one complete coordinate record per possible arc in row-major order. -/
noncomputable section
namespace Paper7.EscapeSparse
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers PermissionBridgeOrdinary
open Multiply (Vec block)
open scoped Classical

def flatten {n d:ℕ} (x:Fin n→Vec d):Vec (n*d):=fun i=>x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

structure Data where
  graph:PermissionBridgeOrdinary.GraphFile
  root:Fin graph.n
  w:ℕ
  d:ℕ
  wide:0<w
  dim:0<d
  one:Vec d
  T:Vec ((d*d)*d)
  weight:Fin (graph.n*graph.n)→Vec d

namespace Data
def raw (p:Data):Word:=pair (ReachQuery.raw ⟨p.graph,p.root⟩) (pair (tally p.w) (pair (tally p.d)
  (pair (block p.w p.one) (pair (block p.w p.T) (block p.w (flatten p.weight))))))

theorem head_:Computes raw (fun p=>p.graph.raw):=(copy raw).computes.first.first
theorem n_:N raw (fun p=>p.graph.n):=head_.first
theorem w_:N raw Data.w:=(copy raw).computes.second.first
theorem d_:N raw Data.d:=(copy raw).computes.second.second.first
def arcs (p:Data):=p.graph.n*p.graph.n
theorem arcs_:N raw arcs:=mul n_ n_
theorem npos (p:Data):0<p.graph.n:=Nat.zero_lt_of_lt p.root.isLt
theorem positive (p:Data):0<p.arcs:=Nat.mul_pos p.npos p.npos
theorem unit_:Computes raw (fun p=>block p.w p.one):=(copy raw).computes.second.second.second.first
theorem table_:Computes raw (fun p=>block p.w p.T):=(copy raw).computes.second.second.second.second.first
abbrev At:=Σp:Data,Fin p.arcs
def atFile (p:At):Word:=pair p.1.raw (tally p.2.val)
abbrev Slot:=Σp:At,Fin p.1.d
def slotFile (p:Slot):Word:=pair (atFile p.1) (tally p.2.val)

theorem slot:Words.Out slotFile (fun p=>p.1.1.w) (fun p=>p.1.1.weight p.1.2 p.2):=by
  have src:Computes slotFile slotFile:=(copy slotFile).computes
  have orig:Computes slotFile (fun p=>p.1.1.raw):=src.first.first
  have d:=orig.then_ (d_.reindex (fun p:Slot=>p.1.1))
  have w:=orig.then_ (w_.reindex (fun p:Slot=>p.1.1))
  let pos (p:Slot):=finProdFinEquiv (p.1.2,p.2)
  have rank:N slotFile (fun p=>(pos p).val):=plus src.second (mul d src.first.second)
  apply (Words.read slotFile _ _ (fun p=>flatten p.1.1.weight) pos w rank
    orig.second.second.second.second.second).congr
  intro p
  exact congrArg (fun u:Fin p.1.1.arcs×Fin p.1.1.d=>NativeBinary.encode p.1.1.w
    ((p.1.1.weight u.1 u.2):FinitePrecision.Word p.1.1.w))
    ((@finProdFinEquiv p.1.1.arcs p.1.1.d).symm_apply_apply (p.1.2,p.2))

theorem word:Computes atFile (fun p=>block p.1.w (p.1.weight p.2)):=
  Words.write atFile _ _ _ (fun p=>p.1.dim) (copy atFile).computes.first.second.second.first slot

theorem blank {α:Type} (s:α→Word) (w d:α→ℕ) (dim:∀i,0<d i) (W:N s w) (D:N s d):
    Computes s (fun p=>block (w p) (fun _:Fin (d p)=>(0:ℤ))):=by
  apply Words.write s _ _ _ dim D
  let q:=fun p:Σi,Fin (d i)=>pair (s p.1) (tally p.2.val)
  have ww:N q (w∘Sigma.fst):=(copy q).computes.first.then_ (W.reindex Sigma.fst)
  exact Words.nat_word q _ (fun _=>0) (fun _=>Nat.two_pow_pos _) ww (const q 0)

def live (p:Data) (i:Fin p.arcs):Bool:=
  decide (block p.w (p.weight i)≠block p.w (fun _:Fin p.d=>(0:ℤ)))

theorem live_:Computes atFile (fun p=>[p.1.live p.2]):=by
  have orig:Computes atFile (fun p=>p.1.raw):=(copy atFile).computes.first
  have zero_:=blank atFile (fun p=>p.1.w) (fun p=>p.1.d) (fun p=>p.1.dim)
    (orig.then_ (w_.reindex Sigma.fst)) (orig.then_ (d_.reindex Sigma.fst))
  have eq_:=(word.both zero_).then_ (NativeValueOracle.WordCompare.equal.reindex
    (fun p:At=>(block p.1.w (p.1.weight p.2),block p.1.w (fun _:Fin p.1.d=>(0:ℤ))))).computes
  exact (negate eq_).congr (by intro i;simp [live])

def present (p:Data) (i:Fin p.arcs):Bool:=p.graph.cells i && p.live i
def support_ (p:Data):PermissionBridgeOrdinary.GraphFile:=
  ⟨p.graph.n,fun i j=>p.graph.edge i j && p.live (finProdFinEquiv (i,j))⟩
theorem allowed_:Computes atFile (fun p=>[p.1.graph.cells p.2]):=by
  have src:Computes atFile atFile:=(copy atFile).computes
  exact table_read (fun p:At=>p.1.arcs) (fun p=>p.1.graph.cells) Sigma.snd src.second src.first.first.first.second
theorem present_:Computes atFile (fun p=>[p.1.present p.2]):=and_ allowed_ live_
theorem graph_file:Computes raw (fun p=>p.support_.raw):=by
  have cells:=table_write raw arcs present arcs_ present_
  apply (n_.both cells).congr
  intro p;congr 1;apply congrArg table;funext i
  exact congrArg (fun j=>p.graph.cells i && p.live j) ((@finProdFinEquiv p.graph.n p.graph.n).apply_symm_apply i).symm
end Data
end Paper7.EscapeSparse
#print axioms Paper7.EscapeSparse.Data.graph_file
