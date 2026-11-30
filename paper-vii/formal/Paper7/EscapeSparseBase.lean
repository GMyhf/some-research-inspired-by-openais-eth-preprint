import Paper7.EscapeSparseValue

/-! The scalar input supplies its graph, precision and signed residue cells.
The one-coordinate unit and structure-table blocks are printed by the same
ordinary machine rather than supplied as advice. -/
noncomputable section
namespace Paper7.EscapeSparse
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers PermissionBridgeOrdinary
open NativeBinary (encode)
open Multiply (Vec block)
open scoped Classical

structure Base where
  graph:PermissionBridgeOrdinary.GraphFile
  root:Fin graph.n
  w:ℕ
  wide:0<w
  x:Fin graph.n×Fin graph.n→ℤ

namespace Base
abbrev data (p:Base):Data:=⟨p.graph,p.root,p.w,1,p.wide,by decide,fun _=>1,fun _=>1,
  fun i _=>p.x (finProdFinEquiv.symm i)⟩
def raw (p:Base):Files.Word:=pair (ReachQuery.raw ⟨p.graph,p.root⟩) (pair (tally p.w)
  (block p.w (flatten p.data.weight)))

theorem single (w:ℕ) (f:Vec 1):block w f=encode w (f 0:FinitePrecision.Word w):=by
  simp [block,Words.bank,NativeMoment.blocks,Words.expansion]

theorem prepared:Computes raw (fun p=>p.data.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have width:N raw Base.w:=src.second.first
  have one_:Computes raw (fun p=>encode p.w (1:FinitePrecision.Word p.w)):=by
    apply (Words.nat_word raw Base.w (fun _=>1) (fun p=>one_lt_pow₀ (by decide) p.wide.ne') width (const raw 1)).congr
    intro p;simp
  apply (src.first.both (width.both ((const raw 1).both (one_.both (one_.both src.second.second))))).congr
  intro p;simp only [data,Data.raw,single,Int.cast_one]

def scalar (p:Base):FinitePrecision.Word p.w:=HamiltonianPolynomial.polynomial p.graph.edge
  (fun e=>(p.x e:FinitePrecision.Word p.w))

theorem value (p:Base) (index:PermanentEncoding.Edge p.graph.edge→ℕ) (sum:(∑e,index e)≤p.graph.n)
    (zero_:∀e,index e=0→p.x e.val=0):block p.w p.data.output=encode p.w p.scalar:=by
  let b:=Module.Basis.singleton (Fin 1) (FinitePrecision.Word p.w)
  let x (e:Fin p.graph.n×Fin p.graph.n):FinitePrecision.Word p.w:=p.x e
  have h0:p.data.Represents b p.data.one (1:FinitePrecision.Word p.w):=by intro k;simp [data,b]
  have hw (i:Fin p.data.arcs):p.data.Represents b (p.data.weight i) (x (finProdFinEquiv.symm i)):=by
    intro k;simp [data,b,x]
  have ht (i j k:Fin p.data.d):(p.data.T (Multiply.address k i j):FinitePrecision.Word p.w)=MainSupplied.constants b i j k:=by
    simp [b,MainSupplied.constants]
  have sparse: (SparseHamiltonian.support (fun e:PermanentEncoding.Edge p.graph.edge=>x e.val)).card≤p.graph.n:=
    (SparseHamiltonian.support_from_indices _ index (fun e h=>by simp [x,zero_ e h])).trans sum
  have result:=p.data.original b x h0 hw ht sparse 0
  rw [single];apply congrArg (encode p.w);simpa only [b,Module.Basis.singleton_repr] using result

structure Grid extends Base where
  index:PermanentEncoding.Edge graph.edge→ℕ
  sum:(∑e,index e)≤graph.n
  zero_:∀e,index e=0→x e.val=0

theorem ordinary:Computes (fun p:Grid=>p.toBase.raw) (fun p=>encode p.w p.toBase.scalar):=by
  apply ((prepared.then_ (Data.ordinary.reindex data)).reindex Grid.toBase).congr
  intro p;exact value _ p.index p.sum p.zero_

end Base
end Paper7.EscapeSparse
#print axioms Paper7.EscapeSparse.Base.ordinary
