import Paper7.NormalBarrierBinaryPathRootTensor
import Paper7.NormalBarrierBinaryPathNativeEnds
import Paper7.NormalBarrierBinaryPathPrivateRow
import Paper7.NormalBarrierTimedChoice

/-! Run each real tensor on the actual combined historical address and
port word. All added sites have polynomial clocks. An original site's
unchanged private width controls only its own inherited cost. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Historical
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeValueOracle
open Geometry NativePorts BitPath QuadraticVerifier
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
def result (v:Visit):Word:=[RankReduction.Tape.bit (visitValue v)]
abbrev Printed {A:Type} (f:A→Visit):=Prints (Visit.raw ∘ f) (result ∘ f)
def tapRow (p:CopyAt):Left:=⟨p.x,vertex p.x.a p.row.v,p.σ⟩
def blockRow (p:GatePorts.Query):Left:=⟨p.x,vertex p.x.a p.v,p.σ⟩
def endRow (side:Bool) (p:Boundary):Left:=⟨p.x,vertex p.x.a (p.v side),p.σ⟩
def colRow (p:Column):Right:=⟨p.x,wire p.x.a p.e,p.σ⟩
theorem leftFile {A:Type} (f:A→Left)
    (run:Prints (fun a=>(f a).spin.key false) (fun a=>[RankReduction.Tape.bit ((f a).x.job.net.lval (f a).v (f a).σ)])):
    Printed (Left.visit ∘ f):=by
  apply ((Left.key.reindex f).then_ run).congr;intro a
  exact congrArg (fun k=>[RankReduction.Tape.bit k]) (left_bit (f a)).symm
theorem tapFile:Printed (Left.visit ∘ tapRow):=leftFile tapRow CopyAt.entry
theorem blockFile:Printed (Left.visit ∘ blockRow):=leftFile blockRow GatePorts.original_bit
theorem startFile:Printed (Left.visit ∘ endRow false):=leftFile _ Boundary.startFile
theorem finishFile:Printed (Left.visit ∘ endRow true):=leftFile _ Boundary.endFile
theorem colFile:Printed (Right.visit ∘ colRow):=by
  apply ((Right.key.reindex colRow).then_ Column.entry).congr;intro a
  exact congrArg (fun k=>[RankReduction.Tape.bit k]) (right_bit (colRow a)).symm
structure Old where
  x:Experiment
  v:ExtensionNetwork.Site x.a.graph
  σ:Fin x.graph.E→Bool
def Old.row (a:Old):Left:=⟨a.x,vertex a.x.a (BitPath.prior a.v),a.σ⟩
def Old.prior (a:Old):PriorPorts.Query:=⟨a.x.job,a.x.kit.cached,a.v,a.σ⟩
def Old.visit (a:Old):Visit:=a.row.visit
def hiddenBound (x:Experiment):=Finset.univ.sup x.a.hidden
def charge (x:Experiment) (n:ℕ):=if h:n<x.a.graph.V+x.a.graph.H then
  2^(x.a.hidden ⟨n,h⟩)+1 else 1
def gas (v:Visit):=charge v.x v.i.val
theorem gas_pos (v:Visit):0<gas v:=by
  unfold gas charge;split <;>exact Nat.succ_pos _
theorem gas_cap (v:Visit):gas v≤2^hiddenBound v.x+1:=by
  unfold gas charge;split
  · exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide:0<2) (Finset.le_sup (Finset.mem_univ _))) 1
  · exact Nat.succ_le_succ (Nat.zero_le _)
theorem charge_old (x:Experiment) (v:ExtensionNetwork.Site x.a.graph):
    charge x v.val=2^(x.a.hidden v)+1:=dif_pos v.isLt
theorem Old.gas_eq (a:Old):gas a.visit=2^(a.x.a.hidden a.v)+1:=charge_old a.x a.v
theorem Old.machine:DensePacketRing.Timed (Visit.raw ∘ Old.visit) (result ∘ Old.visit) (gas ∘ Old.visit):=by
  have raw:Prints (Visit.raw ∘ Old.visit) (PriorPorts.Query.raw ∘ Old.prior):=Left.key.reindex Old.row
  have low:=DensePacketRing.Timed.pre raw (PriorPorts.private_row.reindex Old.prior) (fun _=>Nat.succ_pos _)
  have correct:DensePacketRing.Timed (Visit.raw ∘ Old.visit) (result ∘ Old.visit) (fun a=>2^(a.x.a.hidden a.v)+1):=
    low.congr_ (fun a=>congrArg (fun k=>[RankReduction.Tape.bit k]) (left_bit a.row).symm)
  exact correct.enlarge (fun a=>(Old.gas_eq a).ge)
end Paper7.NormalBarrier.BinaryPath.Historical
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.blockFile
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.Old.machine
