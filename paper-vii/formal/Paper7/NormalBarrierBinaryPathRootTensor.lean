import Paper7.NormalBarrierBinaryPathRootAddress
import Paper7.NormalBarrierBinaryPathScalar

/-! The B_{1,1} input to the historical root is an actual local tensor
on arbitrary port words. Its output coefficient is precisely the
one-bit result of the reindexed ordinary graph. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Historical
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsNetwork.PortWords
open NativePhysicalSlots Geometry NativeNetwork MainReconstruction QuadraticVerifier
open scoped BigOperators

def decode (g:OriginalGraph) (side:Bool) (v:ℕ) (bs:Word) (e:Fin g.E):Bool:=
  if h:filter_ side g.x g.y v e=true then bs[(ordinal _ e h).val]?.getD false else false
theorem decode_record (g:OriginalGraph) (side:Bool) (v:ℕ) (σ:Fin g.E→Bool) (e:Fin g.E)
    (h:filter_ side g.x g.y v e=true):
    decode g side v (selected side g.x g.y v σ) e=σ e:=by
  let q:LocalSpin.Query:=⟨g,v,σ⟩
  rw [decode,dif_pos h,show selected side g.x g.y v σ=List.ofFn (q.data_ side).bits from LocalSpin.local_order side q]
  have valid:(ordinal (filter_ side g.x g.y v) e h).val<(slots (q.data_ side).flags).length:=
    (ordinal (filter_ side g.x g.y v) e h).isLt
  rw [List.getElem?_ofFn,dif_pos valid]
  change σ (physical _ (ordinal _ e h))=σ e
  rw [occupied_ordinal]
def lbit (x:Experiment) (v:Fin x.graph.V) (bs:Word):StatePath.Bit:=x.job.net.lval v (decode x.graph false v.val bs)
def rbit (x:Experiment) (v:Fin x.graph.H) (bs:Word):StatePath.Bit:=x.job.net.rval v (decode x.graph true v.val bs)
theorem left_value (a:Left):lbit a.x a.v (a.spin.word false)=a.x.job.net.lval a.v a.σ:=by
  apply a.x.job.net.llocal;intro e incident
  exact decode_record a.x.graph false a.v.val a.σ e (decide_eq_true (congrArg Fin.val incident.symm))
theorem right_value (a:Right):rbit a.x a.v (a.spin.word true)=a.x.job.net.rval a.v a.σ:=by
  apply a.x.job.net.rlocal;intro e incident
  exact decode_record a.x.graph true a.v.val a.σ e (decide_eq_true (congrArg Fin.val incident.symm))
def readRow (x:Experiment):Fin (x.graph.V+x.graph.H)→Word→StatePath.Bit:=Fin.addCases (lbit x) (rbit x)
def visitValue (v:Visit):StatePath.Bit:=readRow v.x v.i v.q.ports
theorem read_left (x:Experiment) (v:Fin x.graph.V) (bs:Word):
    readRow x (Fin.castAdd x.graph.H v) bs=lbit x v bs:=by simp only [readRow,Fin.addCases_left]
theorem read_right (x:Experiment) (v:Fin x.graph.H) (bs:Word):
    readRow x (Fin.natAdd x.graph.V v) bs=rbit x v bs:=by simp only [readRow,Fin.addCases_right]
theorem left_bit (a:Left):visitValue a.visit=a.x.job.net.lval a.v a.σ:=by
  change readRow a.x (Fin.castAdd a.x.graph.H a.v) a.visit.q.ports=_
  rw [read_left,a.ports];exact left_value a
theorem right_bit (a:Right):visitValue a.visit=a.x.job.net.rval a.v a.σ:=by
  change readRow a.x (Fin.natAdd a.x.graph.V a.v) a.visit.q.ports=_
  rw [read_right,a.ports];exact right_value a
theorem from_words (x:Experiment):contraction (fromPorts x.graph.x x.graph.y (lbit x) (rbit x))=contraction x.job.net:=by
  unfold contraction
  apply Finset.sum_congr (by ext;simp);intro σ _
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr (by ext;simp);intro v _
    change lbit x v (portTable x.graph.x v (fun e=>σ e.val))=_
    rw [port_table,←left_ports x.graph.x x.graph.y v σ];exact left_value ⟨x,v,σ⟩
  · apply Finset.prod_congr (by ext;simp);intro v _
    change rbit x v (portTable x.graph.y v (fun e=>σ e.val))=_
    rw [port_table,←right_ports x.graph.x x.graph.y v σ];exact right_value ⟨x,v,σ⟩
def sourceProblem (x:Experiment):Direct.Problem where
  g:=x.graph
  entry v bs _:=readRow x v bs
theorem entry_scalar (x:Experiment) (i:Fin (x.graph.V+x.graph.H)) (bs:Word):
    (sourceProblem x).originalEntry i bs=Scalar.jet (readRow x i bs):=Scalar.restore _
theorem original_root (x:Experiment):(sourceProblem x).original=Scalar.jet (contraction x.job.net):=by
  let F:=Jet (FinitePrecision.Word 1) 1
  let eval: (Fin x.graph.V→Word→F)→(Fin x.graph.H→Word→F)→F:=
    fun l r=>contraction (fromPorts x.graph.x x.graph.y l r)
  let lf:=fun (v:Fin x.graph.V) (bs:Word)=>(sourceProblem x).originalEntry (Fin.castAdd x.graph.H v) bs
  let rf:=fun (v:Fin x.graph.H) (bs:Word)=>(sourceProblem x).originalEntry (Fin.natAdd x.graph.V v) bs
  have left:lf=(fun v bs=>Scalar.jet (lbit x v bs)):=funext (fun v=>funext (fun bs=>
    (entry_scalar x _ bs).trans (congrArg Scalar.jet (read_left x v bs))))
  have right:rf=(fun v bs=>Scalar.jet (rbit x v bs)):=funext (fun v=>funext (fun bs=>
    (entry_scalar x _ bs).trans (congrArg Scalar.jet (read_right x v bs))))
  have same:eval lf rf=eval (fun v bs=>Scalar.jet (lbit x v bs)) (fun v bs=>Scalar.jet (rbit x v bs)):=
    congrArg₂ eval left right
  exact same.trans ((Direct.map_network Scalar.jet x.graph.x x.graph.y (lbit x) (rbit x)).symm.trans
    (congrArg Scalar.jet (from_words x)))
theorem answer (x:Experiment):(sourceProblem x).answer=[RankReduction.Tape.bit (realTrial x.q x.coins)]:=by
  rw [Direct.Problem.original_answer,original_root,x.root]
  let a:=realTrial x.q x.coins
  change NativeBinary.encode 1 (readJet 1 0 (Scalar.jet a))++[]=[RankReduction.Tape.bit a]
  rw [Scalar.read,List.append_nil,Scalar.encoded]
end Paper7.NormalBarrier.BinaryPath.Historical
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.original_root
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.answer
