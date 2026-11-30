import Paper7.NormalBarrierBinaryPathDirectory
import Paper7.NormalBarrierBinaryPathProbability
import Paper7.NormalBarrierBinaryPathBudget
import Paper7.NormalBarrierBinaryPathPriorFile
import Paper7.NormalBarrierBinaryPathLayoutFile
import Paper7.NormalBarrierBinaryPathFanout
/-! One fair tape, its actual compact graph, and its historical
binary scalar. The same old acceptance and owner programs determine
the polynomial, the complete seed-space rates, and the local callbacks. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open StatePath LiteralBasis NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
structure Experiment where
  a:ExtensionNetwork.Source
  q:OriginalOutlets a
  separate:Function.Injective q.wire
  coins:Coins a.width
def Experiment.kit (x:Experiment):Public:=⟨x.a.width,x.coins⟩
def Experiment.job (x:Experiment):Geometry.Job:=⟨x.a,x.q,x.separate,x.kit.seed⟩
def Experiment.directory (x:Experiment):=pair x.job.input x.kit.cached
def Experiment.source (x:Experiment):=pair x.job.input x.kit.raw
def Experiment.graph (x:Experiment):OriginalGraph:=x.job.original x.directory
theorem Experiment.ordinary:Prints Experiment.source (OriginalGraph.source∘Experiment.graph):=by
  let s:=copy Experiment.source
  have pub:=s.second.then_ (Public.prepare.reindex Experiment.kit)
  exact Geometry.originalFile Experiment.job Experiment.directory s.first (s.first.both pub)
theorem Experiment.root (x:Experiment):NativeNetwork.contraction x.job.net=realTrial x.q x.coins:=
  NativeDfsNetwork.reindexed ..
theorem Experiment.endpoints (x:Experiment):
    x.graph.x=x.job.net.left ∧ x.graph.y=x.job.net.right ∧ x.graph.p=1 ∧ x.graph.ell=1:=
  ⟨rfl,rfl,rfl,rfl⟩
theorem Experiment.output (x:Experiment) (W:Finset (Finset (Fin x.a.width)))
    (odd:∀A∈W,Odd (OwnedLocals.extensions x.a.model A).card)
    (reject:∀A∉W,(OwnedLocals.extensions x.a.model A).card=0):
    NativeNetwork.contraction x.job.net=
      dual (B x.a.width) x.kit.seed.2 (MvPolynomial.eval x.kit.seed.1 (Fingerprint.polynomial W)):=by
  exact x.job.root.trans (congrArg (dual (B x.a.width) x.kit.seed.2) (OwnedLocals.fingerprint x.a.model W odd reject x.kit.seed.1))
theorem Experiment.empty (x:Experiment) (no:∀A,(OwnedLocals.extensions x.a.model A).card=0):
    NativeNetwork.contraction x.job.net=0:=x.root.trans (sound x.q x.separate no x.coins)
theorem Experiment.gain (x:Experiment) (W:Finset (Finset (Fin x.a.width))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (OwnedLocals.extensions x.a.model A).card)
    (reject:∀A∉W,(OwnedLocals.extensions x.a.model A).card=0):
    Fintype.card (Coins x.a.width)≤4*(winning x.q).card ∧
    64*(Fintype.piFinset (fun _:Fin 3=>losing x.q)).card≤27*Fintype.card (Fin 3→Coins x.a.width) ∧
    2*(Fintype.piFinset (fun _:Fin 3=>losing x.q)).card<Fintype.card (Fin 3→Coins x.a.width):=
  rates x.q x.separate W yes odd reject
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.Experiment.ordinary
#print axioms Paper7.NormalBarrier.BinaryPath.Experiment.output
#print axioms Paper7.NormalBarrier.BinaryPath.Experiment.gain
