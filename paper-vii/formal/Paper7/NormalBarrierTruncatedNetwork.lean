import Paper7.NormalBarrierOwnedGraphContraction
import Paper7.NormalBarrierOwnedTruncatedMeaning
import Paper7.NormalBarrierOwnedMap
import Paper7.NormalBarrierTruncatedRoot
import Paper7.NormalBarrierWeightFile
import Paper7.NormalBarrierJetRestore
import Paper7.NormalBarrierBucketMeaning

/-! Every sparse trial is the original Boolean source on its original
physical port graph. The auxiliary-register private sums, projected to
all original V coordinates, contract to that same owner's rootVector. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.TruncatedNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original PermissionJetRingRegisters MainReconstruction
open CircuitEncoding OwnedLocals Fingerprint Isolation ExtensionNetwork
open scoped BigOperators Classical

structure Trial where
  host : Source
  prime : ℕ
  positive : 0<prime
def Trial.env (a : Trial) : WeightFile.Input:=⟨a.host.graph.s,a.host.width,a.prime,a.positive⟩
def Trial.ell (a : Trial):=a.env.ell
def Trial.base (a : Trial) : OriginalGraph:={a.host.base with ell:=a.ell}
def Trial.z (a : Trial) (j : Fin a.host.width) : Trunc a.ell:=generator a.ell^(2^j.val%a.prime)
def Trial.embed (a : Trial):Trunc a.ell→+*Element a.host.graph.s 1 a.ell:=
  RootWord.embedding (PermissionModulusLift.lifted a.host.graph.s) 1 a.ell

def Trial.template (a : Trial) (v : Site a.host.graph) : TruncatedDirectory.Template a.host.graph.s 1 a.ell where
  ports:=ports a.host.graph v
  hidden:=a.host.hidden v
  factors:=a.host.width+1
  atoms:=Fin.cases ⟨a.host.accept v,0,1⟩
    (fun i=>⟨a.host.testAt v i,1,if a.host.owner i=v then a.env.weight i else 1⟩)
def Trial.physical (a : Trial) : TruncatedDirectory.Source:=⟨a.base,a.template⟩

theorem Trial.entry (a : Trial) (v : Site a.host.graph) (ps : Local (endpoint a.host.graph) v) :
    ((a.template v).job (portWord a.host.graph v ps)).value=
      a.embed (OwnedLocals.entry a.host.model a.z v ps) := by
  have local_:=OwnedTruncatedMeaning.entry (a.host.presentation v) a.host.graph.s 1 a.ell (a.env.weight) ps
  have mapped:=OwnedLocals.map_entry a.embed a.host.model a.z v ps
  exact local_.trans mapped.symm

theorem Trial.original_entry (a : Trial) (v : Site a.host.graph) (ps : Local (endpoint a.host.graph) v) :
    a.physical.problem.originalEntry v (portWord a.host.graph v ps)=OwnedLocals.entry a.host.model a.z v ps := by
  apply JetRestore.from_cells 1 a.ell
  intro j
  change array (PermissionModulusLift.lifted a.host.graph.s) (PermissionModulusLift.monic a.host.graph.s)
    (real_degree a.host.graph.s) ((a.template v).job (portWord a.host.graph v ps)).value j.val 0=_
  rw [a.entry v ps]
  exact RootWord.read_base _ _ (real_degree a.host.graph.s) 1 a.ell _ j

theorem Trial.original (a : Trial) : a.physical.problem.original=OwnedIsolation.rootVector a.host.model a.prime :=
  a.host.contraction a.z a.physical.problem.originalEntry a.original_entry

theorem Trial.answer (a : Trial) : a.physical.problem.answer=
    BucketFile.coefficients (OwnedIsolation.rootVector a.host.model a.prime) := by
  rw [Direct.Problem.original_answer,a.original]
  exact BucketFile.complete_word _

end Paper7.NormalBarrier.TruncatedNetwork
#print axioms Paper7.NormalBarrier.TruncatedNetwork.Trial.original
#print axioms Paper7.NormalBarrier.TruncatedNetwork.Trial.answer
