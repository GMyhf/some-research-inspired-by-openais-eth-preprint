import Paper7.NormalBarrierTruncatedTemplate
import Paper7.NormalBarrierOwnedTruncatedPin

/-! One positive original-bit query on the unchanged original port graph.
Its true private sum and full root are those of the original pinned relation. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.TruncatedNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original NativeDfsNetwork.PortWords PermissionJetRingRegisters MainReconstruction
open CircuitEncoding OwnedLocals Fingerprint Isolation ExtensionNetwork NativeNetwork
open scoped BigOperators Classical

structure Pin where
  trial : Trial
  bit : Fin trial.host.width
def Pin.template (a : Pin) (v : Site a.trial.host.graph) : TruncatedDirectory.Template a.trial.host.graph.s 1 a.trial.ell where
  ports:=ports a.trial.host.graph v
  hidden:=a.trial.host.hidden v
  factors:=a.trial.host.width+1
  atoms:=Fin.cases ⟨a.trial.host.accept v,0,1⟩ (fun j=>⟨a.trial.host.testAt v j,
    if a.trial.host.owner j=v ∧ j=a.bit then 0 else 1,
    if a.trial.host.owner j=v then a.trial.env.weight j else 1⟩)
def Pin.physical (a : Pin) : TruncatedDirectory.Source:=⟨a.trial.base,a.template⟩

theorem Pin.entry (a : Pin) (v : Site a.trial.host.graph) (ps : Local (endpoint a.trial.host.graph) v) :
    ((a.template v).job (portWord a.trial.host.graph v ps)).value=
      a.trial.embed (OwnedLocals.entry (pin a.trial.host.model a.bit) a.trial.z v ps) := by
  have local_:=OwnedTruncatedMeaning.pin_entry (a.trial.host.presentation v) a.bit
    a.trial.host.graph.s 1 a.trial.ell a.trial.env.weight ps
  have mapped:=OwnedLocals.map_entry a.trial.embed (pin a.trial.host.model a.bit) a.trial.z v ps
  exact local_.trans mapped.symm

theorem Pin.original_entry (a : Pin) (v : Site a.trial.host.graph) (ps : Local (endpoint a.trial.host.graph) v) :
    a.physical.problem.originalEntry v (portWord a.trial.host.graph v ps)=
      OwnedLocals.entry (pin a.trial.host.model a.bit) a.trial.z v ps := by
  apply JetRestore.from_cells 1 a.trial.ell
  intro j
  change array (PermissionModulusLift.lifted a.trial.host.graph.s) (PermissionModulusLift.monic a.trial.host.graph.s)
    (real_degree a.trial.host.graph.s) ((a.template v).job (portWord a.trial.host.graph v ps)).value j.val 0=_
  rw [a.entry v ps]
  exact RootWord.read_base _ _ (real_degree a.trial.host.graph.s) 1 a.trial.ell _ j

theorem pin_contraction {R:Type} [CommRing R] (a:Source) (i:Fin a.width) (z:Fin a.width→R)
    (rows:Site a.graph→Word→R)
    (local_:∀v ps,rows v (portWord a.graph v ps)=OwnedLocals.entry (pin a.model i) z v ps):
    NativeNetwork.contraction (fromPorts a.graph.x a.graph.y (fun v=>rows (Fin.castAdd a.graph.H v))
      (fun v=>rows (Fin.natAdd a.graph.V v)))=OwnedLocals.contract (pin a.model i) z:=by
  let g:=a.graph
  let l:=fun v=>rows (Fin.castAdd g.H v)
  let r:=fun v=>rows (Fin.natAdd g.V v)
  have row (σ:Fin g.E→Bool) (j:Site g):rowEntry g.x g.y l r σ j=
      OwnedLocals.entry (pin a.model i) z j (localBit (endpoint g) σ j):=by
    refine Fin.addCases (fun v=>?_) (fun v=>?_) j
    · rw [rowEntry,Fin.addCases_left,left_ports,←port_table]
      apply (local_ (Fin.castAdd g.H v) (localBit _ σ _)) |> Eq.trans ?_
      rw [portWord,Fin.addCases_left];rfl
    · rw [rowEntry,Fin.addCases_right,right_ports,←port_table]
      apply (local_ (Fin.natAdd g.V v) (localBit _ σ _)) |> Eq.trans ?_
      rw [portWord,Fin.addCases_right];rfl
  rw [OwnedLocals.contract,NativeNetwork.contraction]
  apply Finset.sum_congr (by ext;simp)
  intro σ _
  refine (mask_product g.x g.y l r σ).symm.trans ?_
  exact Finset.prod_congr (by ext;simp) (fun j _=>row σ j)

theorem Pin.original (a : Pin) : a.physical.problem.original=
    OwnedIsolation.rootVector (pin a.trial.host.model a.bit) a.trial.prime :=
  pin_contraction a.trial.host a.bit a.trial.z a.physical.problem.originalEntry a.original_entry

theorem Pin.answer (a : Pin) : a.physical.problem.answer=
    BucketFile.coefficients (OwnedIsolation.rootVector (pin a.trial.host.model a.bit) a.trial.prime) := by
  rw [Direct.Problem.original_answer,a.original]
  exact BucketFile.complete_word _

end Paper7.NormalBarrier.TruncatedNetwork
#print axioms Paper7.NormalBarrier.TruncatedNetwork.Pin.original
#print axioms Paper7.NormalBarrier.TruncatedNetwork.Pin.answer
