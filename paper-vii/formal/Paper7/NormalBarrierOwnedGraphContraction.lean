import Paper7.NormalBarrierOwnedGraphSource
/-! Port-indexed rows on the same graph give exactly the original owner
contraction. The identity applies in both coefficient rings. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsActive NativeDfsExtension NativeDfsLeaf NativeDfsNetwork.PortWords
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots
open CircuitEncoding OwnedLocals Fingerprint NativeNetwork
open scoped BigOperators Classical
theorem Source.contraction {R:Type} [CommRing R] (a:Source) (z:Fin a.width→R) (rows:Site a.graph→Word→R)
    (local_:∀v ps,rows v (portWord a.graph v ps)=OwnedLocals.entry a.model z v ps):
    NativeNetwork.contraction (fromPorts a.graph.x a.graph.y (fun v=>rows (Fin.castAdd a.graph.H v))
      (fun v=>rows (Fin.natAdd a.graph.V v)))=OwnedLocals.contract a.model z:=by
  classical
  let g:=a.graph
  let l:=fun v=>rows (Fin.castAdd g.H v)
  let r:=fun v=>rows (Fin.natAdd g.V v)
  have row (σ:Fin g.E→Bool) (i:Site g):rowEntry g.x g.y l r σ i=OwnedLocals.entry a.model z i (localBit (endpoint g) σ i):=by
    refine Fin.addCases (fun v=>?_) (fun v=>?_) i
    · rw [rowEntry,Fin.addCases_left,left_ports,←port_table]
      apply (local_ (Fin.castAdd g.H v) (localBit _ σ _)) |> Eq.trans ?_
      rw [portWord,Fin.addCases_left];rfl
    · rw [rowEntry,Fin.addCases_right,right_ports,←port_table]
      apply (local_ (Fin.natAdd g.V v) (localBit _ σ _)) |> Eq.trans ?_
      rw [portWord,Fin.addCases_right];rfl
  rw [OwnedLocals.contract,NativeNetwork.contraction]
  apply Finset.sum_congr (by ext; simp)
  intro σ _
  refine (mask_product g.x g.y l r σ).symm.trans ?_
  exact Finset.prod_congr (by ext; simp) (fun i _=>row σ i)

end Paper7.NormalBarrier.ExtensionNetwork
