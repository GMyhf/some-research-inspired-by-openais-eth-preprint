import Paper7.NormalBarrierExtensionOriginal
import Paper7.NormalBarrierOwnedGraphContraction
import Paper7.NormalBarrierFieldCoordinates
/-! The physical input is the original incidence graph with one acceptance DAG
per vertex and one test DAG at each witness's named owner. Its witness bits
may be private and its vertices may have an empty port list. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsActive NativeDfsExtension NativeDfsLeaf NativeDfsNetwork.PortWords
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots
open CircuitEncoding OwnedLocals Fingerprint NativeNetwork
open scoped BigOperators Classical
abbrev Source.n (a:Source):=FieldParameters.degree a.graph.s a.width-1
abbrev Source.K (a:Source):=FieldModulus.K a.n
def Source.use (a:Source):Use:=⟨originalProfile a.graph.s a.width,1,by decide⟩
abbrev Source.weight (a:Source) (z:Fin a.width→a.K) (i:Fin a.width):Leaf.Cell a.use:=
  (FieldBridge.literal a.n).symm (z i)
def Source.template (a:Source) (z:Fin a.width→a.K) (v:Site a.graph):ExtensionDirectory.Template a.use where
  ports:=ports a.graph v
  hidden:=a.hidden v
  factors:=a.width+1
  atoms:=Fin.cases ⟨a.accept v,0,1⟩ (fun i=>⟨a.testAt v i,1,if a.owner i=v then a.weight z i else 1⟩)
def Source.physical (a:Source) (z:Fin a.width→a.K):ExtensionDirectory.Source where
  graph:=a.base
  field:=originalProfile a.graph.s a.width
  positive:=by change 0<1;decide
  capacity:=mesh_capacity a.graph.s a.width
  programs:=a.template z
theorem Source.entry (a:Source) (z:Fin a.width→a.K) (v:Site a.graph) (ps:Local (endpoint a.graph) v):
    (a.physical z).input.native v (portWord a.graph v ps)=OwnedLocals.entry a.model (a.weight z) v ps:=by
  rw [ExtensionDirectory.Source.native]
  exact (a.presentation v).entry a.use (a.weight z) ps

theorem map_entry {R K:Type} [CommRing R] [CommRing K] {E S:Type} [Fintype S] [DecidableEq S]
    (F:R→+*K) (H:Model E S w) (z:Fin w→R) (v:S) (ps:Local H.endpt v):
    F (OwnedLocals.entry H z v ps)=OwnedLocals.entry H (F∘z) v ps:=by
  classical
  unfold OwnedLocals.entry
  rw [map_sum];apply Finset.sum_congr rfl;intro h _
  unfold OwnedLocals.term;rw [map_mul,map_prod]
  apply congrArg₂ (·*·)
  · cases H.table v ps h <;>simp
  · apply Finset.prod_congr rfl;intro i _
    cases H.bit v i.val ps h <;>simp

theorem Source.mask (a:Source) (z:Fin a.width→a.K) (σ:Fin a.graph.E→Bool) (i:Site a.graph):
    let h:=(a.physical z).input
    rowEntry a.graph.x a.graph.y (fun v=>h.native (Fin.castAdd a.graph.H v))
      (fun v=>h.native (Fin.natAdd a.graph.V v)) σ i=
      OwnedLocals.entry a.model (a.weight z) i (localBit (endpoint a.graph) σ i):=by
  refine Fin.addCases (fun v=>?_) (fun v=>?_) i
  · dsimp only
    rw [rowEntry,Fin.addCases_left,left_ports,←port_table]
    apply (a.entry z (Fin.castAdd a.graph.H v) (localBit _ σ _)) |> Eq.trans ?_
    rw [portWord,Fin.addCases_left];rfl
  · dsimp only
    rw [rowEntry,Fin.addCases_right,right_ports,←port_table]
    apply (a.entry z (Fin.natAdd a.graph.V v) (localBit _ σ _)) |> Eq.trans ?_
    rw [portWord,Fin.addCases_right];rfl

theorem Source.fingerprint (a:Source) (z:Fin a.width→a.K) (W:Finset (Finset (Fin a.width)))
    (odd:∀A∈W,Odd (extensions a.model A).card) (reject:∀A∉W,(extensions a.model A).card=0):
    FieldBridge.literal a.n (NativeNetwork.contraction (a.physical z).input.problem)=MvPolynomial.eval z (Fingerprint.polynomial W):=by
  classical
  letI : CharP a.K 2:=charP_of_injective_algebraMap (algebraMap (ZMod 2) a.K).injective 2
  let F:=(FieldBridge.literal a.n).toRingHom
  have initial : NativeNetwork.contraction (a.physical z).input.problem=OwnedLocals.contract a.model (a.weight z):=
    a.contraction (a.weight z) (a.physical z).input.native (a.entry z)
  refine (congrArg F initial).trans ?_
  refine Eq.trans ?_ (OwnedLocals.fingerprint a.model W odd reject z)
  unfold OwnedLocals.contract
  rw [map_sum];apply Finset.sum_congr rfl;intro σ _
  rw [map_prod];apply Finset.prod_congr rfl;intro i _
  rw [map_entry];change OwnedLocals.entry _ (fun j=>FieldBridge.literal a.n ((FieldBridge.literal a.n).symm (z j))) _ _=_
  simp only [RingEquiv.apply_symm_apply]
end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Source.entry
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Source.fingerprint
