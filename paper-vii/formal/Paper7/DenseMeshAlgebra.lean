import Paper7.DenseMeshSamples
import Paper7.NativeDfsHistoryHermite

/-! The actual tapered records feed the original common-denominator
Hermite fold, including its final public shift. Its integral local chart
uses only the genuine creation-time representatives of the two banks. -/
noncomputable section
namespace Paper7.DenseCreation.Root
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsActive
open NativeDfsLagrange.Original NativeDfsSchedule NativePackets NativeMesh MainUniform MainUniform.Numbers
open DensePacketRing NativeNetwork NativeOrder NativeBudget TruncatedProbeMenu Polynomial
open scoped BigOperators
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 800000

abbrev packing_ (x : Root) := Physical.Source.map_ ⟨x.parent,x.live.t⟩
abbrev S (x : Root) := x.base.site.scale
abbrev integral (x : Root) := NativeOrder.Coeff (PermissionModulusLift.lifted x.S) 1
abbrev G (x : Root) := x.packing_.G
abbrev ends (x : Root) := x.packing_.old
abbrev ownL (x : Root) := x.L.owner x.ends
abbrev ownR (x : Root) := x.R.owner x.ends
abbrev tabL (x : Root) := x.L.tables x.ends
abbrev tabR (x : Root) := x.R.tables x.ends

def net (x : Root) : Net x.integral := ofTables x.ownL x.ownR (fun v i=>((x.tabL v i).val : x.integral))
  (fun v i=>((x.tabR v i).val : x.integral))
def layout (x : Root) : NativeNetwork.Packing x.net x.base.site.a x.packing_.B where
  P := x.G
  M := ⟨fun _=>Equiv.refl _,fun _ _=>rfl⟩
  rowWire := Equiv.refl _
  colWire := Equiv.refl _
  aligns _ _ := rfl

def Good (x : Root) := ∀ t : x.parent.points, (x.point t).request.Original ∧ (x.point t).request.Live

theorem mapped (x : Root) (t : x.parent.points) :
    (NativeShadow.localPoly x.layout t).map (Placed.reduceAt (PermissionModulusLift.lifted x.S) (sample x t).w 1)=
      (x.point t).request.sourcePoly := by
  let φ := Placed.reduceAt (PermissionModulusLift.lifted x.S) (sample x t).w 1
  let κ := algebraMap Base x.integral
  have rawPoly : NativeShadow.localPoly x.layout t=RootProbes.localPolynomial x.G x.ownL x.ownR x.tabL x.tabR x.integral t.val := rfl
  rw [rawPoly,←RootProbes.local_change x.G x.ownL x.ownR x.tabL x.tabR κ t.val,Polynomial.map_map]
  exact RootProbes.local_change x.G x.ownL x.ownR x.tabL x.tabR (φ.comp κ) t.val

theorem shape (x : Root) (t : x.parent.points) :
    (sample x t).P=(x.point t).request.node.polynomial := by
  let v := (x.point t).request.node
  let block_ := fun n : ℕ=>NativeProbes.interpolate (fun j:Fin n=>NativeDfsProbe.node (PermissionModulusLift.lifted x.S)
    (PermissionModulusSchedule.degree x.S) v.w 1 j.val) (fun j=>v.at_ j.val)
  change block_ (sample x t).N=v.polynomial
  rw [num_eq]
  change NativeProbes.interpolate v.points (fun j=>v.at_ j.val)=v.polynomial
  have same : (fun j : Fin (v.last+1)=>v.at_ j.val)=v.value := by funext j;simp only [Node.at_,dif_pos j.isLt]
  rw [same];rfl


end Paper7.DenseCreation.Root
#print axioms Paper7.DenseCreation.Root.mapped
#print axioms Paper7.DenseCreation.Root.shape
