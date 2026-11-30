import Paper7.DenseMeshHermite

/-! Exact correctness of the original root output after the signed
common-denominator combination. Its native integral graph is obtained
by applying the canonical creation-time representative to each raw entry. -/
noncomputable section
namespace Paper7.DenseCreation.Root
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsActive
open NativeDfsLagrange.Original NativeDfsSchedule NativePackets NativeMesh NativeDfsOrigin NativeDfsOrigin.Table
open DensePacketRing NativeNetwork NativeOrder NativeBudget TruncatedProbeMenu Polynomial FinitePrecision
open PermissionModulusSchedule PermissionJetRingRegisters PermissionCoordinateInput
open scoped BigOperators
set_option maxHeartbeats 850000

abbrev ext (x : Root) := degree x.S
abbrev f (x : Root) := PermissionModulusLift.lifted x.S
abbrev hm (x : Root) := PermissionModulusLift.monic x.S
abbrev deg (x : Root) := real_degree x.S
abbrev count (x : Root) := 1*x.ext
abbrev basis (x : Root) := twoBasis x.hm (by have h:=x.deg;omega) 1
def rowNum (x : Root) (k : Fin x.count) : Fin 1 := ⟨k.val/x.ext,(Nat.div_lt_iff_lt_mul (capacity x.S).2.2.1).mpr k.isLt⟩
def colNum (x : Root) (k : Fin x.count) : Fin (n0 x.S+1) := ⟨k.val%x.ext,(dim x.S) ▸ Nat.mod_lt _ (capacity x.S).2.2.1⟩
def index_ (x : Root) (k : Fin x.count) : Fin x.f.natDegree × Fin 1 := ((finCongr x.deg).symm (x.colNum k),x.rowNum k)
def word (x : Root) := RingFiles.block x.S x.base.p 1 (Placed.reduceAt x.f x.base.p 1 (contraction x.net))

theorem flat_ (x : Root) (k : Fin x.count) (w : ℕ) (a : x.integral) :
    array x.f x.hm x.deg (Placed.reduceAt x.f w 1 a) (k.val/x.ext) (k.val%x.ext)=
      TruncatedProbeMenu.reduce w (x.basis.repr a (x.index_ k)) :=
  Placed.coords x.f x.hm x.deg w 1 a (x.rowNum k) (x.colNum k)

def rowData (x : Root) : Values x.live.H := fun i=>(x.sample i.1).coords i.2.val

theorem coordinate (x : Root) (good : x.Good) (i : NativeDfsOrigin.Row x.base.site.a x.parent.u x.base.site.E) (k : Fin x.count) :
    x.rowData i k.val=TruncatedProbeMenu.reduce (x.base.p+extra x.base.site.E i.1)
      (x.basis.repr ((NativeShadow.localPoly x.layout i.1).coeff i.2.val) (x.index_ k)) := by
  change array x.f x.hm x.deg ((x.sample i.1).P.coeff i.2.val) (k.val/x.ext) (k.val%x.ext)=_
  rw [correct x good,Polynomial.coeff_map]
  exact flat_ x k (x.sample i.1).w _

theorem records (x : Root) : x.done_.rows=NativeDfsOrigin.Table.ordered x.live.H x.rowData := by
  change x.parent.order.flatMap (entryList x)=NativeDfsOrigin.Table.ordered x.live.H x.rowData
  rw [Parent.order,List.flatMap_def,List.map_ofFn];rfl

end Paper7.DenseCreation.Root
#print axioms Paper7.DenseCreation.Root.coordinate
#print axioms Paper7.DenseCreation.Root.records
