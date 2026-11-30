import Paper7.DenseOriginalHermiteCoordinates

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

theorem slot (x : Root) (good : x.Good) (k : Fin x.count) :
    publicShift x.base.p x.live.H.B (x.done_.problem.accumulator k.val)=
      TruncatedProbeMenu.reduce x.base.p (x.basis.repr (contraction x.net) (x.index_ k)) := by
  let s:=x.base.site
  change publicShift x.base.p x.live.H.B (fold x.done_.rows (fun _=>0) k.val)=_
  rw [records,original_sum]
  have wire := (x.point x.live.t).request.n_eq
  have au : x.parent.u≤s.a:=Point.coordinate (l:=(s.scale/s.delta).log2) (j:=s.depth)
  have Lb := (NativePhysicalSlots.File.active_grid s.scale s.delta s.depth s.E ((by decide : 0<6).trans_le s.large) s.active).2.2
  have sa : s.a≤s.E := (Nat.lt_two_pow_self (n:=s.a)).le.trans Lb
  have aPos : 0<s.a:=x.up.trans_le au
  let O := numericOrder x.hm (by have:=x.deg;omega) 1
  exact NativeDfsOrigin.Packed.measured x.layout (toRational x.f 1) wire aPos x.up ((Nat.zero_le _).trans_lt s.active) (au.trans sa)
    (toRational_injective x.hm 1) O.rational x.basis (x.index_ k) x.base.p (fun i=>x.rowData i k.val) (fun i=>coordinate x good i k)

theorem original (x : Root) (good : x.Good) : x.output=x.word := by
  change words x.base.p x.count (fun j=>publicShift x.base.p x.live.H.B (x.done_.problem.accumulator j))=
    words x.base.p x.count (fun j=>array x.f x.hm x.deg (Placed.reduceAt x.f x.base.p 1 (contraction x.net)) (j/x.ext) (j%x.ext))
  unfold words
  apply List.flatMap_congr;intro j hj
  let k : Fin x.count:=⟨j,List.mem_range.mp hj⟩
  exact congrArg (NativeBinary.encode x.base.p) ((slot x good k).trans (flat_ x k x.base.p (contraction x.net)).symm)

theorem complete : Timed (source ∘ Subtype.val (p:=Good)) (word ∘ Subtype.val (p:=Good)) (gas ∘ Subtype.val (p:=Good)) :=
  (physically.reindex Subtype.val).congr_ (fun x=>original x.val x.property)

end Paper7.DenseCreation.Root
#print axioms Paper7.DenseCreation.Root.original
#print axioms Paper7.DenseCreation.Root.complete
