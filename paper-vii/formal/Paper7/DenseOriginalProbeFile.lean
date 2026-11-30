import Paper7.DensePhysicalSource
import Paper7.DensePackedProbeJets

/-! Unprocessed original graph, the two creation-width numerical table
banks and the actual retained point suffice for every completed probe and
Taylor coefficient. The original packing is constructed on the tape. -/
noncomputable section
namespace Paper7.DenseCreation
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsActive NativeDfsLagrange.Original NativePhysicalSlots NativePackets
open MainUniform MainUniform.Numbers DensePacketRing
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 550000

structure OriginalPoint where
  q : NodePoint
  b : ℕ
  positive : 0<q.parent.p
  size_ : q.parent.site.E ≤ q.parent.site.scale*q.parent.site.scale/2
  left : DenseMarginalFile.Side q.parent.site.E 2 q.parent.p
  right : DenseMarginalFile.Side q.parent.site.E 2 q.parent.p
  alignL : ∀e,(left.owner e).val=(q.parent.site.x e).val
  alignR : ∀e,(right.owner e).val=(q.parent.site.y e).val

namespace OriginalPoint
abbrev z (v : OriginalPoint) := v.q.parent.site
abbrev F (v : OriginalPoint) := Physical.Source.map_ v.q
def room (v : OriginalPoint) : wires v.F.G*(2^(v.z.a+1)-1)+1 ≤ 2^PermissionModulusSchedule.degree v.z.scale := by
  have n := wire_count v.F.edge v.F.unique_
  change wires v.F.G=v.z.E at n
  rw [n,pow_succ,Nat.mul_comm (2^v.z.a) 2,Nat.add_comm _ 1]
  exact probe_capacity v.z.scale v.z.delta v.z.depth v.z.E ((by decide : 0<6).trans_le v.z.large) v.z.active v.size_

def request (v : OriginalPoint) : Packed where
  m := v.z.E
  p := v.q.parent.p
  bits := v.positive
  b := v.b
  left := v.left
  right := v.right
  s := v.z.scale
  w := v.q.sheet 7
  prec := Nat.add_pos_left v.positive _
  a := v.z.a
  B := v.F.B
  t := v.q.point.val
  d := v.q.sheet 6
  G := v.F.G
  rows := v.F.old
  cols := v.F.old
  room := v.room

def file (v : OriginalPoint) := pair v.q.file (pair v.request.L.source v.request.R.source)
def budget (v : OriginalPoint) := 2^(2^v.z.a)+1

theorem public_ : Computes NodePoint.file (fun z=>tuple (![z.parent.site.scale,z.sheet 7,2^z.parent.site.a,z.point.val.val,z.sheet 6,
    Physical.Source.packets_ z,z.parent.site.E,z.parent.site.a] : Fin 8→ℕ)) := by
  apply (tuple_written NodePoint.file _ _).computes
  intro i;fin_cases i
  · exact Physical.Source.parentField 3
  · exact NodePoint.field 7
  · exact NodePoint.field 2
  · exact (copy NodePoint.file).second
  · exact NodePoint.field 6
  · exact Physical.Source.packets_file
  · exact Physical.Source.parentField 0
  · exact NodePoint.field 1

theorem prepared : Computes file (Packed.raw ∘ request) := by
  have h := (copy file).computes
  have rec_ := h.first.then_ (Physical.Source.original.reindex OriginalPoint.q)
  have header_ := h.first.then_ (public_.reindex OriginalPoint.q)
  exact (header_.both rec_).both h.second

theorem probes : Timed file (fun v=>v.request.node.data) budget :=
  Timed.pre (NativeValueOracle.Capped.totalize prepared) (Packed.samples_ordinary.reindex request) (fun _=>Nat.zero_lt_succ _)

theorem jets : Timed file (fun v=>v.request.node.jets) budget :=
  Timed.pre (NativeValueOracle.Capped.totalize prepared) (Packed.jets_ordinary.reindex request) (fun _=>Nat.zero_lt_succ _)

theorem completed (v : OriginalPoint) (ok : v.request.Original) (live : v.request.Live) :
    (∀j,v.request.node.value j=RootProbes.getProbe v.F.G (v.request.L.owner v.F.old) (v.request.R.owner v.F.old)
      (v.request.L.tables v.F.old) (v.request.R.tables v.F.old) (Element v.z.scale (v.q.sheet 7) 1) v.b v.q.point.val (v.request.node.points j)) ∧
    v.request.node.jets=samples v.z.scale (v.q.sheet 7) 1 (v.q.sheet 6) (fun j=>v.request.sourcePoly.coeff j) :=
  ⟨Packed.value_eq v.request ok,Packed.actual_jets v.request ok live⟩

end OriginalPoint
end Paper7.DenseCreation
#print axioms Paper7.DenseCreation.OriginalPoint.probes
#print axioms Paper7.DenseCreation.OriginalPoint.jets
#print axioms Paper7.DenseCreation.OriginalPoint.completed
