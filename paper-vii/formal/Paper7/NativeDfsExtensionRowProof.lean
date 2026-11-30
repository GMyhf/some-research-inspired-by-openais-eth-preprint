import Paper7.NativeDfsExtensionChildChart
import Paper7.NativeDfsExtensionHermite
import Paper7.NativeDfsHistoryHermite
/-! All original Hermite coefficients and the complete parent file are
jointly reconstructed in the physical power basis of the chosen f. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsActive NativeDfsActive.History NativeNetwork NativePackets NativeShadow NativeOrder NativeMesh NativeBudget
open NativeDfsLagrange.Original NativeDfsOrigin.Table FinitePrecision NativeDfsLeaf
open PermissionJetRingRegisters PermissionCoordinateInput TruncatedProbeMenu
abbrev Layer.live (b:Layer) : Live := ⟨b.field,b.geo.mesh.parent⟩
abbrev Layer.hermite (b:Layer):=b.live.parent
abbrev Layer.basis (b:Layer):=twoBasis b.hm (by have h:=b.deg;omega) 1
def Layer.index (b:Layer) (k:Fin b.field.e):Fin b.f.natDegree×Fin 1:=((finCongr b.deg).symm k,0)
theorem Layer.coord (b:Layer) (k:Fin b.field.e) (w:ℕ) (x:b.ring):
    array b.f b.hm b.deg (Placed.reduceAt b.f w 1 x) (k.val/b.field.e) (k.val%b.field.e)=
      reduce w (b.basis.repr x (b.index k)):=by
  rw [Nat.div_eq_of_lt k.isLt,Nat.mod_eq_of_lt k.isLt]
  exact Placed.coords b.f b.hm b.deg w 1 x (0:Fin 1) k
def Layer.rowData (b:Layer):NativeDfsOrigin.Table.Values b.hermite:=fun i=>(b.sampled i.1).cells i.2.val
theorem Layer.row_coord (b:Layer) (i:NativeDfsOrigin.Row b.s.a b.z.u b.s.E) (k:Fin b.field.e):
    b.rowData i k.val=reduce (b.z.p+extra b.s.E i.1) (b.basis.repr ((localPoly b.F i.1).coeff i.2.val) (b.index k)):=by
  change array b.f b.hm b.deg ((b.sampled i.1).chart.polynomial.coeff i.2.val) (k.val/b.field.e) (k.val%b.field.e)=_
  rw [b.chart,Polynomial.coeff_map]
  exact b.coord k (b.w i.1) _
def Layer.entries (b:Layer) (t:b.z.points):List (Entry b.hermite):=(b.sampled t).input.records
theorem Layer.records (b:Layer):b.z.order.flatMap b.entries=ordered b.hermite b.rowData:=by
  rw [NativeDfsActive.Parent.order,List.flatMap_def,List.map_ofFn]
  rfl
abbrev Layer.rs (b:Layer):=b.z.order.flatMap b.entries
abbrev Layer.completed (b:Layer):NativeDfsExtension.Recovery:=⟨b.live,b.rs⟩
theorem Layer.slot (b:Layer) (k:Fin b.field.e):
    publicShift b.z.p b.hermite.B (b.completed.problem.accumulator k.val)=
      reduce b.z.p (b.basis.repr (contraction (b.input.net b.z.node b.geo.hist)) (b.index k)):=by
  let q:=b.hermite
  change publicShift b.z.p q.B (fold (b.z.order.flatMap _) (fun _=>0) k.val)=_
  rw [b.records,original_sum]
  obtain ⟨hu,_,m,ha⟩:=b.geo.scale.mesh b.s
  exact NativeDfsOrigin.Packed.measured b.F (toRational b.f 1) (Placed.wire_number b.s b.L b.H)
    ha hu ((Nat.zero_le _).trans_lt b.s.active) m (toRational_injective b.hm 1) b.numeric.rational
    b.basis (b.index k) b.z.p (fun i=>b.rowData i k.val) (fun i=>b.row_coord i k)
theorem Layer.answer (b:Layer):b.completed.problem.output=b.input.bytes b.z.node b.geo.hist:=by
  change words b.z.p b.field.e (fun j=>publicShift b.z.p b.hermite.B (b.completed.problem.accumulator j))=
    xBlock b.z.p 1 b.field.e (array b.f b.hm b.deg
      (Placed.reduceAt b.f b.z.p 1 (contraction (b.input.net b.z.node b.geo.hist))))
  unfold xBlock
  rw [Nat.one_mul]
  unfold words
  apply List.flatMap_congr
  intro j hj
  let k:Fin b.field.e:=⟨j,List.mem_range.mp hj⟩
  exact congrArg (NativeBinary.encode b.z.p) ((b.slot k).trans (b.coord k b.z.p (contraction (b.input.net b.z.node b.geo.hist))).symm)
end Paper7.NativeDfsExtension
