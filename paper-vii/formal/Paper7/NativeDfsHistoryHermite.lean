import Paper7.NativeDfsHistoryChart
import Paper7.NativeDfsMeasuredOrigin
/-! The actual mesh and derivative order produce the original Hermite
fold. Each output cell reads its own extension coordinate and jet
coefficient from the same complete returned word. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeNetwork NativePackets NativeShadow NativeOrder NativeMesh NativeBudget
open NativeDfsLagrange.Original NativeDfsOrigin.Table FinitePrecision NativeDfsLeaf
open PermissionModulusSchedule PermissionJetRingRegisters PermissionCoordinateInput TruncatedProbeMenu

abbrev Level.ext (b:Level):ℕ:=degree b.s.scale
abbrev Level.count (b:Level):ℕ:=b.z.ell*b.ext
abbrev Level.basis (b:Level):=twoBasis b.hm (by have h:=b.deg;omega) b.z.ell
def Level.rowNum (b:Level) (k:Fin b.count):Fin b.z.ell:=
  ⟨k.val/b.ext,(Nat.div_lt_iff_lt_mul (PermissionModulusSchedule.capacity b.s.scale).2.2.1).mpr k.isLt⟩
def Level.colNum (b:Level) (k:Fin b.count):Fin (n0 b.s.scale+1):=
  ⟨k.val%b.ext,(dim b.s.scale) ▸ Nat.mod_lt k.val (PermissionModulusSchedule.capacity b.s.scale).2.2.1⟩
def Level.index (b:Level) (k:Fin b.count):Fin b.f.natDegree×Fin b.z.ell:=
  ((finCongr b.deg).symm (b.colNum k),b.rowNum k)

theorem Level.flat_coord (b:Level) (k:Fin b.count) (w:ℕ) (x:b.ring):
    array b.f b.hm b.deg (Placed.reduceAt b.f w b.z.ell x) (k.val/b.ext) (k.val%b.ext)=
      reduce w (b.basis.repr x (b.index k)):=
  Placed.coords b.f b.hm b.deg w b.z.ell x (b.rowNum k) (b.colNum k)

abbrev Level.Hermite (b:Level):=b.mesh.parent.H
def Level.rowData (b:Level):Values b.Hermite:=fun i=>(b.mesh.sampled b.values i.1).coords i.2.val

theorem Level.row_coord (b:Level) (i:NativeDfsOrigin.Row b.s.a b.z.u b.s.E) (k:Fin b.count):
    b.rowData i k.val=reduce (b.z.p+extra b.s.E i.1) (b.basis.repr ((localPoly b.F i.1).coeff i.2.val) (b.index k)):=by
  change array b.f b.hm b.deg ((b.mesh.sampled b.values i.1).P.coeff i.2.val) (k.val/b.ext) (k.val%b.ext)=_
  rw [b.chart,Polynomial.coeff_map]
  exact b.flat_coord k (b.w i.1) _

theorem Level.records (b:Level):b.z.order.flatMap (b.mesh.entries b.values)=ordered b.Hermite b.rowData:=by
  rw [Parent.order,List.flatMap_def,List.map_ofFn]
  rfl

def Level.before (b:Level):Leaf:=⟨b.h,⟨b.z.node,b.z.rootV,b.z.rootE,rfl⟩,b.hist,b.ok⟩
abbrev Level.rs (b:Level):=b.z.order.flatMap (b.mesh.entries b.values)
abbrev Level.completed (b:Level):=(b.mesh.finished b.rs).problem

theorem Level.slot (b:Level) (k:Fin b.count):
    publicShift b.z.p b.Hermite.B (b.completed.accumulator k.val)=
      reduce b.z.p (b.basis.repr (contraction b.before.network) (b.index k)):=by
  let q:=b.Hermite
  change publicShift b.z.p q.B (fold (b.z.order.flatMap _) (fun _=>0) k.val)=_
  rw [b.records,original_sum]
  obtain ⟨hu,_,m,ha⟩:=b.scale.mesh b.s
  exact NativeDfsOrigin.Packed.measured b.F (toRational b.f b.z.ell) (Placed.wire_number b.s b.L b.H)
    ha hu ((Nat.zero_le _).trans_lt b.s.active) m (toRational_injective b.hm b.z.ell) b.numeric.rational
    b.basis (b.index k) b.z.p (fun i=>b.rowData i k.val) (fun i=>b.row_coord i k)

theorem Level.answer (b:Level):b.completed.output=b.before.file:=by
  change words b.z.p b.count (fun j=>publicShift b.z.p b.Hermite.B (b.completed.accumulator j))=
    words b.z.p b.count (fun j=>array b.f b.hm b.deg
      (Placed.reduceAt b.f b.z.p b.z.ell (contraction b.before.network)) (j/b.ext) (j%b.ext))
  unfold words
  apply List.flatMap_congr
  intro j hj
  let k:Fin b.count:=⟨j,List.mem_range.mp hj⟩
  exact congrArg (NativeBinary.encode b.z.p) ((b.slot k).trans (b.flat_coord k b.z.p (contraction b.before.network)).symm)

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.Level.answer
