import Paper7.DensePacketOriginalNode
import Paper7.NativeDfsPublicProbePayload
import Paper7.NativeCauchyBinaryFile
import Paper7.NativeJetArrayFile

/-! An indexed original matrix entry is computed from the two public
slot numbers and the probe ordinal. The ordinary program constructs
the unramified modulus, point, omitted Cauchy factor and full ring word. -/
noncomputable section
namespace Paper7.DensePacketRing.Kernel
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsActive.Probe
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open NativePackets NativeDfsLagrange.Original PermissionModulusSchedule
open NativeCauchy NativeCauchyMachine MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open FinitePrecision
open scoped Polynomial
attribute [local irreducible] Prints Computes

structure Job extends Data where
  a : ℕ
  t : FinitePrecision.Word (a+1)
  row : Fin (2^a)
  col : Fin (2^a)

namespace Job
def ptr (u : Job) : FinitePrecision.Word (u.a+1) := ((2^u.a+u.col.val-u.row.val:ℕ):_)
def info (u : Job) : Fin 4→ℕ := ![2^u.a,u.t.val,u.row.val,u.col.val]
def file (u : Job) := pair u.toData.source (tuple u.info)
def dims (u : Job) : Fin 7→ℕ := ![u.w,u.ell,u.toData.n,2^(u.a+1),(origin u.a).val,u.t.val,u.ptr.val]
def power (u : Job) := probe (Element u.s u.w u.ell) (origin u.a) u.t u.ptr (NativeDfsProbe.node u.toData.f (degree u.s) u.w u.ell u.i)
def sizeT : Term 7 := NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1))
def result : Term 7 := let e := (Term.var 2).plus (.constant 1)
  ((NativeJetBinaryPower.zeroT (.var 0) (.var 1) e (.constant 0)).plus ((Term.constant 2).times sizeT)).plus (.constant 1)

theorem omitted (u : Job) : u.ptr.val=2^u.a+u.col.val-u.row.val := by
  have hr := u.row.isLt;have hc := u.col.isLt
  simp only [ptr,ZMod.val_natCast,pow_succ]
  exact Nat.mod_eq_of_lt (by omega)

theorem header (j : Fin 7) : N file (fun u => u.dims j) := by
  have c := (copy file).computes
  have d (i : Fin 4) : N file (fun u => u.toData.v i) := c.first.then_ ((fixed i).computes.reindex Job.toData)
  have a_ (i : Fin 4) : N file (fun u => u.info i) := c.second.then_ (tuple_field info i).computes
  fin_cases j
  · exact d 1
  · exact d 2
  · exact c.first.then_ (field_n.computes.reindex Job.toData)
  · exact (mul (a_ 0) (const _ 2)).congr (fun u => congrArg tally (pow_succ (2:ℕ) u.a).symm)
  · apply (a_ 0).congr;intro u
    apply congrArg tally;change 2^u.a=(origin u.a).val
    simp only [origin,ZMod.val_natCast,pow_succ]
    exact (Nat.mod_eq_of_lt (by have h:=Nat.two_pow_pos u.a;omega)).symm
  · exact a_ 1
  · exact (minus (plus (a_ 0) (a_ 3)) (a_ 2)).congr (fun u => congrArg tally u.omitted.symm)

theorem ordinary : Prints file (fun u => RingFiles.block u.s u.w u.ell u.power) := by
  let bytes_ := fun u : Job => NativeJetBinaryPower.sourceFile u.ell
    (PermissionJetRingRegisters.array u.toData.f u.toData.hm u.toData.deg u.toData.node) u.toData.coeffs []
  have arg : Prints file bytes_ := by
    apply ((copy file).first.then_ (payload.reindex Job.toData)).congr
    intro u
    change PermissionJetInverseSource.file u.ell
      (PermissionJetRingRegisters.array u.toData.f u.toData.hm u.toData.deg
        ((NativeWordJet.equiv (AdjoinRoot u.toData.f) u.w u.ell) ((NativeWordJet.equiv (AdjoinRoot u.toData.f) u.w u.ell).symm u.toData.node)))
      u.toData.coeffs = _
    rw [RingEquiv.apply_symm_apply];rfl
  have ask := Files.frame file (by decide : 7≤252) dims bytes_ (fun i=>NativeValueOracle.Capped.totalize (header i)) arg
  obtain ⟨D,o,f,A,e,clock,go⟩ := PermissionExposedSliceFile.ordinary machineFamily (by decide : 7≤252) result sizeT
  apply ask.raw clock
  intro u
  rw [go]
  have m := source_output u.toData.f u.toData.hm u.toData.deg (origin u.a) u.t u.ptr u.toData.node
  have law := NativeJetArrayFile.represented u.toData.f u.toData.hm u.toData.deg _ _ _ m
  have end_ : result.eval u.dims=resultBase u.w u.ell u.toData.n := by
    simp only [result,sizeT,NativeJetBinaryPower.zeroT,NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,
      NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval]
    rfl
  have width : sizeT.eval u.dims = NativeJetStore.size u.w u.ell (u.toData.n+1) := by
    simp only [sizeT,NativeJetStore.sizeT,Term.times_value];rfl
  rw [end_,width]
  apply law.trans
  have point_ : u.toData.node = NativeDfsProbe.node u.toData.f (degree u.s) u.w u.ell u.i :=
    congrArg (fun z => NativeDfsProbe.node u.toData.f z u.w u.ell u.i) (dim u.s).symm
  rw [point_]
  change PermissionCoordinateInput.xBlock _ _ _ _=PermissionCoordinateInput.xBlock _ _ _ _
  exact congrArg (fun e => PermissionCoordinateInput.xBlock u.w u.ell e
    (PermissionJetRingRegisters.array u.toData.f u.toData.hm u.toData.deg u.power)) (dim u.s).symm

end Job
end Paper7.DensePacketRing.Kernel
#print axioms Paper7.DensePacketRing.Kernel.Job.ordinary
