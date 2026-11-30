import Paper7.NativeMersenneOperations
import Paper7.NativeCauchyProbe

/-! Acquire an original Cauchy kernel value or mode at the unit probe.
The kernel computes into its own charged work area and copies the
complete result into the designated live register. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary NativeCauchy NativeCauchyMachine PermissionJetRingRegisters PermissionJetProductCell Polynomial
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Polynomial

def loadOne (S:Slots k) (d:Reg):Family k:=copyTemplate S.size (.constant 0) (S.addr d)
def returning (S:Slots k) (F:Family k) (d:Reg):Family k:=.seq F (copyTemplate S.size S.above (S.addr d))
def sample (S:Slots k) (o:Term k) (d:Reg):Family k:=
  returning S (probeCode S.w S.ell S.e S.L S.center S.t o (.constant 0) S.table S.cap) d
def coefficient (S:Slots k) (o b:Term k) (d:Reg):Family k:=
  returning S (modeCode S.w S.ell S.e S.L S.center S.t o (.constant 2) b (.constant 0) S.table S.cap) d

theorem prepared_one (S:Slots k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (ed:S.e.eval v=n+1) (fit:Geometry (S.w.eval v) (S.ell.eval v) (n+1) (S.base.eval v) (S.table.eval v))
    {m:ℤ→Bool} {regs:Reg→Option (AlgebraWord f (S.w.eval v) (S.ell.eval v))}
    (old:View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v) m regs) (d:Reg):
    View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v)
      (rows 0 m ((loadOne S d).rows v)) (Function.update regs d (some 1)):=by
  let sz:=NativeJetStore.size (S.w.eval v) (S.ell.eval v) (n+1)
  have sv:S.size.eval v=sz:=by simp only [Slots.size,NativeJetStore.sizeT,Term.times_value,ed,sz,NativeJetStore.size]
  rw [loadOne,copy_template,sv,addr_value,ed]
  apply changed f hm deg d 1 fit old
  · intro j _ hj;exact copy_other _ _ _ j m hj
  · apply NativeJetStore.copied f hm deg _ _ _ _ _ old.one
    left;have f_:=fit.one;change 0+sz≤S.base.eval v+d.val*sz;omega

theorem returned (S:Slots k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (ed:S.e.eval v=n+1) (fit:Geometry (S.w.eval v) (S.ell.eval v) (n+1) (S.base.eval v) (S.table.eval v))
    {m:ℤ→Bool} {regs:Reg→Option (AlgebraWord f (S.w.eval v) (S.ell.eval v))}
    (old:View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v) m regs)
    (F:Family k) (d:Reg) (z:AlgebraWord f (S.w.eval v) (S.ell.eval v))
    (done_:
      (∀i:ℕ,i≤S.cap.eval v → rows 0 m (F.rows v) i=m i) ∧
      rep f hm deg (rows 0 m (F.rows v)) (S.cap.eval v+2*NativeJetStore.size (S.w.eval v) (S.ell.eval v) (n+1)+1) z):
    View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v)
      (rows 0 m ((returning S F d).rows v)) (Function.update regs d (some z)):=by
  let sz:=NativeJetStore.size (S.w.eval v) (S.ell.eval v) (n+1)
  have sv:S.size.eval v=sz:=by simp only [Slots.size,NativeJetStore.sizeT,Term.times_value,ed,sz,NativeJetStore.size]
  have ab:S.above.eval v=S.cap.eval v+2*sz+1:=by simp only [Slots.above,Term.plus,Term.times_value,Term.eval,Bin.eval,sv]
  have cv:S.cap.eval v=S.base.eval v+5*sz:=by rw [cap_value,ed]
  simp only [returning,Family.rows,rows_append,copy_template,sv,ab,addr_value,ed]
  apply changed f hm deg d z fit old
  · intro i hi outside;exact (copy_other _ _ _ i _ outside).trans (done_.1 i (cv ▸ hi))
  · apply NativeJetStore.copied f hm deg _ _ _ _ _ done_.2
    right;have fit_:=in_bank (S.base.eval v) sz d;rw [cv];change S.base.eval v+d.val*sz+sz≤S.base.eval v+5*sz+2*sz+1;omega

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.returned
