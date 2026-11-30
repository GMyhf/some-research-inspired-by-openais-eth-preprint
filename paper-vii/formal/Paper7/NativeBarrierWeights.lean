import Paper7.NativeBarrierFrontend
import Paper7.NativeBarrierOmegaScan

namespace Paper7.NativeBarrierFrontend
open NativeBinary NativeCauchy NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open NativeBarrierCarry (position)
open scoped Polynomial
set_option maxHeartbeats 800000

def sourceBits (flags count:ℕ) (m:ℤ→Bool) (side:Bool) (i:ℕ):Bool:=m (flags+(i+(if side then count else 0)):ℕ)
noncomputable def weights {R:Type} [CommRing R] {a:ℕ} (t:Word (a+1)) (ζ:R)
    (flags count:ℕ) (m:ℤ→Bool) (i:ℕ) (xy:Bool×Bool):R:=
  NativeBarrierOmega.formula (NativeBarrierKernel.coefficient t ζ) (sourceBits flags count m false i) xy.1*
    NativeBarrierOmega.formula (NativeBarrierKernel.coefficient t ζ) (sourceBits flags count m true i) xy.2

def prepare (w ell e L t z tableAt unit flags count kernel bits data:Term k):Family k:=
  .seq (first w ell e L t z tableAt unit flags count kernel bits)
    (NativeBarrierOmega.family w ell e tableAt kernel bits unit count data)

theorem fed (w ell e L t z tableAt unit flags count kernel bits data:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    {a:ℕ} (positive:0<a) (T:Word (a+1)) (power:L.eval v=2^a) (tv:t.eval v=T.val)
    (m:ℤ→Bool) (ζ:AlgebraWord f (w.eval v) (ell.eval v))
    (dataFit:z.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤kernel.eval v)
    (tableFit:tableAt.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤kernel.eval v)
    (unitFit:unit.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤kernel.eval v)
    (flagsFit:flags.eval v+2*count.eval v≤kernel.eval v)
    (kernelFit:kernel.eval v+4*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤bits.eval v)
    (bitsFit:bits.eval v+2*count.eval v*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤data.eval v)
    (arg:rep f hm degree m (z.eval v) ζ)
    (one:rep f hm degree m (unit.eval v) (1:AlgebraWord f (w.eval v) (ell.eval v)))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v))):
    let out:=rows 0 m ((prepare w ell e L t z tableAt unit flags count kernel bits data).rows v)
    (∀j:ℕ,j < kernel.eval v → out j=m j) ∧
      ∀i < count.eval v,∀j:Bool×Bool,rep f hm degree out
        (data.eval v+(4*i+position j)*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
        (weights T ζ (flags.eval v) (count.eval v) m i j):=by
  let mid:=rows 0 m ((first w ell e L t z tableAt unit flags count kernel bits).rows v)
  have prior:=initialized w ell e L t z tableAt unit flags count kernel bits v f hm degree ed
    positive T power tv m ζ dataFit tableFit unitFit flagsFit kernelFit arg one tc
  have bd:bits.eval v≤data.eval v:=by omega
  have kd:kernel.eval v≤data.eval v:=(by omega : kernel.eval v≤bits.eval v).trans bd
  have bitData:∀i < count.eval v,∀side,rep f hm degree mid
      (bits.eval v+(i+(if side then count.eval v else 0))*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
      (if sourceBits (flags.eval v) (count.eval v) m side i then (1:AlgebraWord f (w.eval v) (ell.eval v)) else 0):=by
    intro i hi side
    exact prior.2.2 (i+(if side then count.eval v else 0)) (by cases side <;>simp only [Bool.false_eq_true,if_false,if_true] <;>omega)
  have result:=NativeBarrierOmega.generated w ell e tableAt kernel bits unit count data v f hm degree ed mid
    (NativeBarrierKernel.coefficient T ζ) (sourceBits (flags.eval v) (count.eval v) m)
    (kernelFit.trans bd) bitsFit (unitFit.trans kd) (tableFit.trans kd) prior.2.1 bitData
    (unchanged f hm degree 1 prior.1 unitFit one) (table_keep _ m mid prior.1 tableFit tc) (count.eval v) le_rfl
  dsimp only
  rw [show (prepare w ell e L t z tableAt unit flags count kernel bits data).rows v=
    (first w ell e L t z tableAt unit flags count kernel bits).rows v++
      (NativeBarrierOmega.family w ell e tableAt kernel bits unit count data).rows v from rfl,rows_append]
  exact ⟨fun j hj=>(result.1 j (hj.trans_le kd)).trans (prior.1 j hj),result.2⟩

end Paper7.NativeBarrierFrontend
#print axioms Paper7.NativeBarrierFrontend.fed
