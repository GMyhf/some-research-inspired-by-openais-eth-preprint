import Paper7.NativeBarrierKernelArray
import Paper7.NativeJetBits

namespace Paper7.NativeBarrierFrontend
open NativeBinary NativeCauchy NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open NativeBarrierCarry (position)
open scoped Polynomial
set_option maxHeartbeats 800000

def first (w ell e L t z tableAt unit flags count kernel bits:Term k):Family k:=
  .seq (NativeBarrierKernel.array w ell e L t z tableAt kernel 4)
    (NativeJetBits.family w ell e flags unit bits ((Term.constant 2).times count))

theorem initialized (w ell e L t z tableAt unit flags count kernel bits:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    {a:ℕ} (positive:0<a) (T:Word (a+1)) (power:L.eval v=2^a) (tv:t.eval v=T.val)
    (m:ℤ→Bool) (ζ:AlgebraWord f (w.eval v) (ell.eval v))
    (dataFit:z.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤kernel.eval v)
    (tableFit:tableAt.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤kernel.eval v)
    (unitFit:unit.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤kernel.eval v)
    (flagsFit:flags.eval v+2*count.eval v≤kernel.eval v)
    (kernelFit:kernel.eval v+4*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤bits.eval v)
    (arg:rep f hm degree m (z.eval v) ζ)
    (one:rep f hm degree m (unit.eval v) (1:AlgebraWord f (w.eval v) (ell.eval v)))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v))):
    let out:=rows 0 m ((first w ell e L t z tableAt unit flags count kernel bits).rows v)
    (∀j:ℕ,j < kernel.eval v → out j=m j) ∧
      (∀j:Bool×Bool,rep f hm degree out (kernel.eval v+position j*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
        (NativeBarrierKernel.coefficient T ζ j)) ∧
      ∀i < 2*count.eval v,rep f hm degree out (bits.eval v+i*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
        (if m (flags.eval v+i:ℕ) then (1:AlgebraWord f (w.eval v) (ell.eval v)) else 0):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (n+1)
  let mK:=rows 0 m ((NativeBarrierKernel.array w ell e L t z tableAt kernel 4).rows v)
  have kb:kernel.eval v≤bits.eval v:=by change kernel.eval v+4*S≤bits.eval v at kernelFit;omega
  have ks:=NativeBarrierKernel.four w ell e L t z tableAt kernel v f hm degree ed positive T power tv m ζ dataFit tableFit arg tc
  have bs:=NativeJetBits.produced f hm degree (w.eval v) (ell.eval v) (flags.eval v) (unit.eval v) (bits.eval v)
    (2*count.eval v) mK (unitFit.trans kb) (flagsFit.trans kb) (unchanged f hm degree 1 ks.1 unitFit one)
    (2*count.eval v) le_rfl
  dsimp only
  simp only [first,Family.rows,rows_append,NativeJetBits.printed,Term.times_value,Term.eval,ed]
  refine ⟨fun j hj=>(bs.1 j (hj.trans_le kb)).trans (ks.1 j hj),?_,?_⟩
  · intro j
    have pos:position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
    exact unchanged f hm degree _ bs.1
      (by change kernel.eval v+position j*S+S≤bits.eval v;change kernel.eval v+4*S≤bits.eval v at kernelFit;nlinarith)
      (ks.2 j)
  · intro i hi
    have bit:mK (flags.eval v+i:ℕ)=m (flags.eval v+i:ℕ):=ks.1 _ (by omega)
    simpa only [bit] using bs.2 i hi

end Paper7.NativeBarrierFrontend
#print axioms Paper7.NativeBarrierFrontend.initialized
