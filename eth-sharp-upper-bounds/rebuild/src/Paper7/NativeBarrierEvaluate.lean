import Paper7.NativeBarrierWeights
import Paper7.NativeBarrierCarryProgram

namespace Paper7.NativeBarrierFrontend
open NativeBinary NativeCauchy NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open NativeBarrierCarry (position)
open scoped Polynomial
set_option maxHeartbeats 1000000

def evaluate (w ell e L t z tableAt unit flags count kernel bits data powerAt states:Term k):Family k:=
  .seq (prepare w ell e L t z tableAt unit flags count kernel bits data)
    (.seq (copyTemplate (NativeJetStore.sizeT w ell e) unit powerAt)
      (NativeBarrierCarry.program w ell e tableAt data powerAt states count))

theorem evaluated (w ell e L t z tableAt unit flags count kernel bits data powerAt states:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    {a:ℕ} (positive:0<a) (T:Word (a+1)) (power:L.eval v=2^a) (tv:t.eval v=T.val)
    (m:ℤ→Bool) (ζ:AlgebraWord f (w.eval v) (ell.eval v))
    (dataFit:z.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤kernel.eval v)
    (tableFit:tableAt.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤kernel.eval v)
    (unitFit:unit.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤kernel.eval v)
    (flagsFit:flags.eval v+2*count.eval v≤kernel.eval v)
    (kernelFit:kernel.eval v+4*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤bits.eval v)
    (bitsFit:bits.eval v+2*count.eval v*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤data.eval v)
    (weightsFit:data.eval v+4*count.eval v*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤powerAt.eval v)
    (powerFit:powerAt.eval v+(count.eval v+2)*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤states.eval v)
    (arg:rep f hm degree m (z.eval v) ζ)
    (one:rep f hm degree m (unit.eval v) (1:AlgebraWord f (w.eval v) (ell.eval v)))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v))):
    let out:=rows 0 m ((evaluate w ell e L t z tableAt unit flags count kernel bits data powerAt states).rows v)
    (∀j:ℕ,j < kernel.eval v → out j=m j) ∧
      rep f hm degree out
        (states.eval v+4*(count.eval v+1)*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
        (NativeBarrierCarry.output (2^(count.eval v+1))
          (NativeBarrierCarry.run (count.eval v) (fun i=>weights T ζ (flags.eval v) (count.eval v) m i.val))):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (n+1)
  let mid:=rows 0 m ((prepare w ell e L t z tableAt unit flags count kernel bits data).rows v)
  let copied:=rows 0 mid (copyRows S (unit.eval v) (powerAt.eval v))
  have prior:=fed w ell e L t z tableAt unit flags count kernel bits data v f hm degree ed
    positive T power tv m ζ dataFit tableFit unitFit flagsFit kernelFit bitsFit arg one tc
  have kp:kernel.eval v≤powerAt.eval v:=by
    have k:kernel.eval v≤bits.eval v:=by omega
    have b:bits.eval v≤data.eval v:=by omega
    have d:data.eval v≤powerAt.eval v:=by omega
    exact k.trans (b.trans d)
  have low:∀j:ℕ,j < powerAt.eval v → copied j=mid j:=
    fun j hj=>copy_other S (unit.eval v) (powerAt.eval v) j mid (.inl hj)
  have copied_one:rep f hm degree copied (powerAt.eval v) (1:AlgebraWord f (w.eval v) (ell.eval v)):=
    NativeJetStore.copied f hm degree mid (unit.eval v) (powerAt.eval v) 1
      (Or.inl (unitFit.trans kp)) (unchanged f hm degree 1 prior.1 unitFit one)
  have allWeights:∀i < count.eval v,∀j:Bool×Bool,rep f hm degree copied (data.eval v+(4*i+position j)*S)
      (weights T ζ (flags.eval v) (count.eval v) m i j):=by
    intro i hi j
    have pos:position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
    exact unchanged f hm degree _ low
      (by change data.eval v+(4*i+position j)*S+S≤powerAt.eval v;change data.eval v+4*count.eval v*S≤powerAt.eval v at weightsFit;nlinarith)
      (prior.2 i hi j)
  have tmid:tableHolds mid (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v)):=
    table_keep _ m mid prior.1 tableFit tc
  have result:=NativeBarrierCarry.executed w ell e tableAt data powerAt states count v f hm degree ed copied
    (weights T ζ (flags.eval v) (count.eval v) m) (tableFit.trans kp) weightsFit powerFit copied_one allWeights
    (table_keep _ mid copied low (tableFit.trans kp) tmid)
  dsimp only
  simp only [evaluate,Family.rows,rows_append,copy_template,NativeJetExpression.size_value,ed]
  exact ⟨fun j hj=>(result.1 j (hj.trans_le kp)).trans ((low j (hj.trans_le kp)).trans (prior.1 j hj)),result.2⟩

end Paper7.NativeBarrierFrontend
#print axioms Paper7.NativeBarrierFrontend.evaluated
