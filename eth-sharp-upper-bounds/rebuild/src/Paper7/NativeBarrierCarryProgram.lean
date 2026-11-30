import Paper7.NativeBarrierCarryFinish
import Paper7.NativeBarrierCarrySeed
import Paper7.NativeBarrierPowerArray

namespace Paper7.NativeBarrierCarry
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial
set_option maxHeartbeats 1000000

def program (width ell e tableAt data powerAt states count:Term k):Family k:=
  .seq (NativeBarrierPower.family width ell e powerAt (count.plus (.constant 1)))
    (.seq (seedCode width ell e powerAt states)
      (.seq (loop width ell e tableAt data powerAt states count)
        (finish width ell e tableAt states powerAt count)))

theorem executed (width ell e tableAt data powerAt states count:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (weight:ℕ→Bool×Bool→AlgebraWord f (width.eval v) (ell.eval v))
    (tablefit:tableAt.eval v+width.eval v*((n+1)*(n+1)*(n+1))≤powerAt.eval v)
    (datafit:data.eval v+4*count.eval v*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤powerAt.eval v)
    (powerfit:powerAt.eval v+(count.eval v+2)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤states.eval v)
    (unit:rep f hm degree m (powerAt.eval v) (1:AlgebraWord f (width.eval v) (ell.eval v)))
    (weights:∀i < count.eval v,∀j,rep f hm degree m
      (data.eval v+(4*i+position j)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)) (weight i j))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (width.eval v))):
    let result:=rows 0 m ((program width ell e tableAt data powerAt states count).rows v)
    (∀j:ℕ,j < powerAt.eval v → result j=m j) ∧
      rep f hm degree result
        (states.eval v+4*(count.eval v+1)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1))
        (output (2^(count.eval v+1)) (run (count.eval v) (fun i=>weight i.val))):=by
  let W:=width.eval v;let E:=n+1;let S:=NativeJetStore.size W (ell.eval v) E
  let N:=count.eval v
  let p:=powerAt.eval v;let a:=states.eval v
  let mP:=rows 0 m (NativeBarrierPower.file W (ell.eval v) E p (N+1))
  let mS:=rows 0 mP (seedRows W (ell.eval v) E p a)
  let mL:=rows 0 mS (sequence width ell e tableAt data powerAt states v N)
  have pa:p≤a:=by change p+(N+2)*S≤a at powerfit;omega
  have pow:=NativeBarrierPower.generated f hm degree W (ell.eval v) p m unit (N+1)
  have pow_at:∀i≤N+1,rep f hm degree mP (p+i*S) ((2:AlgebraWord f W (ell.eval v))^i):=pow.2
  have one:rep f hm degree mP p (1:AlgebraWord f W (ell.eval v)):=by
    simpa only [Nat.zero_mul,Nat.add_zero,pow_zero] using pow_at 0 (by omega)
  have first:=seeded f hm degree W (ell.eval v) p a mP
    (by change p+S≤a;change p+(N+2)*S≤a at powerfit;nlinarith) one
  have past:∀j:ℕ,j < p → mS j=m j:=fun j hj=>(first.1 j (hj.trans_le pa)).trans (pow.1 j hj)
  have powers:∀i≤N+1,rep f hm degree mS (p+i*S) ((2:AlgebraWord f W (ell.eval v))^i):=by
    intro i hi
    exact unchanged f hm degree _ first.1
      (by change p+i*S+S≤a;change p+(N+2)*S≤a at powerfit;nlinarith) (pow_at i hi)
  have data_:∀i < N,∀j,rep f hm degree mS (data.eval v+(4*i+position j)*S) (weight i j):=by
    intro i hi j
    have pos:position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
    exact unchanged f hm degree _ past
      (by change data.eval v+(4*i+position j)*S+S≤p;change data.eval v+4*N*S≤p at datafit;nlinarith)
      (weights i hi j)
  have tS:tableHolds mS E (tableAt.eval v) (table (n:=n) f W):=
    table_keep _ m mS past tablefit tc
  have stages:=steps width ell e tableAt data powerAt states v f hm degree ed mS N weight
    (tablefit.trans pa) (datafit.trans pa)
    (by change p+N*S≤a;change p+(N+2)*S≤a at powerfit;nlinarith) first.2 data_
    (fun i hi=>powers i (by omega)) tS N le_rfl
  have lastPower:rep f hm degree mL (p+(N+1)*S) ((2:AlgebraWord f W (ell.eval v))^(N+1)):=
    unchanged f hm degree _ stages.1
      (by change p+(N+1)*S+S≤a;change p+(N+2)*S≤a at powerfit;nlinarith) (powers (N+1) le_rfl)
  have done_:=finished width ell e tableAt states powerAt count v f hm degree ed mL (forward weight N)
    (tablefit.trans pa) powerfit stages.2 lastPower
    (table_keep _ mS mL stages.1 (tablefit.trans pa) tS)
  dsimp only
  simp only [program,Family.rows,rows_append,NativeBarrierPower.printed,seed_printed,ed,
    Term.plus,Term.eval,Bin.eval]
  change (∀j:ℕ,j < p → (rows 0 mL ((finish width ell e tableAt states powerAt count).rows v)) j=m j) ∧ _
  refine ⟨fun j hj=>(done_.1 j (hj.trans_le pa)).trans ((stages.1 j (hj.trans_le pa)).trans (past j hj)),?_⟩
  rw [forward_run] at done_
  exact done_.2

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.executed
