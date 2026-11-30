import Paper7.NativeBarrierCarryLoop

namespace Paper7.NativeBarrierCarry
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial Matrix
set_option maxHeartbeats 800000

theorem steps (width ell e tableAt data powerAt states:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (cap:ℕ) (weight:ℕ→Bool×Bool→AlgebraWord f (width.eval v) (ell.eval v))
    (tablefit:tableAt.eval v+width.eval v*((n+1)*(n+1)*(n+1))≤states.eval v)
    (datafit:data.eval v+4*cap*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤states.eval v)
    (powerfit:powerAt.eval v+cap*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤states.eval v)
    (seed:∀j,rep f hm degree m
      (states.eval v+position j*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)) (initial (R:=AlgebraWord f (width.eval v) (ell.eval v)) j))
    (weights:∀i < cap,∀j,rep f hm degree m
      (data.eval v+(4*i+position j)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)) (weight i j))
    (power:∀i < cap,rep f hm degree m (powerAt.eval v+i*NativeJetStore.size (width.eval v) (ell.eval v) (n+1))
      ((2:AlgebraWord f (width.eval v) (ell.eval v))^i))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (width.eval v))) (N:ℕ) (within:N≤cap):
    let result:=rows 0 m (sequence width ell e tableAt data powerAt states v N)
    (∀j:ℕ,j < states.eval v → result j=m j) ∧
      ∀j,rep f hm degree result
        (states.eval v+(4*N+position j)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1))
        (forward weight N j):=by
  let S:=NativeJetStore.size (width.eval v) (ell.eval v) (n+1)
  induction N with
  | zero=>
    simp only [sequence,List.range_zero,List.flatMap_nil,rows,Nat.mul_zero,Nat.zero_add,forward]
    exact ⟨fun _ _=>trivial,seed⟩
  | succ i ih=>
    have previous:=ih (by omega)
    let mid:=rows 0 m (sequence width ell e tableAt data powerAt states v i)
    have data_i:data.eval v+4*(i+1)*S≤states.eval v:=by
      change data.eval v+4*cap*S≤states.eval v at datafit
      nlinarith
    have power_i:powerAt.eval v+(i+1)*S≤states.eval v:=by
      change powerAt.eval v+cap*S≤states.eval v at powerfit
      nlinarith
    have ws:∀j,rep f hm degree mid (data.eval v+(4*i+position j)*S) (weight i j):=by
      intro j
      have pos:position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
      exact unchanged f hm degree _ previous.1 (by change data.eval v+(4*i+position j)*S+S≤states.eval v;nlinarith) (weights i (by omega) j)
    have ps:rep f hm degree mid (powerAt.eval v+i*S) ((2:AlgebraWord f (width.eval v) (ell.eval v))^i):=
      unchanged f hm degree _ previous.1 (by change powerAt.eval v+i*S+S≤states.eval v;nlinarith) (power i (by omega))
    have step:=one width ell e tableAt data powerAt states v f hm degree ed mid (forward weight i) (weight i) i
      tablefit data_i power_i previous.2 ws ps (table_keep _ m mid previous.1 tablefit tc)
    have more:sequence width ell e tableAt data powerAt states v (i+1)=
        sequence width ell e tableAt data powerAt states v i++
        (body width ell e tableAt data powerAt states).rows (extend v i):=by
      simp only [sequence,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [more,rows_append]
    exact ⟨fun j hj=>(step.1 j hj).trans (previous.1 j hj),step.2⟩

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.steps
