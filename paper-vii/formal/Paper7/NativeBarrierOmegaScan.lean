import Paper7.NativeBarrierOmegaArray

namespace Paper7.NativeBarrierOmega
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open NativeBarrierCarry (position)
open scoped Polynomial
set_option maxHeartbeats 800000

def body (w ell e tableAt kernelAt bits unit count dest:Term k):Family (k+1):=
  quad w.up ell.up e.up tableAt.up kernelAt.up bits.up unit.up count.up (.var (Fin.last k)) dest.up
def sequence (w ell e tableAt kernelAt bits unit count dest:Term k) (v:Fin k→ℕ) (N:ℕ):List Row:=
  (List.range N).flatMap (fun i=>(body w ell e tableAt kernelAt bits unit count dest).rows (extend v i))
def family (w ell e tableAt kernelAt bits unit count dest:Term k):Family k:=
  .each count (body w ell e tableAt kernelAt bits unit count dest)

theorem generated (w ell e tableAt kernelAt bits unit count dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (K:Bool×Bool→AlgebraWord f (w.eval v) (ell.eval v)) (b:Bool→ℕ→Bool)
    (kernelFit:kernelAt.eval v+4*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤dest.eval v)
    (bitsFit:bits.eval v+2*count.eval v*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤dest.eval v)
    (unitFit:unit.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤dest.eval v)
    (tableFit:tableAt.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤dest.eval v)
    (kernels:∀j:Bool×Bool,rep f hm degree m (kernelAt.eval v+position j*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)) (K j))
    (flags:∀i < count.eval v,∀side,rep f hm degree m
      (bits.eval v+(i+(if side then count.eval v else 0))*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
      (if b side i then (1:AlgebraWord f (w.eval v) (ell.eval v)) else 0))
    (one:rep f hm degree m (unit.eval v) (1:AlgebraWord f (w.eval v) (ell.eval v)))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v))) (N:ℕ) (within:N≤count.eval v):
    let out:=rows 0 m (sequence w ell e tableAt kernelAt bits unit count dest v N)
    (∀j:ℕ,j < dest.eval v → out j=m j) ∧
      ∀i < N,∀j:Bool×Bool,rep f hm degree out
        (dest.eval v+(4*i+position j)*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
        (formula K (b false i) j.1*formula K (b true i) j.2):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (n+1)
  have pos (j:Bool×Bool):position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  induction N with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ N ih=>
    have prev:=ih (by omega)
    let mid:=rows 0 m (sequence w ell e tableAt kernelAt bits unit count dest v N)
    have Kdata:∀j:Bool×Bool,rep f hm degree mid (kernelAt.eval v+position j*S) (K j):=by
      intro j
      have hj:=pos j
      exact unchanged f hm degree _ prev.1
        (by change kernelAt.eval v+position j*S+S≤dest.eval v;change kernelAt.eval v+4*S≤dest.eval v at kernelFit;nlinarith)
        (kernels j)
    have Bdata:∀side,rep f hm degree mid (bits.eval v+(N+(if side then count.eval v else 0))*S)
        (if b side N then (1:AlgebraWord f (w.eval v) (ell.eval v)) else 0):=by
      intro side
      apply unchanged f hm degree _ prev.1 _ (flags N (by omega) side)
      change bits.eval v+(N+(if side then count.eval v else 0))*S+S≤dest.eval v
      change bits.eval v+2*count.eval v*S≤dest.eval v at bitsFit
      cases side <;>simp only [Bool.false_eq_true,if_false,if_true] <;>nlinarith
    have step:=quad_value w.up ell.up e.up tableAt.up kernelAt.up bits.up unit.up count.up
      (.var (Fin.last k)) dest.up (extend v N) f hm degree
    rw [Term.lifted w v N,Term.lifted ell v N] at step
    simp only [Term.lifted,Term.eval,extend,Fin.lastCases_last] at step
    have done_:=step ed mid K (fun side=>b side N) (by omega) kernelFit bitsFit unitFit tableFit Kdata Bdata
      (unchanged f hm degree 1 prev.1 unitFit one) (table_keep _ m mid prev.1 tableFit tc)
    have more:sequence w ell e tableAt kernelAt bits unit count dest v (N+1)=
        sequence w ell e tableAt kernelAt bits unit count dest v N++
        (body w ell e tableAt kernelAt bits unit count dest).rows (extend v N):=by
      simp only [sequence,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [more,rows_append]
    refine ⟨fun j hj=>(done_.1 j (by omega)).trans (prev.1 j hj),?_⟩
    intro i hi j
    by_cases eq:i=N
    · subst i;exact done_.2 j
    · have lt:i < N:=by omega
      have hj:=pos j
      exact unchanged f hm degree _ done_.1
        (by change dest.eval v+(4*i+position j)*S+S≤dest.eval v+4*N*S;nlinarith) (prev.2 i lt j)

end Paper7.NativeBarrierOmega
#print axioms Paper7.NativeBarrierOmega.generated
