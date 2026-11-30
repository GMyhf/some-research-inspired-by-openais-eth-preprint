import Paper7.NativeBarrierKernel
import Paper7.NativeJetExpressionArray
import Paper7.NativeBarrierCarryArray

namespace Paper7.NativeBarrierKernel
open NativeBinary NativeCauchy NativePackets WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open NativeBarrierCarry (coordinate position)
open scoped Polynomial

def array (w ell e L t z tableAt base:Term k):ℕ→Family k
  | 0=>.empty
  | j+1=>.seq (array w ell e L t z tableAt base j)
    (single w ell e L t z tableAt (NativeJetExpression.index base w ell e j) (coordinate j))

theorem array_value (w ell e L t z tableAt base:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    {a:ℕ} (positive:0<a) (T:Word (a+1)) (power:L.eval v=2^a) (tv:t.eval v=T.val)
    (m:ℤ→Bool) (ζ:AlgebraWord f (w.eval v) (ell.eval v))
    (dataFit:z.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤base.eval v)
    (tableFit:tableAt.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤base.eval v)
    (arg:rep f hm degree m (z.eval v) ζ)
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v))) (N:ℕ):
    let out:=rows 0 m ((array w ell e L t z tableAt base N).rows v)
    (∀j:ℕ,j < base.eval v → out j=m j) ∧
      ∀j < N,rep f hm degree out ((NativeJetExpression.index base w ell e j).eval v)
        (coefficient T ζ (coordinate j)):=by
  induction N with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ N ih=>
    let mid:=rows 0 m ((array w ell e L t z tableAt base N).rows v)
    have lo:base.eval v≤(NativeJetExpression.index base w ell e N).eval v:=by rw [NativeJetExpression.index_value];omega
    have step:=single_value w ell e L t z tableAt (NativeJetExpression.index base w ell e N) v f hm degree ed
      positive T power tv mid ζ (coordinate N) (dataFit.trans lo) (tableFit.trans lo)
      (unchanged f hm degree ζ ih.1 dataFit arg) (table_keep _ m mid ih.1 tableFit tc)
    simp only [array,Family.rows,rows_append]
    refine ⟨fun j hj=>(step.1 j (hj.trans_le lo)).trans (ih.1 j hj),?_⟩
    intro j hj
    by_cases eq:j=N
    · subst j;exact step.2
    · have lt:j < N:=by omega
      have bound:(NativeJetExpression.index base w ell e j).eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤
          (NativeJetExpression.index base w ell e N).eval v:=by
        rw [NativeJetExpression.index_value,NativeJetExpression.index_value,ed]
        have order:=Nat.mul_le_mul_right (NativeJetStore.size (w.eval v) (ell.eval v) (n+1)) lt
        rw [Nat.succ_mul] at order
        omega
      exact unchanged f hm degree _ step.1 bound (ih.2 j lt)

theorem four (w ell e L t z tableAt base:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    {a:ℕ} (positive:0<a) (T:Word (a+1)) (power:L.eval v=2^a) (tv:t.eval v=T.val)
    (m:ℤ→Bool) (ζ:AlgebraWord f (w.eval v) (ell.eval v))
    (dataFit:z.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤base.eval v)
    (tableFit:tableAt.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤base.eval v)
    (arg:rep f hm degree m (z.eval v) ζ)
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v))):
    let out:=rows 0 m ((array w ell e L t z tableAt base 4).rows v)
    (∀j:ℕ,j < base.eval v → out j=m j) ∧
      ∀j:Bool×Bool,rep f hm degree out (base.eval v+position j*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
        (coefficient T ζ j):=by
  have given:=array_value w ell e L t z tableAt base v f hm degree ed positive T power tv m ζ dataFit tableFit arg tc 4
  refine ⟨given.1,?_⟩
  intro j
  have small:position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  have same:coordinate (position j)=j:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  simpa only [NativeJetExpression.index_value,ed,same] using given.2 (position j) small

end Paper7.NativeBarrierKernel
#print axioms Paper7.NativeBarrierKernel.four
