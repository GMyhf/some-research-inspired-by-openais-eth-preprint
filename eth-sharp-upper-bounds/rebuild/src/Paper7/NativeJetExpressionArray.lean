import Paper7.NativeJetExpressionStore

namespace Paper7.NativeJetExpression
open PermissionWordExpression NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def index (base w ell e:Term k) (j:ℕ):Term k:=base.plus ((Term.constant j).times (NativeJetStore.sizeT w ell e))
def array (expr:ℕ→E I) (w ell e t:Term k) (key:I→Term k) (base:Term k):ℕ→Family k
  | 0=>.empty
  | j+1=>.seq (array expr w ell e t key base j) (stored (expr j) w ell e t key (index base w ell e j))
theorem index_value (base w ell e:Term k) (j:ℕ) (v:Fin k→ℕ):
    (index base w ell e j).eval v=base.eval v+j*NativeJetStore.size (w.eval v) (ell.eval v) (e.eval v):=by
  simp only [index,Term.plus,Term.eval,Bin.eval,Term.times_value,size_value]

theorem array_value (expr:ℕ→E I) (w ell e t:Term k) (key:I→Term k) (base:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (values:I→AlgebraWord f (w.eval v) (ell.eval v))
    (fit:∀i,(key i).eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤base.eval v)
    (tablefit:t.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤base.eval v)
    (data_:∀i,rep f hm degree m ((key i).eval v) (values i))
    (tc:tableHolds m (n+1) (t.eval v) (table (n:=n) f (w.eval v))) (N:ℕ):
    let result:=rows 0 m ((array expr w ell e t key base N).rows v)
    (∀j:ℕ,j < base.eval v → result j=m j) ∧
      ∀j < N,rep f hm degree result ((index base w ell e j).eval v) ((expr j).eval values):=by
  induction N with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ N ih=>
    let mid:=rows 0 m ((array expr w ell e t key base N).rows v)
    have lo:base.eval v≤(index base w ell e N).eval v:=by rw [index_value];omega
    have step:=stored_value (expr N) w ell e t key (index base w ell e N) v f hm degree ed mid values
      (fun i=>(fit i).trans lo) (tablefit.trans lo)
      (fun i=>unchanged f hm degree _ ih.1 (fit i) (data_ i)) (table_keep _ m mid ih.1 tablefit tc)
    simp only [array,Family.rows,rows_append]
    refine ⟨fun j hj=>(step.1 j (hj.trans_le lo)).trans (ih.1 j hj),?_⟩
    intro j hj
    by_cases eq:j=N
    · subst j;exact step.2
    · have lt:j < N:=by omega
      have bound:(index base w ell e j).eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤
          (index base w ell e N).eval v:=by
        rw [index_value,index_value,ed]
        have order:=Nat.mul_le_mul_right (NativeJetStore.size (w.eval v) (ell.eval v) (n+1)) lt
        rw [Nat.succ_mul] at order
        omega
      exact unchanged f hm degree _ step.1 bound (ih.2 j lt)

end Paper7.NativeJetExpression
#print axioms Paper7.NativeJetExpression.array_value
