import Paper7.NativeBarrierCarryExpression
import Paper7.NativeJetExpressionStore

namespace Paper7.NativeBarrierCarry
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial Matrix
def coordinate (j:ℕ):Register:=(decide (j/2%2=1),decide (j%2=1))
def position (j:Register):ℕ:=2*j.1.toNat+j.2.toNat
def offset (d width ell e:Term k) (j:ℕ):Term k:=
  d.plus ((Term.constant j).times (NativeJetStore.sizeT width ell e))
def array (width ell e tableAt:Term k) (key:Cell→Term k) (d:Term k):ℕ→Family k
  | 0=>.empty
  | j+1=>.seq (array width ell e tableAt key d j)
    (NativeJetExpression.stored (expression (coordinate j)) width ell e tableAt key (offset d width ell e j))

theorem offset_value (d width ell e:Term k) (j:ℕ) (v:Fin k→ℕ):
    (offset d width ell e j).eval v=d.eval v+j*NativeJetStore.size (width.eval v) (ell.eval v) (e.eval v):=by
  simp only [offset,Term.plus,Term.eval,Bin.eval,Term.times_value,NativeJetExpression.size_value]

theorem array_value (width ell e tableAt:Term k) (key:Cell→Term k) (d:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (power:AlgebraWord f (width.eval v) (ell.eval v))
    (weight:Bool×Bool→AlgebraWord f (width.eval v) (ell.eval v))
    (state:State (AlgebraWord f (width.eval v) (ell.eval v)))
    (fit:∀i,(key i).eval v+NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤d.eval v)
    (tablefit:tableAt.eval v+width.eval v*((n+1)*(n+1)*(n+1))≤d.eval v)
    (data_:∀i,rep f hm degree m ((key i).eval v) (inputs power weight state i))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (width.eval v))) (N:ℕ):
    let result:=rows 0 m ((array width ell e tableAt key d N).rows v)
    (∀j:ℕ,j < d.eval v → result j=m j) ∧
      ∀j < N,rep f hm degree result ((offset d width ell e j).eval v)
        ((matrix power weight *ᵥ state) (coordinate j)):=by
  induction N with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ N ih=>
    let mid:=rows 0 m ((array width ell e tableAt key d N).rows v)
    have lo:d.eval v≤(offset d width ell e N).eval v:=by rw [offset_value];omega
    have step:=NativeJetExpression.stored_value (expression (coordinate N)) width ell e tableAt key
      (offset d width ell e N) v f hm degree ed mid (inputs power weight state)
      (fun i=>(fit i).trans lo) (tablefit.trans lo)
      (fun i=>unchanged f hm degree _ ih.1 (fit i) (data_ i))
      (table_keep _ m mid ih.1 tablefit tc)
    rw [expression_value] at step
    simp only [array,Family.rows,rows_append]
    refine ⟨fun j hj=>(step.1 j (hj.trans_le lo)).trans (ih.1 j hj),?_⟩
    intro j hj
    by_cases eq:j=N
    · subst j;exact step.2
    · have lt:j < N:=by omega
      have bound:(offset d width ell e j).eval v+
          NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤(offset d width ell e N).eval v:=by
        rw [offset_value,offset_value,ed]
        have order:=Nat.mul_le_mul_right (NativeJetStore.size (width.eval v) (ell.eval v) (n+1)) lt
        rw [Nat.succ_mul] at order
        omega
      exact unchanged f hm degree _ step.1 bound (ih.2 j lt)

theorem four (width ell e tableAt:Term k) (key:Cell→Term k) (d:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (power:AlgebraWord f (width.eval v) (ell.eval v))
    (weight:Bool×Bool→AlgebraWord f (width.eval v) (ell.eval v))
    (state:State (AlgebraWord f (width.eval v) (ell.eval v)))
    (fit:∀i,(key i).eval v+NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤d.eval v)
    (tablefit:tableAt.eval v+width.eval v*((n+1)*(n+1)*(n+1))≤d.eval v)
    (data_:∀i,rep f hm degree m ((key i).eval v) (inputs power weight state i))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (width.eval v))) (j:Register):
    let result:=rows 0 m ((array width ell e tableAt key d 4).rows v)
    rep f hm degree result ((offset d width ell e (position j)).eval v) ((matrix power weight *ᵥ state) j):=by
  have bound:position j < 4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  have same:coordinate (position j)=j:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  have h:=(array_value width ell e tableAt key d v f hm degree ed m power weight state fit tablefit data_ tc 4).2
    (position j) bound
  simpa only [same] using h

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.four
