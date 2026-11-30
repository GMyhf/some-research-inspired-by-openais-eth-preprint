import Paper7.NativeFrequencyCall
import Paper7.NativeBooleanFold

/-! Scan every nonzero rectangular code, read its own original
exponent field, run the complete physical frequency checker, and
conjoin the actual resulting bits in the same memory. -/
namespace Paper7.NativeFrequencyBatch
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  PermissionExposedCompactRank

def candidateT:Term 8:=(Term.var 7).plus (.constant 1)
def expT:Term 8:=(Term.var 5).plus ((Term.var 4).times (.var 7))
def endT:Term 8:=(Term.var 6).plus (.constant 1)
def check:Family 8:=NativeFrequency.call (.var 0) candidateT (.var 2) (.var 3) (.var 4) expT endT
def inner:Family 8:=NativeBooleanFold.step check (NativeFrequency.resultT (.var 2) (.var 4) endT) (.var 6)
def family:Family 7:=.each (.var 1) inner

theorem value (s C N fields H exponents acc:ℕ) (m:ℤ→Bool) (values:ℕ→ℕ)
    (fieldfit:fields+(s+1)*N≤acc) (expfit:exponents+H*C≤acc)
    (bounds:∀j,j<C → values j<2^H)
    (inputs:∀j,j<C → view m (exponents+H*j) H=(BitStream.low H (values j) []).reverse):
    let v:Fin 7→ℕ:=![s,C,N,fields,H,exponents,acc]
    let out:=rows 0 m (family.rows v)
    (∀j:ℕ,j<acc → out j=m j) ∧
      out acc=(m acc && (List.range C).all (fun j=>decide (values j=rank
        (fun i=>decide (view m (fields+(s+1)*i) (s+1)=(BitStream.low (s+1) (j+1) []).reverse)) N))):=by
  let v:Fin 7→ℕ:=![s,C,N,fields,H,exponents,acc]
  let predicate:=fun j=>decide (values j=rank
    (fun i=>decide (view m (fields+(s+1)*i) (s+1)=(BitStream.low (s+1) (j+1) []).reverse)) N)
  have step_:∀j,j<C → ∀mem:ℤ→Bool,(∀i:ℕ,i<acc → mem i=m i) →
      (∀i:ℕ,i<acc → rows 0 mem (inner.rows (extend v j)) i=mem i) ∧
        rows 0 mem (inner.rows (extend v j)) acc=(mem acc && predicate j):=by
    intro j hj mem saved
    have expEnd:exponents+H*j+H≤acc:=by
      have le_:=Nat.mul_le_mul_left H (show j+1≤C by omega)
      rw [Nat.mul_add,Nat.mul_one] at le_;omega
    have word:view mem (exponents+H*j) H=(BitStream.low H (values j) []).reverse:=by
      apply Eq.trans ?_ (inputs j hj)
      apply view_congr;intro i hi;exact saved _ (by omega)
    have exv:expT.eval (extend v j)=exponents+H*j:=by
      simp only [expT,Term.plus,Term.times_value,Term.eval,Bin.eval]
      rfl
    have actual:=NativeFrequency.called (.var 0) candidateT (.var 2) (.var 3) (.var 4) expT endT (extend v j) (values j) mem
      (by change fields+(s+1)*N≤acc+1;omega)
      (by simp only [expT,endT,Term.plus,Term.times_value,Term.eval,Bin.eval];change exponents+H*j+H≤acc+1;omega)
      (bounds j hj) (by rw [exv];exact word)
    have flagsSame:rank
        (fun i=>decide (view mem (fields+(s+1)*i) (s+1)=(BitStream.low (s+1) (j+1) []).reverse)) N=
      rank (fun i=>decide (view m (fields+(s+1)*i) (s+1)=(BitStream.low (s+1) (j+1) []).reverse)) N:=by
      rw [rank,rank,PermissionExposedCountShift.count_sum,PermissionExposedCountShift.count_sum]
      apply Finset.sum_congr rfl
      intro i _
      have end_:fields+(s+1)*i.val+(s+1)≤acc:=by
        have le_:=Nat.mul_le_mul_left (s+1) (show i.val+1≤N by have:=i.isLt;omega)
        rw [Nat.mul_add,Nat.mul_one] at le_;omega
      have same:view mem (fields+(s+1)*i.val) (s+1)=view m (fields+(s+1)*i.val) (s+1):=by
        apply view_congr;intro q hq;exact saved _ (by omega)
      rw [same]
    have checked:rows 0 mem (check.rows (extend v j))
        ((NativeFrequency.resultT (.var 2) (.var 4) endT).eval (extend v j))=predicate j:=by
      have bit:=actual.2
      change rows 0 mem (check.rows (extend v j)) _=decide (values j=rank
        (fun i=>decide (view mem (fields+(s+1)*i) (s+1)=(BitStream.low (s+1) (j+1) []).reverse)) N) at bit
      rw [flagsSame] at bit
      exact bit
    exact NativeBooleanFold.step_value check (NativeFrequency.resultT (.var 2) (.var 4) endT) (.var 6) (extend v j)
      mem (predicate j) (fun q hq=>actual.1 q (by change q<acc+1;change q≤acc at hq;omega)) checked
  exact NativeBooleanFold.all_from m m acc C (fun j=>inner.rows (extend v j)) predicate (fun _ _=>rfl) step_

#print axioms value
end Paper7.NativeFrequencyBatch
