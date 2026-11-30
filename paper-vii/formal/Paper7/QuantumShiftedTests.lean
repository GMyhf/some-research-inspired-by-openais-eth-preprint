import Paper7.PermissionBareRecordRelation
import Paper7.NativeBinaryMemory

/-! Interpret a bounded RAM relation on a genuine relocated finite
source. Only its physical read indices move; its numeric registers
continue to hold their original public values. -/
namespace Paper7.QuantumShiftedTests
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def lift_ : {k:ℕ}→Term k→Rel k→Rel k
  | _,_,.pure_ t=>.pure_ t
  | _,a,.read i=>.read (a.plus i)
  | _,a,.not p=>.not (lift_ a p)
  | _,a,.and p q=>.and (lift_ a p) (lift_ a q)
  | _,a,.or p q=>.or (lift_ a p) (lift_ a q)
  | _,a,.ex n p=>.ex n (lift_ a.up p)
def memory (m:ℤ→Bool) (a:ℕ):ℤ→Bool:=fun j=>m ((a:ℤ)+j)
theorem interpreted (a:Term k) (p:Rel k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ):
    (lift_ a p).holds v m (a.eval v+C)↔p.holds v (memory m (a.eval v)) C:=by
  induction p with
  | pure_=>rfl
  | read i=>simp only [lift_,Rel.holds,Term.plus,Term.eval,Bin.eval,Nat.add_lt_add_iff_left,memory,Nat.cast_add]
  | not p ih=>exact not_congr (ih a v)
  | and p q hp hq=>exact and_congr (hp a v) (hq a v)
  | or p q hp hq=>exact or_congr (hp a v) (hq a v)
  | ex n p ih=>
    apply exists_congr;intro i;apply and_congr_right;intro _
    simpa only [Term.lifted] using ih a.up (extend v i)
#print axioms interpreted
end Paper7.QuantumShiftedTests
