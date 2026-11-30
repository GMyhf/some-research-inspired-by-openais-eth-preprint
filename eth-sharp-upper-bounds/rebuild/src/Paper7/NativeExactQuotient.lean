import Paper7.NativeDyadicScan

/-! Exact public division is implemented by a bounded physical
counter search. The selected quotient is never supplied as advice. -/
namespace Paper7.NativeBoundedSelection
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

def quotient (a g:Term k) (body:Family (k+1)):Family k:=
  .each (a.plus (.constant 1))
    (.branch (g.up.times (.var (Fin.last k))) a.up body .empty)

theorem quotient_selected (a g:Term k) (body:Family (k+1)) (v:Fin k→ℕ)
    (positive:0<g.eval v) (exact_:g.eval v∣a.eval v):
    (quotient a g body).rows v=body.rows (extend v (a.eval v/g.eval v)):=by
  have hit:g.eval v*(a.eval v/g.eval v)=a.eval v:=Nat.mul_div_cancel' exact_
  have bound:a.eval v/g.eval v<a.eval v+1:=by have:=Nat.div_le_self (a.eval v) (g.eval v);omega
  simp only [quotient,Family.rows,Term.plus,Term.times_value,Term.eval,Bin.eval,
    Term.lifted,extend,Fin.lastCases_last]
  rw [range_single (a.eval v+1) (a.eval v/g.eval v) _ bound]
  · simp only [if_pos hit]
  · intro j _ ne
    apply if_neg
    intro eq_
    exact ne (Nat.eq_of_mul_eq_mul_left positive (eq_.trans hit.symm))

#print axioms quotient_selected
end Paper7.NativeBoundedSelection
