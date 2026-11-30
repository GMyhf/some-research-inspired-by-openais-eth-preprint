import Paper7.NativeHermitePackedRecipe

namespace Paper7.NativeHermiteMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter HermiteEmitter HermiteEmitter.Expr Polynomial
open scoped BigOperators Polynomial

theorem power_scalar (P:Expr) (n:ℕ) (z:ℤ):(P.power n).scalar z=(P.scalar z)^n:=by
  rw [scalar_spec,poly_power,eval_pow,scalar_spec]

theorem sum_scalar (x:Fin Q→ℤ) (n:Fin Q→ℕ) (i:Fin Q) (z:ℤ):
    (sumExpr x n i).scalar z=∑r∈Finset.range (n i),
      (denExpr x n i).scalar z^(n i-r)*(delta x n i).scalar z^r:=by
  rw [←Fin.sum_univ_eq_sum_range,sumExpr,scalar_spec,poly_total,eval_finset_sum]
  apply Finset.sum_congr rfl;intro q _
  change (((denExpr x n i).power _).poly*((delta x n i).power _).poly).eval z=_
  rw [eval_mul,poly_power,eval_pow,poly_power,eval_pow,scalar_spec,scalar_spec]

theorem local_value (q h i m j b:Term k) (v:Fin k→ℕ) (s:ℕ→ℤ) (x:ℕ→ℤ) (n:ℕ→ℕ)
    (src:Source s (q.eval v) (h.eval v) x n) (inside:i.eval v<q.eval v) (length_:m.eval v=n (i.eval v)):
    let t:Fin (q.eval v):=⟨i.eval v,inside⟩;let X:=atFin (q.eval v) x;let N:=atFin (q.eval v) n;let B:ℤ:=2^(b.eval v+1)
    (localPacked q h i m j b).value v s=(localExpr X N t (j.eval v)).scalar B ∧
      (denom q h i m).value v s=HermiteInteger.denominator X N t:=by
  let t:Fin (q.eval v):=⟨i.eval v,inside⟩;let X:=atFin (q.eval v) x;let N:=atFin (q.eval v) n;let B:ℤ:=2^(b.eval v+1)
  obtain ⟨den_,delta_,_⟩:=parts q h i b v s x n src inside
  have sz:m.eval v=N t:=length_
  have geo:(geometric q h i m b).value v s=(sumExpr X N t).scalar B:=by
    rw [sum_scalar,←sz]
    change (∑r∈Finset.range (m.eval v),_)=_
    apply Finset.sum_congr rfl;intro r _
    let u:=extend v r
    rw [times_value,((D q h i).lift.powered (m.up.minus idx) u s 0).1,((error q h i b).lift.powered idx u s 0).1]
    rw [((D q h i).lifted v r s 0).1,((error q h i b).lifted v r s 0).1,den_,delta_,idx_value]
    change _^(m.up.eval (extend v r)-idx.eval (extend v r))*_=_;rw [Term.lifted,idx_value]
  constructor
  · change ((radix b).pow_ j).value v s*(geometric q h i m b).value v s=((Expr.symbol.power (j.eval v)).scalar B)*(sumExpr X N t).scalar B
    rw [((radix b).powered j v s 0).1,radix_value b v s src.one_,geo,power_scalar];rfl
  · change ((D q h i).pow_ (addi m 1)).value v s=_
    rw [((D q h i).powered (addi m 1) v s 0).1,den_,scalar_spec,den_poly,eval_C]
    change _^(m.eval v+1)=_^(N t+1);rw [sz]
end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.local_value
