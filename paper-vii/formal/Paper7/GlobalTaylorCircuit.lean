import Paper7.GlobalTaylorCircuitRows
import Mathlib.Algebra.MvPolynomial.Funext

/-! Assemble the register rows, retain all previous wires, and add the
finitely many homogeneous components. The ordinary rational circuit
computes the exact polynomial of the actual truncated Taylor register. -/
noncomputable section
namespace Paper7.GlobalTaylor.CircuitRows
open TreeDescent SharedCircuit HomogeneousCompilation Directional
open scoped BigOperators
variable {I:Type}

def append {n:ℕ} (d:ℕ) (v:Fin n→ℚ) (g:Gate I n):Circuit ℚ (Bank I n d) (Bank I (n+1) d):=
    .seq (.par (.wiring (fun i=>.inl i)) (make d v g))
      (.wiring fun z=>match z with
        | .inl i=>.inl (.inl (.inl i))
        | .inr (i,k)=>Fin.cases (.inl (.inr k)) (fun j=>.inl (.inl (.inr (j,k)))) i)

def program (d:ℕ):{n:ℕ}→Program (Gate I) n→Circuit ℚ I (Bank I n d)
  | _,.empty=>.wiring (fun | .inl i=>.inl i | .inr (j,_)=>j.elim0)
  | _,.push p g=>.seq (program d p) (append d (run 0 p) g)

def collect {n:ℕ} (d:ℕ) (i:Fin n):Expr ℚ (Bank I n d):=sumExpr (d+1) (fun j=>.atom (.inl (.inr (i,j))))
def circuit {n:ℕ} (d:ℕ) (p:Program (Gate I) n) (i:Fin n):Circuit ℚ I Unit:=.seq (program d p) (collect d i).compile

theorem program_cost (d:ℕ) {n:ℕ} (p:Program (Gate I) n):(program d p).gates≤2*n*(d+1)^2:=by
  induction p with
  | empty=>simp [program,Circuit.gates]
  | @push n p g ih=>
    simp only [program,append,Circuit.gates,zero_add,add_zero]
    have add:=make_work d (run 0 p) g;nlinarith only [ih,add]

theorem cost (d:ℕ) {n:ℕ} (p:Program (Gate I) n) (i:Fin n):(circuit d p i).gates≤3*n*(d+1)^2:=by
  have counted:1≤n:=i.pos
  have h:=program_cost d p
  have enough:d+1≤n*(d+1)^2:=by
    exact (Nat.le_mul_of_pos_left _ (by omega:0<d+1)).trans (by rw [pow_two];exact Nat.le_mul_of_pos_left _ counted)
  simp only [circuit,Circuit.gates,Expr.compile_ops,collect,sumExpr_ops,Expr.ops,Finset.sum_const_zero,zero_add];nlinarith

theorem program_value (d:ℕ) {n:ℕ} (p:Program (Gate I) n) (x:I→ℚ) (good:legal 0 p):
    (program d p).run x=state x (jet d p):=by
  induction p with
  | empty=>funext z;rcases z with i|⟨j,k⟩;rfl;exact j.elim0
  | push p g ih=>
    change (append d _ g).run ((program d p).run x)=_
    rw [ih good.1];funext z;rcases z with i|⟨j,k⟩
    · rfl
    · refine Fin.cases (make_value p g good d x k) (fun _=>rfl) j

theorem circuit_value {d n:ℕ} (hd:0<d) (p:Program (Gate I) n) (i:Fin n) (x:I→ℚ) (good:legal 0 p):
    (circuit d p i).run x ()=jetValue x (jet d p i):=by
  let j:=jet d p i
  change (collect d i).compile.run ((program d p).run x) ()=_
  rw [program_value d p x good,Expr.compile_value,collect,sumExpr_value]
  change (∑k:Fin (d+1),(series x j).coeff k.val)=jetValue x j
  rw [←at_one]
  rw [Polynomial.eval_eq_sum_range' (by have:=degree x j d (upper_run d hd p i);omega : (series x j).natDegree<d+1)]
  simpa only [one_pow,mul_one] using Fin.sum_univ_eq_sum_range (fun z=>(series x j).coeff z) (d+1)

theorem natural {A U V:Type} [CommRing A] (f:A→+*ℚ) (pub:ℚ→+*A) (keep:∀q,f (pub q)=q)
    (c:Circuit ℚ U V) (a:U→A) (j:V):f (c.evalMap pub a j)=c.run (fun i=>f (a i)) j:=by
  have wire {W:Type} (a:W→A) (w:TreeDescent.Wire ℚ W):f (w.evalMap pub a)=w.eval (fun i=>f (a i)):=by cases w with | inl i=>rfl | inr q=>exact keep q
  induction c with
  | wiring w=>exact wire a (w j)
  | gate op l r=>cases op <;>simp only [Circuit.evalMap,Circuit.run,Op.eval,map_add,map_mul,wire]
  | seq l r ihL ihR=>
    change f (r.evalMap pub (l.evalMap pub a) j)=_
    rw [ihR];congr 2;exact funext (ihL a)
  | par l r ihL ihR=>cases j with | inl i=>exact ihL a i | inr i=>exact ihR a i
  | bundle parts ih=>exact ih j a ()

theorem formal {d n:ℕ} (hd:0<d) (p:Program (Gate I) n) (i:Fin n) (good:legal 0 p):
    (circuit d p i).evalMap MvPolynomial.C MvPolynomial.X ()=polynomial (jet d p i):=by
  apply MvPolynomial.funext;intro x;rw [natural _ _ (MvPolynomial.eval_C)];simp only [MvPolynomial.eval_X]
  rw [circuit_value hd p i x good,eval_polynomial]

end Paper7.GlobalTaylor.CircuitRows
#print axioms Paper7.GlobalTaylor.CircuitRows.formal
#print axioms Paper7.GlobalTaylor.CircuitRows.cost
