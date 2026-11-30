import Paper7.GlobalTaylorExactProjection
import Paper7.GlobalTaylorCircuit
import Paper7.FiniteArithmetic

/-! A separate gate subcircuit is built for each subset of whole slots.
The final signed sum is charged. It removes every invisible non-slot
monomial from the degree-limited output at an exponential-in-d price. -/
noncomputable section
namespace Paper7.GlobalTaylor.Extraction
open TreeDescent HomogeneousCompilation GlobalSlot MvPolynomial Finset
open scoped Classical BigOperators
variable {I J:Type} [Fintype J]

def inputs (b:I→J) (u:J→Bool):Circuit ℚ I I:=.wiring (fun i=>if u (b i) then .inl i else .inr 0)
def copies (b:I→J) (c:Circuit ℚ I Unit):Circuit ℚ I (Fin (Fintype.card (J→Bool))):=
    .bundle (fun i=>.seq (inputs b ((Fintype.equivFin (J→Bool)).symm i)) c)
def finish:Expr ℚ (Fin (Fintype.card (J→Bool))):=
    sumExpr _ (fun i=>.binary .mul (.atom (.inr (wgt ((Fintype.equivFin (J→Bool)).symm i)))) (.atom (.inl i)))
def compiled (b:I→J) (c:Circuit ℚ I Unit):Circuit ℚ I Unit:=.seq (copies b c) finish.compile

theorem exact_charge (b:I→J) (c:Circuit ℚ I Unit):
    (compiled b c).gates=2^Fintype.card J*(c.gates+2):=by
  simp [compiled,copies,inputs,Circuit.gates,finish,sumExpr_ops,Expr.ops,Fintype.card_pi];ring

theorem map_natural {A U V:Type} [CommRing A] (f:A→+*A) (pub:ℚ→+*A) (keep:∀q,f (pub q)=pub q)
    (c:Circuit ℚ U V) (a:U→A) (j:V):f (c.evalMap pub a j)=c.evalMap pub (fun i=>f (a i)) j:=by
  have wire {W:Type} (a:W→A) (w:TreeDescent.Wire ℚ W):f (w.evalMap pub a)=w.evalMap pub (fun i=>f (a i)):=by cases w with | inl i=>rfl | inr q=>exact keep q
  induction c with
  | wiring w=>exact wire a (w j)
  | gate op l r=>cases op <;>simp only [Circuit.evalMap,Op.eval,map_add,map_mul,wire]
  | seq l r ihL ihR=>change f (r.evalMap pub (l.evalMap pub a) j)=_;rw [ihR];congr 2;exact funext (ihL a)
  | par l r ihL ihR=>cases j with | inl i=>exact ihL a i | inr i=>exact ihR a i
  | bundle parts ih=>exact ih j a ()

omit [Fintype J] in
theorem masks (b:I→J) (u:J→Bool) (c:Circuit ℚ I Unit):
    c.evalMap C ((inputs b u).evalMap C X) ()=mask b u (c.evalMap C X ()):=by
  rw [map_natural _ _ (by intro q;simp [mask])];congr 2;funext i
  cases h:u (b i) <;>simp [inputs,Circuit.evalMap,TreeDescent.Wire.evalMap,mask,h]

theorem computed (b:I→J) (c:Circuit ℚ I Unit):
    (compiled b c).evalMap C X ()=project b (c.evalMap C X ()):=by
  change finish.compile.evalMap C ((copies b c).evalMap C X) ()=_
  rw [expr_compile,finish,sumExpr_evalMap]
  simp only [Expr.evalMap,TreeDescent.Wire.evalMap,Sum.elim_inl,Sum.elim_inr,Op.eval,copies,Circuit.evalMap,masks]
  exact Equiv.sum_comp (Fintype.equivFin (J→Bool)).symm (fun u=>C (wgt u:ℚ)*mask b u (c.evalMap C X ()))

theorem original_polynomial {n:ℕ} (p:SharedCircuit.Program (Gate I) n) (i:Fin n) (good:legal 0 p) (b:I→J) (pos:0<Fintype.card J)
    {A:Type} (keys:Finset A) (select:A→J↪I) (value:A→ℚ) (own:∀a∈keys,∀j,b (select a j)=j)
    (every:∀s:J↪I,(∀j,b (s j)=j)→SlotCoeff s (polynomial (jet (Fintype.card J) p i))=SlotCoeff s (target keys select value)):
    let d:=Fintype.card J;let c:=compiled b (CircuitRows.circuit d p i)
    c.evalMap C X ()=target keys select value ∧ c.gates≤2^d*(3*n*(d+1)^2+2):=by
  refine ⟨?_,?_⟩
  · rw [computed,CircuitRows.formal pos p i good];exact project_target b keys select value own _ (degree_bound _ pos p i) every
  · rw [exact_charge];exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (CircuitRows.cost _ p i) 2)

end Paper7.GlobalTaylor.Extraction
#print axioms Paper7.GlobalTaylor.Extraction.original_polynomial
#print axioms Paper7.GlobalTaylor.Extraction.exact_charge
