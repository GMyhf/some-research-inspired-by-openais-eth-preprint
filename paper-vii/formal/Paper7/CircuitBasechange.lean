import Paper7.FiniteArithmeticMap
import Paper7.HomogeneousCompilation

namespace Paper7.CircuitBasechange

open TreeDescent FiniteArithmetic

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {I O : Type}

theorem expression (f : R →+* S) (g : S →+* T) (e : Expr R I) (x : I → T) :
    (exprMap f e).evalMap g x=e.evalMap (g.comp f) x := by
  induction e with
  | atom w => cases w <;> rfl
  | binary op a b ha hb => cases op <;> simp_all [exprMap,Expr.evalMap,Op.eval]

theorem circuit (f : R →+* S) (g : S →+* T) (p : Circuit R I O) (x : I → T) (o : O) :
    (circuitMap f p).evalMap g x o=p.evalMap (g.comp f) x o := by
  induction p with
  | wiring w => cases h : w o <;> simp [circuitMap,Circuit.evalMap,wireMap,Wire.evalMap,h]
  | gate op a b => cases op <;> cases a <;> cases b <;> rfl
  | seq p q hp hq =>
    simp only [circuitMap,Circuit.evalMap]
    rw [funext (hp x),hq]
  | par p q hp hq => cases o <;> simp [circuitMap,Circuit.evalMap,hp,hq]
  | bundle ps hh => exact hh o x ()

#print axioms expression
#print axioms circuit

end Paper7.CircuitBasechange
