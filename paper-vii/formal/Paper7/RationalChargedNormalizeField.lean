import Paper7.RationalChargedNormalizeUnits
import Paper7.RationalChargedCompiler

/-! In a field, unit division is exactly the original guarded nonzero
division. Thus free-leaf normalization also preserves the original
field execution, on the same input and with the same successful value. -/
namespace Paper7.RationalCharged.Normalize
open SharedCircuit
open scoped Classical
variable {I F:Type*} [Field F]

theorem field_gate {n:ℕ} (g:RationalCircuit.Gate I F n) (x:I→F) (v:Fin n→F):
    UnitCircuit.value (RingHom.id F) x g v=g.value x v:=by
  cases g with
  | input=>rfl
  | constant=>rfl
  | add=>rfl
  | sub=>rfl
  | mul=>rfl
  | div i j=>
    by_cases zero:v j=0 <;>
      simp [UnitCircuit.value,RationalCircuit.Gate.value,isUnit_iff_ne_zero,zero,Ring.inverse_eq_inv,div_eq_mul_inv]

theorem field_evaluate {n:ℕ} (P:Program (RationalCircuit.Gate I F) n) (x:I→F):
    UnitCircuit.evaluate (RingHom.id F) x P=RationalCircuit.evaluate x P:=by
  induction P with
  | empty=>rfl
  | push P g ih=>simp only [UnitCircuit.evaluate,RationalCircuit.evaluate,ih,field_gate]

theorem field_run (t:RationalCircuit.Trace I F) (x:I→F):UnitCircuit.run (RingHom.id F) t x=t.run x:=by
  unfold UnitCircuit.run RationalCircuit.Trace.run
  rw [field_evaluate]

theorem field_wire {n:ℕ} (w:Wire I F n) (x:I→F) (v:Fin n→F):
    Units.wireValue (RingHom.id F) x v w=w.value x v:=by cases w <;>rfl

theorem field_node {n:ℕ} (g:Node I F n) (x:I→F) (v:Fin n→F):
    Units.nodeValue (RingHom.id F) x v g=g.value x v:=by
  unfold Units.nodeValue Node.value
  rw [field_wire,field_wire]
  cases g.op with
  | add=>rfl
  | sub=>rfl
  | mul=>rfl
  | div=>
    by_cases zero:g.right.value x v=0 <;>
      simp [Units.value,Op.value,isUnit_iff_ne_zero,zero,Ring.inverse_eq_inv,div_eq_mul_inv]

theorem field_normalized_evaluate {n:ℕ} (P:Program (Node I F) n) (x:I→F):
    Units.evaluate (RingHom.id F) x P=RationalCharged.evaluate x P:=by
  induction P with
  | empty=>rfl
  | push P g ih=>simp only [Units.evaluate,RationalCharged.evaluate,ih,field_node]

theorem field_normalized_run (t:Trace I F) (x:I→F):Units.run (RingHom.id F) t x=t.run x:=by
  unfold Units.run Trace.run
  rw [field_normalized_evaluate]
  simp only [field_wire]

theorem successful_field (t:RationalCircuit.Trace I F) (x:I→F) (y:F) (good:t.run x=some y):
    (trace t).run x=some y:=by
  have h:=successful t (RingHom.id F) x y (by rw [field_run];exact good)
  rwa [field_normalized_run] at h

end Paper7.RationalCharged.Normalize
#print axioms Paper7.RationalCharged.Normalize.successful_field
