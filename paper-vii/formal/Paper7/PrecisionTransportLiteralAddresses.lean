import Paper7.PrecisionTransportLiteralDigits
import Paper7.NativeBooleanValidity

noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Literals
open NativeBoolean
theorem legal (neg:Bool) (bits:List Bool) (base:ℕ):Valid base (code neg bits):=by
  have digits (xs:List Bool) (n:ℕ) (start:0<n):Valid n (xs.flatMap digitStep):=by
    induction xs generalizing n with
    | nil=>intro i;exact Fin.elim0 i
    | cons b bs ih=>
      rw [List.flatMap_cons];apply valid_append
      · intro i;change Fin 3 at i;fin_cases i <;>
          simp only [digitStep,List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,Op.Within] <;>omega
      · exact ih _ (start.trans_le (Nat.le_add_right _ _))
  unfold code;apply valid_append
  · apply valid_append
    · intro i;fin_cases i;trivial
    · exact digits bits _ (Nat.succ_pos _)
  · intro i;change Fin 2 at i;fin_cases i <;>cases neg <;>
      simp only [signStep,List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,Op.Within,
        List.length_append,List.length_cons,List.length_nil,Bool.false_eq_true,if_false,if_true] <;>omega
end Paper7.NativeValueOracle.IntegerFiles.Literals
#print axioms Paper7.NativeValueOracle.IntegerFiles.Literals.legal
