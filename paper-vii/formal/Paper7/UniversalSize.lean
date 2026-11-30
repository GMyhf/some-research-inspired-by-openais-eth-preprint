import Paper7.UniversalOutput
import Paper7.PolynomialBounds

namespace Paper7.UniversalSize

open UniversalCodec PolynomialBounds

theorem width_log (s : ℕ) : width s≤2*Nat.clog 2 (s+2) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) (s+2)) 2
  rw [← pow_mul,Nat.mul_comm (Nat.clog 2 (s+2)) 2] at h
  apply le_trans ?_ h
  nlinarith

theorem width_linear (s : ℕ) : width s≤2*(s+2) := by
  have h : Nat.clog 2 (s+2)≤s+2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  exact (width_log s).trans (Nat.mul_le_mul_left 2 h)

theorem description_log (s : ℕ) :
    Fintype.card (Fin (s+1)×Fin (width s))≤2*(s+1)*Nat.clog 2 (s+2) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  have hh := Nat.mul_le_mul_left (s+1) (width_log s)
  nlinarith

theorem width_bounded : Bounded width :=
  mono width_linear (mul (const 2) (add identity (const 2)))

theorem description_bounded : Bounded (fun s => Fintype.card (Fin (s+1)×Fin (width s))) := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using mul (add identity (const 1)) width_bounded

theorem inputs_bounded : Bounded (fun s => Fintype.card (UniversalExecution.Input s)) := by
  simpa only [UniversalExecution.Input,Fintype.card_sum,Fintype.card_fin] using add description_bounded identity

theorem verifier_bounded : Bounded (fun s => (UniversalOutput.verifier s).length) := by
  apply mono UniversalOutput.cost
  have M : Bounded (fun s => 2+s+s^2) := add (add (const 2) identity) (power identity 2)
  have a : Bounded (fun s => 8*width s+15) := add (mul (const 8) width_bounded) (const 15)
  have b : Bounded (fun s => 4*width s+7) := add (mul (const 4) width_bounded) (const 7)
  exact add (add (add (const 1) (mul identity (add (mul M a) (const 5)))) (mul identity b)) (const 4)

#print axioms description_log
#print axioms verifier_bounded

end Paper7.UniversalSize
