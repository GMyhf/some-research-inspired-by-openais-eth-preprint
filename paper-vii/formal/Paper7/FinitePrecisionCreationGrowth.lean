import Paper7.FinitePrecisionCreationDepth
import Paper7.FinitePrecisionCreationObservationPrice

/-! Quantitative logarithmic bounds for the exact local depth in N10.
Together with the exact terminal and observation prices these retain
the comparison on the source's actual selected creation table. -/

namespace Paper7.CreationPrice

open FinitePrecision CanonicalLift

theorem remaining_log_lower (t b : ℕ) (positive : 1≤t) :
    Nat.log 2 t≤remaining t (creation t b) := by
  apply (remaining_iff t (creation t b) (Nat.log 2 t) (Nat.log_le_self 2 t)).mp
  rw [factorial_before_power]
  have power := Nat.pow_log_le_self 2 (show t≠0 by omega)
  unfold creation
  omega

theorem remaining_log_upper (t b : ℕ) (positive : 1≤t) :
    remaining t (creation t b)≤Nat.clog 2 t+Nat.clog 2 (b+7) := by
  obtain ⟨depth,integral⟩:=remaining_spec t (creation t b)
  rw [factorial_before_power] at integral
  have count : 2^remaining t (creation t b)≤creation t b+remaining t (creation t b)+1 := by omega
  have bound : 2^remaining t (creation t b)≤(b+7)*t := by
    unfold creation at count depth ⊢
    nlinarith
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2^remaining t (creation t b)≤(b+7)*t := bound
    _ ≤2^Nat.clog 2 (b+7)*2^Nat.clog 2 t :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide) (b+7)) (Nat.le_pow_clog (by decide) t)
    _ =2^(Nat.clog 2 t+Nat.clog 2 (b+7)) := by rw [←pow_add,Nat.add_comm]

theorem localDepth_log_bounds (t b : ℕ) (positive : 1≤t) :
    t-(Nat.clog 2 t+Nat.clog 2 (b+7))≤localDepth t b ∧
      localDepth t b≤t-Nat.log 2 t := by
  exact ⟨Nat.sub_le_sub_left (remaining_log_upper t b positive) t,
    Nat.sub_le_sub_left (remaining_log_lower t b positive) t⟩

#print axioms localDepth_log_bounds

end Paper7.CreationPrice
