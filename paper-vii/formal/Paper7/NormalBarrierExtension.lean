import Paper7.NormalBarrierStatePath
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Instantiate the binary state path over exactly 2^e elements and
normalize the chosen coordinate basis so its distinguished state is 1. -/

noncomputable section
namespace Paper7.NormalBarrier.StatePath
open Module

def degree (w:ℕ) := max 2 (Nat.clog 2 (2*w+1))
def bundleBits (w:ℕ) := Nat.clog 2 (degree w)
abbrev Extension (w:ℕ) := GaloisField 2 (degree w)

theorem degree_pos (w:ℕ) : 0<degree w := (by decide : 0<2).trans_le (Nat.le_max_left ..)
theorem bundle_pos (w:ℕ) : 0<bundleBits w := Nat.clog_pos (by decide) (Nat.le_max_left ..)
theorem enough_states (w:ℕ) : degree w≤2^bundleBits w := Nat.le_pow_clog (by decide) _
theorem field_size (w:ℕ) : Nat.card (Extension w)=2^degree w := GaloisField.card 2 _ (degree_pos w).ne'
theorem room_for_weights (w:ℕ) : 2*w+1≤2^degree w :=
  (Nat.le_pow_clog (by decide : 1<2) (2*w+1)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))

theorem address_space (w:ℕ) : 2^bundleBits w<2*degree w := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1<degree w from (by decide : 1<2).trans_le (Nat.le_max_left ..))
  have pos := bundle_pos w
  change 2^((bundleBits w).pred)<degree w at h
  rw [←Nat.succ_pred_eq_of_pos pos,pow_succ]
  simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right h (by decide : 0<2)

theorem field_candidate_space (w:ℕ) : 2^degree w≤4*(w+1) := by
  by_cases narrow:Nat.clog 2 (2*w+1)≤2
  · rw [degree,max_eq_left narrow]; omega
  · have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (x := 2*w+1) (by
      by_contra! sm; have : w=0 := by omega
      subst w; simp at narrow)
    have pos : 0<Nat.clog 2 (2*w+1) := by omega
    rw [degree,max_eq_right (Nat.le_of_not_ge narrow),←Nat.succ_pred_eq_of_pos pos,pow_succ]
    omega

def unitState (w:ℕ) : Fin (degree w) := ⟨0,degree_pos w⟩

def scaled {K:Type*} [Field K] [Algebra Bit K] (a:K) (nz:a≠0) : K≃ₗ[Bit]K where
  toFun x := a⁻¹*x
  invFun x := a*x
  left_inv x := by simp [nz]
  right_inv x := by simp [nz]
  map_add' x y := mul_add _ _ _
  map_smul' c x := mul_smul_comm c _ x

def standard (w:ℕ) : Basis (Fin (degree w)) Bit (Extension w) :=
  (Module.finBasis Bit (Extension w)).reindex (finCongr (GaloisField.finrank 2 (degree_pos w).ne'))

def basis (w:ℕ) := (standard w).map (scaled (standard w (unitState w)) ((standard w).ne_zero _))

theorem basis_one (w:ℕ) : basis w (unitState w)=1 := by
  simp [basis,scaled,(standard w).ne_zero]

end Paper7.NormalBarrier.StatePath

#print axioms Paper7.NormalBarrier.StatePath.basis_one
#print axioms Paper7.NormalBarrier.StatePath.field_candidate_space
