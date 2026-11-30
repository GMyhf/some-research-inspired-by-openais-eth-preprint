import Paper7.NativeDfsExtensionProfile
import Paper7.NormalBarrierFieldModulus
import Paper7.NormalBarrierFieldParameters

/-! The once-selected binary modulus in the NB3 source is precisely the
data consumed by the recursive arithmetic backend. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NormalBarrier NormalBarrier.FieldModulus NormalBarrier.QuotientRecovery.BinaryBasis
open NormalBarrier.BinaryModulus.Physical.ModulusScan
open QuadraticVerifier.RankReduction.Physical.Walsh Polynomial
open NativeDfsControl NativeDfsControl.Files
open scoped Polynomial BigOperators

theorem modulus_coefficient (n : ℕ) (i : Fin (n+1)) :
    (FieldModulus.lifted n).coeff i.val=if (FieldModulus.index n).testBit i.val then 1 else 0 := by
  classical
  have a : (n+1)≠i.val := (Nat.ne_of_lt i.isLt).symm
  rw [FieldModulus.lifted,coeff_add,coeff_X_pow,if_neg a.symm,zero_add,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  have eq (j : Fin (n+1)) : i.val=j.val ↔ i=j := Fin.ext_iff.symm
  simp [eq,FieldModulus.coefficients,digits,entry_packed,character]
  cases (FieldModulus.index n).testBit i.val with
  | false=>simp
  | true=>
    change ((1 : ZMod 2).val : TruncatedProbeMenu.Base)=1
    rw [show (1 : ZMod 2).val=1 by decide,Nat.cast_one]

def selected (n : ℕ) : BinaryProfile where
  n := n
  f := FieldModulus.lifted n
  monic := FieldModulus.lifted_monic n
  deg := FieldModulus.degree n
  irred := FieldModulus.irreducible n
  bits i := (FieldModulus.index n).testBit i.val
  origin := modulus_coefficient n

theorem selected_bytes (n : ℕ) : (selected n).bytes=FieldModulus.file n :=
  (NativeBinary.low_digits (n+1) (FieldModulus.index n)).symm

def originalProfile (s w : ℕ) := selected (FieldParameters.degree s w-1)
theorem exact_degree (s w : ℕ) : (originalProfile s w).e=FieldParameters.degree s w :=
  Nat.sub_add_cancel (FieldParameters.positive ..)
theorem same_order (s w : ℕ) :
    (originalProfile s w).f=FieldModulus.lifted (FieldParameters.degree s w-1) := rfl
theorem mesh_capacity (s w : ℕ) (active : 2≤s) :
    PermissionModulusSchedule.degree s≤(originalProfile s w).e := by
  rw [exact_degree];exact requested_room s w active

end Paper7.NativeDfsExtension
