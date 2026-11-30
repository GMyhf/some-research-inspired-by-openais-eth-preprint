import Paper7.CircuitBlocksPromise
import Paper7.FiniteThreshold
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Exact coefficient extraction for the proposed monomial pairing
and the length of the actually materialized binary integer power. -/

namespace Paper7.CircuitBlocks.Channels
open Polynomial

noncomputable def extracted (H l r : ℕ) : ℤ :=
  ((X : Polynomial ℤ)^l*X^(H-r)).coeff H

theorem extracted_eq (H l r : ℕ) (valid : r≤H) :
    extracted H l r=if l=r then 1 else 0 := by
  unfold extracted
  rw [←pow_add,coeff_X_pow]
  have iff : H=l+(H-r) ↔ l=r := by omega
  simp only [iff]

theorem distinct_codes (I : State b→ℕ) (H : ℕ) (valid : ∀x,I x≤H)
    (exact : ∀x y, extracted H (I x) (I y)=if x=y then 1 else 0) : Function.Injective I := by
  intro x y e
  by_contra diff
  have h := exact x y
  simp [extracted_eq H _ _ (valid y),e,diff] at h

theorem span_bound (I : State b→ℕ) (H start D : ℕ) (valid : ∀x,I x≤H)
    (exact : ∀x y, extracted H (I x) (I y)=if x=y then 1 else 0)
    (range : ∀x,start≤I x ∧ I x≤start+D) : 2^b-1≤D := by
  let index (x : State b) : Fin (D+1) := ⟨I x-start,by have := range x; omega⟩
  have inject : Function.Injective index := by
    intro x y e
    apply distinct_codes I H valid exact
    have eq : I x-start=I y-start := congrArg Fin.val e
    have hx := range x
    have hy := range y
    omega
  have size := Fintype.card_le_of_injective index inject
  simp [State] at size
  omega

def materialize (A D : ℕ) : List Bool :=
  List.ofFn (FiniteThreshold.digits ((A^D).log2+1) (A^D))

theorem materialize_exact (A D : ℕ) :
    (materialize A D).length=(A^D).log2+1 ∧
    FiniteThreshold.number (FiniteThreshold.digits ((A^D).log2+1) (A^D))=A^D := by
  refine ⟨List.length_ofFn,FiniteThreshold.number_digits _ _ ?_⟩
  simpa only [Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) (A^D)

theorem packed_width (A b D : ℕ) (base : 2≤A) (span : 2^b-1≤D) :
    1+⌊((2^b-1 : ℕ):ℝ)*Real.logb 2 (A:ℝ)⌋₊≤(materialize A D).length := by
  rw [(materialize_exact A D).1,←Real.logb_pow,←Nat.cast_pow,show (2:ℝ)=(2:ℕ) by norm_num,
    Real.natFloor_logb_natCast,Nat.log2_eq_log_two]
  have powers := Nat.pow_le_pow_right (by omega : 0<A) span
  have h := Nat.log_mono_right (b:=2) powers
  omega

end Paper7.CircuitBlocks.Channels
#print axioms Paper7.CircuitBlocks.Channels.span_bound
#print axioms Paper7.CircuitBlocks.Channels.packed_width
