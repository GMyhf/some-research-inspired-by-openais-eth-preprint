import Paper7.MainParityTracked
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Integer parity lift at an actual finite-ring Jet precision

Use the frozen integer CP74 polynomial, not a nonexistent homomorphism
from the rational Jet algebra to a finite ring. Working precision may
increase independently of the fixed total-order truncation.
-/
namespace SharpETH.Compact
open scoped BigOperators Polynomial
open Polynomial Paper7.MainParity

abbrev Coeff (p : ℕ) := ZMod (2^p)
abbrev Jet (p l : ℕ) := AdjoinRoot ((X : (Coeff p)[X])^l)

noncomputable def takeJet (p l : ℕ) : (Coeff p)[X] →+* Jet p l :=
  AdjoinRoot.mk (X^l)

noncomputable def readJet (p l : ℕ) (j : Fin l) (u : Jet p l) : Coeff p :=
  (AdjoinRoot.modByMonicHom (monic_X_pow l) u).coeff j.val

noncomputable def coeffSum (p l : ℕ) (u : Jet p l) : Coeff p :=
  ∑ j : Fin l, readJet p l j u

noncomputable def trackJet (p d : ℕ) (y : ℤ) : Jet p (d+1) :=
  (takeJet p (d+1)) ((track d y).map (Int.castRingHom (Coeff p)))

theorem read_take (p l : ℕ) (j : Fin l) (f : (Coeff p)[X]) :
    readJet p l j (takeJet p l f) = f.coeff j.val := by
  rw [readJet,takeJet,AdjoinRoot.modByMonicHom_mk,
    modByMonic_eq_sub_mul_div _ (monic_X_pow _),coeff_sub,coeff_X_pow_mul',
    if_neg (Nat.not_le.mpr j.isLt),sub_zero]

/-- Every term is reduced modulo the chosen working precision, and
the global cutoff applies to the product, not to its factors separately. -/
theorem coeffSum_track_product {I : Type} [Fintype I] (p d : ℕ) (y : I → ℤ) :
    coeffSum p (d+1) (∏ i, trackJet p d (y i)) =
      (retain (d+1) (∏ i, track d (y i)) : Coeff p) := by
  change (∑ j : Fin (d+1), readJet p (d+1) j (∏ i, trackJet p d (y i))) = _
  unfold trackJet
  simp only [← map_prod, ← Polynomial.map_prod, read_take, coeff_map,
    Int.coe_castRingHom, retain, Int.cast_sum]
  exact Fin.sum_univ_eq_sum_range (fun j => ((∏ i, track d (y i)).coeff j : Coeff p)) (d+1)

theorem parity_residue {I : Type} [Fintype I] (d : ℕ) (y : I → ℤ) :
    coeffSum (d+1) (d+1) (∏ i, trackJet (d+1) d (y i)) =
      if ∀ i, (2:ℤ) ∣ y i then 1 else 0 := by
  classical
  rw [coeffSum_track_product]
  have h := tracked_equations d y
  have h' := (ZMod.intCast_eq_intCast_iff _ _ (2^(d+1))).2
    (show retain (d+1) (∏ i, track d (y i)) ≡
      (∏ i, (if (2:ℤ) ∣ y i then (1:ℤ) else 0)) [ZMOD ((2^(d+1):ℕ):ℤ)] by
        exact_mod_cast h)
  rw [h']
  simp [Finset.prod_boole]

def reduceCoeff {p q : ℕ} (hpq : p ≤ q) : Coeff q →+* Coeff p :=
  ZMod.castHom (pow_dvd_pow 2 hpq) (Coeff p)

/-- Increasing working precision does not enlarge the degree-array cap:
reduce to the original coefficient width after summing orders < d+1. -/
theorem parity_reduce {I : Type} [Fintype I] (d q : ℕ)
    (hq : d+1 ≤ q) (y : I → ℤ) :
    reduceCoeff hq (coeffSum q (d+1) (∏ i, trackJet q d (y i))) =
      if ∀ i, (2:ℤ) ∣ y i then 1 else 0 := by
  classical
  rw [coeffSum_track_product, map_intCast]
  rw [← coeffSum_track_product, parity_residue]

noncomputable def countEven {A I : Type} [Fintype A] [Fintype I]
    (y : A → I → ℤ) : ℕ :=
  (Finset.univ.filter (fun a => ∀ i, (2:ℤ) ∣ y a i)).card

theorem exact_count_reduced {A I : Type} [Fintype A] [Fintype I]
    (d q : ℕ) (hq : d+1 ≤ q) (y : A → I → ℤ) (ha : Fintype.card A ≤ 2^d) :
    (reduceCoeff hq (∑ a, coeffSum q (d+1) (∏ i, trackJet q d (y a i)))).val =
      countEven y := by
  classical
  have H : countEven y < 2^(d+1) := by
    have hc : countEven y ≤ Fintype.card A := by
      unfold countEven
      simpa only [Finset.card_univ] using
        (Finset.card_filter_le Finset.univ (fun a => ∀ i, (2:ℤ) ∣ y a i))
    exact (hc.trans ha).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [map_sum]
  simp_rw [parity_reduce d q hq]
  have hs : (∑ a : A, if ∀ i, (2:ℤ) ∣ y a i then (1 : Coeff (d+1)) else 0) =
      (countEven y : Coeff (d+1)) := by
    rw [← Finset.sum_filter]
    simp [countEven]
  rw [hs, ZMod.val_natCast_of_lt H]

#print axioms coeffSum_track_product
#print axioms parity_residue
#print axioms parity_reduce
#print axioms exact_count_reduced
end SharpETH.Compact
