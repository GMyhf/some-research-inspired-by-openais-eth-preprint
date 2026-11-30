import CompactParityCount
import PortCode

/-!
# Exact standard reply words and coefficient-width projection

This is the algebra and byte-layout part of the D1 adapter. It uses
the same AdjoinRoot coefficient read as CP74 RootWord (we do not
redefine the output meaning). The FileCall still has to be connected
to the real descriptor and timed stream transitions.
-/
namespace SharpETH.Compact
open scoped BigOperators Polynomial
open Polynomial

theorem read_all_jet_reconstruct (p ell : ℕ) (x : Jet p ell) :
    takeJet p ell (∑ i : Fin ell, monomial i.val (readJet p ell i x)) = x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [readJet,AdjoinRoot.modByMonicHom_mk]
  rw [sum_modByMonic_coeff (monic_X_pow ell) (degree_X_pow_le ell)]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow ell) (AdjoinRoot.mk _ P)

theorem reduceCoeff_val {p q : ℕ} (hp : p ≤ q) (x : Coeff q) :
    (reduceCoeff hp x).val = x.val % 2^p := by
  letI : NeZero (2^q : ℕ) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
  rw [reduceCoeff,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

theorem take_lowBits (k n y : ℕ) (h : k ≤ n) :
    (lowBits n y).take k = lowBits k y := by
  induction k generalizing n y with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [lowBits,List.take_succ_cons]
      rw [ih n (y/2) (Nat.le_of_succ_le_succ h)]

theorem reduce_sum_entries {A : Type} [Fintype A] {p q : ℕ} (hp : p ≤ q)
    (ell : ℕ) (x : A → Jet q ell) :
    reduceCoeff hp (coeffSum q ell (∑ a, x a)) =
    ∑ a, ∑ j : Fin ell, reduceCoeff hp (readJet q ell j (x a)) := by
  change (reduceCoeff hp) (coeffSumAdd q ell (∑ a, x a)) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (reduceCoeff hp) (∑ j : Fin ell, readJet q ell j (x a)) = _
  rw [map_sum]

#print axioms read_all_jet_reconstruct
#print axioms reduceCoeff_val
#print axioms take_lowBits
#print axioms reduce_sum_entries
end SharpETH.Compact
