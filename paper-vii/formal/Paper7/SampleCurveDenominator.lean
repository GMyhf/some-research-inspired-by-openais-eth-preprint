import Paper7.SampleCurveNodes
import Paper7.FinitePrecisionPromisePID
import Mathlib.Data.Int.NatAbs

/-! Retain signs in the actual divided-difference denominator and normalize it
by its dyadic order in the original coefficient ring. -/

namespace Paper7.SampleCurve

open Finset
open TruncatedProbeMenu (Base)
open scoped BigOperators

def denominator (S : Finset ℕ) (x : ℕ) : ℤ := ∏ y ∈ S.erase x, ((x:ℤ)-(y:ℤ))

theorem denominator_ne (S : Finset ℕ) (x : ℕ) : denominator S x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro y hy h
  exact (mem_erase.mp hy).1 (Nat.cast_injective (R:=ℤ) (sub_eq_zero.mp h).symm)

theorem denominator_layers {S : Finset ℕ} {m x : ℕ} (hx : x ∈ S) (hb : ∀y ∈ S, y ≤ m) :
    (denominator S x).natAbs.factorization 2 =
      ∑ v ∈ Ico 1 (m+1), ((S.erase x).filter fun y => 2^v ∣ gap x y).card := by
  classical
  have hprod : (denominator S x).natAbs = ∏y ∈ S.erase x, gap x y :=
    map_prod Int.natAbsHom _ _
  have hn {y} (hy : y ∈ S.erase x) : 0 < gap x y := by
    apply Nat.pos_of_ne_zero
    apply Int.natAbs_ne_zero.mpr
    exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hy).1.symm)
  rw [hprod,Nat.factorization_prod_apply (fun _ hy => (hn hy).ne')]
  calc
    _ = ∑ y ∈ S.erase x, ∑v ∈ Ico 1 (m+1), if 2^v ∣ gap x y then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro y hy
      apply layers (hn hy)
      unfold gap
      rcases le_total y x with h|h
      · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
        exact (Nat.sub_le _ _).trans (hb _ hx)
      · rw [Int.natAbs_natCast_sub_natCast_of_le h]
        exact (Nat.sub_le _ _).trans (hb _ (mem_erase.mp hy).2)
    _ = _ := by rw [sum_comm];simp

theorem denominator_le {S : Finset ℕ} {m x : ℕ} (hx : x ∈ S) (hb : ∀y ∈ S, y ≤ m) :
    (denominator S x).natAbs.factorization 2 ≤ price m m (S.card-1) := by
  rw [denominator_layers hx hb]
  apply sum_le_sum
  intro v _
  apply le_min
  · exact (card_filter_le ..).trans_eq (card_erase_of_mem hx)
  · exact neighbors hx hb

theorem denominator_at_endpoint {m k : ℕ} {T : Finset ℕ} (hT : T ⊆ range m)
    (counts : ∀v : ℕ,(T.filter fun x => 2^v ∣ m-x).card = min k (m/2^v)) :
    (denominator (insert m T) m).natAbs.factorization 2 = price m m k := by
  classical
  have hb (y : ℕ) (hy : y ∈ insert m T) : y ≤ m := by
    rcases mem_insert.mp hy with rfl | yh
    · rfl
    · exact (mem_range.mp (hT yh)).le
  rw [denominator_layers (mem_insert_self m T) hb]
  apply sum_congr rfl
  intro v _
  have hm : m ∉ T := fun h => (Nat.lt_irrefl _) (mem_range.mp (hT h))
  rw [erase_insert hm,← counts v]
  congr 1
  apply filter_congr
  intro y hy
  rw [gap,Int.natAbs_natCast_sub_natCast_of_ge (mem_range.mp (hT hy)).le]

/-- All scaled reciprocal denominators are integral, and every maximal-order
one is an actual unit. -/
theorem weights {S : Finset ℕ} {D : ℕ}
    (bound : ∀x∈S,(denominator S x).natAbs.factorization 2 ≤ D) :
    ∃ w : ℕ → Base, (∀x∈S,w x * ((denominator S x : ℤ):Base) = 2^D) ∧
      ∀x∈S,(denominator S x).natAbs.factorization 2 = D → IsUnit (w x) := by
  classical
  have hu (x : ℕ) := PromisePrecision.int_power_associated (denominator S x) (denominator_ne S x)
  choose u eu using hu
  let t (x : ℕ) := (denominator S x).natAbs.factorization 2
  let w (x:ℕ) : Base := 2^(D-t x) * (↑((u x)⁻¹) : Base)
  refine ⟨w,fun x hx => ?_,fun x _ he => ?_⟩
  · have e := eu x
    change (2:Base)^(t x) * (↑(u x):Base) = _ at e
    rw [← e]
    calc
      _ = 2^(D-t x) * 2^(t x) * ((↑((u x)⁻¹):Base) * (↑(u x):Base)) := by dsimp only [w];ring
      _ = _ := by rw [Units.inv_mul,mul_one,← pow_add,Nat.sub_add_cancel (bound x hx)]
  · change t x = D at he
    simpa only [w,he,Nat.sub_self,pow_zero,one_mul] using ((u x)⁻¹).isUnit

#print axioms weights

end Paper7.SampleCurve
