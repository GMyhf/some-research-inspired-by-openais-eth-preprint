import Paper7.FinitePrecisionRadixGrid
import Mathlib.Data.Nat.ModEq

/-! Sharp factorial loss on the complete scaled ball. The digit system is
assumed to represent every residue modulo the actual uniformizer. -/

namespace Paper7.RadixGrid

open scoped BigOperators

theorem floorLoss_stable (q : ℕ) (hq : 1<q) (k H : ℕ) (hH : k+1 ≤ H) :
    floorLoss q H k = factorialLoss q k := by
  symm
  apply Finset.sum_subset (Finset.range_mono hH)
  intro t _ ht
  have hkt : k < t+1 := by simp only [Finset.mem_range,not_lt] at ht; omega
  have hbig : t+1 < q^(t+1) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq _)
  exact Nat.div_eq_of_lt (hkt.trans hbig)

theorem factorialLoss_superadd (q : ℕ) (hq : 1<q) (k l : ℕ) :
    factorialLoss q k + factorialLoss q l ≤ factorialLoss q (k+l) := by
  let H := k+l+1
  rw [← floorLoss_stable q hq k H (by dsimp [H]; omega),
    ← floorLoss_stable q hq l H (by dsimp [H]; omega)]
  change (∑ t ∈ Finset.range H, k/q^(t+1)) + (∑ t ∈ Finset.range H, l/q^(t+1)) ≤ _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun t _ => Nat.add_div_le_add_div _ _ _)

theorem sum_factorialLoss {I : Type*} [Fintype I] (q : ℕ) (hq : 1<q) (f : I→ℕ) :
    (∑ i, factorialLoss q (f i)) ≤ factorialLoss q (∑ i, f i) := by
  classical
  have h (S : Finset I) : (∑ i ∈ S, factorialLoss q (f i)) ≤ factorialLoss q (∑ i ∈ S, f i) := by
    induction S using Finset.induction_on with
    | empty => simp [factorialLoss,floorLoss]
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (Nat.add_le_add_left ih _).trans (factorialLoss_superadd q hq _ _)
  exact h Finset.univ

private theorem lower_class (k M a : ℕ) (hM : 0<M) :
    k/M ≤ ∑ j ∈ Finset.range k, if a%M=j%M then 1 else 0 := by
  classical
  let S := (Finset.range k).filter (fun j => a%M=j%M)
  have hc : (Finset.range (k/M)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun t => a%M+M*t)
    · intro t ht
      have ht' := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
      have hh := Nat.mul_le_mul_left M ht'
      rw [Nat.mul_succ] at hh
      have hmul := Nat.mul_div_le k M
      have ha := Nat.mod_lt a hM
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change a%M+M*t<k; omega),?_⟩
      simp
    · intro u _ v _ he
      change a%M+M*u=a%M+M*v at he
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel he)
  simpa only [Finset.card_range,S,Finset.card_filter] using hc

theorem coverage_sum (q H k a : ℕ) (hq : 1<q) :
    floorLoss q H k ≤ ∑ j ∈ Finset.range k, commonDigits q H a j := by
  simp only [floorLoss, commonDigits]
  rw [Finset.sum_comm (s := Finset.range k)]
  exact Finset.sum_le_sum (fun _ _ => lower_class _ _ _ (by positivity))

theorem final_coverage (q H k : ℕ) (hq : 1<q) :
    (∑ j ∈ Finset.range k, commonDigits q H k j) = floorLoss q H k := by
  apply le_antisymm _ (coverage_sum _ _ _ _ hq)
  let i : Fin (k+1) := ⟨k,Nat.lt_succ_self _⟩
  have he := Finset.sum_erase_add Finset.univ (fun j : Fin (k+1) => commonDigits q H k j)
    (Finset.mem_univ i)
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => commonDigits q H k j), Finset.sum_range_succ] at he
  have hident : (∑ j ∈ Finset.univ.erase i, commonDigits q H i j) =
      ∑ j ∈ Finset.range k, commonDigits q H k j := by
    exact Nat.add_right_cancel he
  rw [← hident]
  exact denominator_exponent_le q H k i

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

omit [IsDomain R] [IsLocalRing R] in
theorem approximate_by_node (q : ℕ) (hq : 1<q) (π : R) (digit : Fin q→R)
    (h0 : digit (digitIndex q hq 0)=0) (hcover : ∀ z : R, ∃ t, π ∣ z-digit t) :
    ∀ H : ℕ, ∀ z : R, ∃ a < q^H, π^H ∣ z-node q hq π digit a := by
  intro H
  induction H with
  | zero => exact fun z => ⟨0, by simp, by simp⟩
  | succ H ih =>
    intro z
    obtain ⟨t,v,hv⟩ := hcover z
    obtain ⟨a,ha,w,hw⟩ := ih v
    have hq0 : 0<q := by omega
    have ht := t.isLt
    have hlt : t.val+q*a<q^(H+1) := by
      rw [pow_succ']
      have hb := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ha)
      rw [Nat.mul_succ] at hb
      omega
    refine ⟨t.val+q*a,hlt,w,?_⟩
    rw [node_unfold _ _ _ _ h0,show digitIndex q hq (t.val+q*a)=t by
      apply Fin.ext; simp [digitIndex,Nat.mod_eq_of_lt ht]]
    rw [Nat.add_mul_div_left _ _ hq0,Nat.div_eq_of_lt ht,zero_add,pow_succ']
    linear_combination hv + π*hw

def productAt (q : ℕ) (hq : 1<q) (π : R) (digit : Fin q→R) (k : ℕ) (z : R) : R :=
  ∏ j ∈ Finset.range k, (z-node q hq π digit j)

omit [IsDomain R] in
theorem ball_product_divisible (q : ℕ) (hq : 1<q) (π : R) (hπ : IsLocalRing.residue R π=0)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d)))
    (hcover : ∀ z : R, ∃ t, π ∣ z-digit t) (k : ℕ) (z : R) :
    π^(factorialLoss q k) ∣ productAt q hq π digit k z := by
  let H := k+1
  obtain ⟨a,ha,hz⟩ := approximate_by_node q hq π digit h0 hcover H z
  have hfull : k ≤ q^H := Nat.le_of_lt ((show k<k+1 by omega).trans_le
    (Nat.le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq _))))
  have per (j : ℕ) (hj : j<k) : π^(commonDigits q H a j) ∣ z-node q hq π digit j := by
    have hb : commonDigits q H a j ≤ H := by
      unfold commonDigits
      calc _ ≤ ∑ _ ∈ Finset.range H, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
           _ = _ := by simp
    have hfirst := (pow_dvd_pow π hb).trans hz
    by_cases he : a=j
    · simpa only [he] using hfirst
    · have hsecond := (difference_associated q hq π hπ digit h0 hsep H a j ha (hj.trans_le hfull) he).symm.dvd
      simpa only [sub_add_sub_cancel] using dvd_add hfirst hsecond
  have hp := Finset.prod_dvd_prod_of_dvd (fun j => π^commonDigits q H a j)
    (fun j => z-node q hq π digit j) (fun j hj => per j (Finset.mem_range.mp hj))
  rw [Finset.prod_pow_eq_pow_sum] at hp
  exact (pow_dvd_pow π (coverage_sum q H k a hq)).trans hp

omit [IsDomain R] in
theorem ball_product_at_node (q : ℕ) (hq : 1<q) (π : R) (hπ : IsLocalRing.residue R π=0)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d))) (k : ℕ) :
    Associated (productAt q hq π digit k (node q hq π digit k)) (π^(factorialLoss q k)) := by
  let H := k+1
  have hb : k < q^H := (show k<k+1 by omega).trans_le
    (Nat.le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq _)))
  have ha := Associated.prod (Finset.range k) (fun j => node q hq π digit k-node q hq π digit j)
    (fun j => π^(commonDigits q H k j)) (fun j hj =>
      difference_associated q hq π hπ digit h0 hsep H k j hb ((Finset.mem_range.mp hj).trans hb)
        (Finset.mem_range.mp hj).ne')
  rw [Finset.prod_pow_eq_pow_sum, final_coverage _ _ _ hq] at ha
  exact ha

#print axioms sum_factorialLoss
#print axioms approximate_by_node
#print axioms coverage_sum
#print axioms ball_product_divisible
#print axioms ball_product_at_node

end Paper7.RadixGrid
