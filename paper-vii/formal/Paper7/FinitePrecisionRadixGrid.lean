import ScaledGridTransfer
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Card

/-! Digit nodes for arbitrary finite residue alphabets in a local domain.
The scalar input is precisely the freely chosen system of representatives.
The denominator exponent is derived from the first differing digit and the
count of a residue class in a finite interval. -/

namespace Paper7.RadixGrid

open scoped BigOperators

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

def digitIndex (q : ℕ) (hq : 1 < q) (n : ℕ) : Fin q := ⟨n%q,Nat.mod_lt _ (by omega)⟩

def node (q : ℕ) (hq : 1<q) (π : R) (digit : Fin q → R) (n : ℕ) : R :=
  if _hz : n=0 then 0 else digit (digitIndex q hq n) + π*node q hq π digit (n/q)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hz) hq

omit [IsDomain R] [IsLocalRing R] in
theorem node_unfold (q : ℕ) (hq : 1<q) (π : R) (digit : Fin q → R)
    (h0 : digit (digitIndex q hq 0)=0) (n : ℕ) :
    node q hq π digit n = digit (digitIndex q hq n) + π*node q hq π digit (n/q) := by
  by_cases hn : n=0
  · subst n
    simp [node,h0]
  · rw [node, dif_neg hn]

def commonDigits (q H i j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range H, if i%q^(t+1)=j%q^(t+1) then 1 else 0

def floorLoss (q H k : ℕ) : ℕ := ∑ t ∈ Finset.range H, k/q^(t+1)

def factorialLoss (q k : ℕ) : ℕ := floorLoss q (k+1) k

private theorem same_radix_block (q d i j : ℕ) :
    i%(q*d)=j%(q*d) ↔ i%q=j%q ∧ (i/q)%d=(j/q)%d := by
  constructor
  · intro h
    exact ⟨by simpa only [Nat.mod_mul_right_mod] using congrArg (· % q) h,
      by simpa only [Nat.mod_mul_right_div_self] using congrArg (· / q) h⟩
  · rintro ⟨h,l⟩
    rw [Nat.mod_mul,Nat.mod_mul,h,l]

private theorem commonDigits_succ (q H i j : ℕ) : commonDigits q (H+1) i j =
    if i%q=j%q then commonDigits q H (i/q) (j/q)+1 else 0 := by
  unfold commonDigits
  rw [Finset.sum_range_succ']
  simp only [zero_add,pow_one,pow_succ' q (_+1),same_radix_block]
  by_cases h : i%q=j%q <;> simp [h]

omit [IsDomain R] in
/-- All possible digit-node differences associate to the exact uniformizer
power fixed by their common low digits. No denominator data are assumed. -/
theorem difference_associated (q : ℕ) (hq : 1<q) (π : R)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q → R)
    (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d))) :
    ∀ H i j : ℕ, i < q^H → j < q^H → i≠j →
      Associated (node q hq π digit i-node q hq π digit j) (π^(commonDigits q H i j)) := by
  intro H
  induction H with
  | zero =>
    intro i j hi hj hij
    simp only [pow_zero] at hi hj
    omega
  | succ H ih =>
    intro i j hi hj hij
    have hie := node_unfold q hq π digit h0 i
    have hje := node_unfold q hq π digit h0 j
    rw [hie,hje,commonDigits_succ]
    by_cases h : i%q=j%q
    · have hdi : digitIndex q hq i = digitIndex q hq j := Fin.ext h
      have hiq : i/q < q^H := (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr (by simpa only [pow_succ] using hi)
      have hjq : j/q < q^H := (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr (by simpa only [pow_succ] using hj)
      have hne : i/q≠j/q := by
        intro e
        apply hij
        calc i = i%q + q*(i/q) := (Nat.mod_add_div _ _).symm
             _ = j%q + q*(j/q) := by rw [h,e]
             _ = j := Nat.mod_add_div _ _
      rw [if_pos h,hdi,add_sub_add_left_eq_sub,← mul_sub,pow_succ']
      exact (Associated.refl π).mul_mul (ih _ _ hiq hjq hne)
    · rw [if_neg h,pow_zero,associated_one_iff_isUnit,← IsLocalRing.residue_ne_zero_iff_isUnit]
      simpa only [map_sub,map_add,map_mul,hπ,zero_mul,add_zero,sub_ne_zero] using
        (show IsLocalRing.residue R (digit (digitIndex q hq i)) ≠
          IsLocalRing.residue R (digit (digitIndex q hq j)) from fun ht => h (congrArg Fin.val (hsep ht)))

private theorem in_class_bound (k M : ℕ) (i : Fin (k+1)) :
    (∑ j ∈ Finset.univ.erase i, if i.val%M=j.val%M then 1 else 0) ≤ k/M := by
  classical
  let P (j : Fin (k+1)) := i.val%M=j.val%M
  let S := Finset.univ.filter P
  have hcount : S.card ≤ (Finset.range (k/M+1)).card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin (k+1) => j.val/M)
    · intro j _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ j.isLt)))
    · intro u hu v hv hh
      have hres : u.val%M=v.val%M := (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2
      apply Fin.ext
      calc u.val = u.val%M + M*(u.val/M) := (Nat.mod_add_div _ _).symm
           _ = v.val%M + M*(v.val/M) := by rw [hres,show u.val/M=v.val/M from hh]
           _ = v.val := Nat.mod_add_div _ _
  have hs := Finset.sum_erase_add Finset.univ (fun j : Fin (k+1) => if P j then 1 else 0) (Finset.mem_univ i)
  change (∑ j ∈ Finset.univ.erase i, if P j then 1 else 0) ≤ k/M
  have hpi : P i := rfl
  simp only [if_pos hpi] at hs
  rw [← Finset.card_filter P Finset.univ] at hs
  change _ + 1 = S.card at hs
  rw [Finset.card_range] at hcount
  omega

theorem denominator_exponent_le (q H k : ℕ) (i : Fin (k+1)) :
    (∑ j ∈ Finset.univ.erase i, commonDigits q H i j) ≤ floorLoss q H k := by
  simp only [commonDigits,floorLoss]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun t _ => in_class_bound _ _ i)

omit [IsDomain R] in
theorem denominator_dvd (q k : ℕ) (hq : 1<q) (π : R) (hπ : IsLocalRing.residue R π=0)
    (digit : Fin q → R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d))) (i : Fin (k+1)) :
    ScaledGridTransfer.denominator (fun j : Fin (k+1) => node q hq π digit j) i ∣ π^(factorialLoss q k) := by
  classical
  have hlt : k+1 ≤ q^(k+1) :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hq _)
  have ha := Associated.prod (Finset.univ.erase i)
    (fun j : Fin (k+1) => node q hq π digit i - node q hq π digit j)
    (fun j => π^(commonDigits q (k+1) i j)) (fun j hj =>
      difference_associated q hq π hπ digit h0 hsep (k+1) i j (i.isLt.trans_le hlt)
        (j.isLt.trans_le hlt) (fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he.symm)))
  rw [Finset.prod_pow_eq_pow_sum] at ha
  exact ha.dvd.trans (pow_dvd_pow π (denominator_exponent_le q (k+1) k i))

/-- Coefficient extraction from the actual digit-generated weighted box,
at its explicit factorial precision threshold and without a degree bound. -/
theorem extract_coefficient {I : Type*} [Fintype I] (α : I →₀ ℕ) (q : ℕ) (hq : 1<q)
    (π : R) (hπ0 : π≠0) (hπ : IsLocalRing.residue R π=0) (digit : Fin q → R)
    (h0 : digit (digitIndex q hq 0)=0) (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d)))
    (b p : ℕ) (hb : 0<b) (hp : (∑ i, factorialLoss q (α i))+b*(∑ i,α i)+1 ≤ p)
    (F G : MvPolynomial I R)
    (heq : ∀ u : (i:I) → Fin (α i+1), π^p ∣
      MvPolynomial.eval (fun i => π^b*node q hq π digit (u i)) F -
        MvPolynomial.eval (fun i => π^b*node q hq π digit (u i)) G) :
    π ∣ F.coeff α - G.coeff α := by
  apply ScaledGridTransfer.coefficient_from_box α (fun _ j => node q hq π digit j) _ π hπ0 b hb
    (fun i => factorialLoss q (α i)) (fun i j => denominator_dvd q (α i) hq π hπ digit h0 hsep j)
    p hp F G heq
  intro i u v he
  by_contra hne
  have hlt : α i+1 ≤ q^(α i+1) :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hq _)
  have ha := difference_associated q hq π hπ digit h0 hsep (α i+1) u.val v.val
    (u.isLt.trans_le hlt) (v.isLt.trans_le hlt) (fun ht => hne (Fin.ext ht))
  change node q hq π digit u = node q hq π digit v at he
  rw [he,sub_self] at ha
  exact (pow_ne_zero _ hπ0) (ha.eq_zero_iff.mp rfl)

#print axioms difference_associated
#print axioms denominator_exponent_le
#print axioms denominator_dvd
#print axioms extract_coefficient

end Paper7.RadixGrid
