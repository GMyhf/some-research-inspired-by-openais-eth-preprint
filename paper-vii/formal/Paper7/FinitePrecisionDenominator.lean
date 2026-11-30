import Paper7.FinitePrecisionRadixSharp
import Mathlib.Algebra.BigOperators.Intervals

/-! Exact loss at each individual interpolation node, including interior
nodes. The two factors count equal digits to its left and its right. -/

namespace Paper7.RadixGrid

open scoped BigOperators

private theorem reflect_digits (q H i t j : ℕ) (hj : j<t) :
    commonDigits q H i (i+1+j)=commonDigits q H t (t-1-j) := by
  unfold commonDigits
  apply Finset.sum_congr rfl
  intro h _
  let M := q^(h+1)
  have he : i % M = (i+1+j)%M ↔ t%M = (t-1-j)%M := by
    change i≡i+1+j [MOD M] ↔ t≡t-1-j [MOD M]
    rw [Nat.modEq_iff_dvd,Nat.modEq_iff_dvd]
    have h1 : ((i+1+j : ℕ) : ℤ)-(i:ℤ)=1+(j:ℤ) := by omega
    have h2 : ((t-1-j : ℕ) : ℤ)-(t:ℤ)=-(1+(j:ℤ)) := by omega
    rw [h1,h2,dvd_neg]
  change (if i%M=(i+1+j)%M then _ else _)=(if t%M=(t-1-j)%M then _ else _)
  simp only [he]

theorem denominator_exponent_exact (q H k : ℕ) (hq : 1<q) (i : Fin (k+1)) :
    (∑ j∈Finset.univ.erase i,commonDigits q H i j)=floorLoss q H i+floorLoss q H (k-i) := by
  classical
  have hi := i.isLt
  let t := k-i.val
  have ht : i.val+1+t=k+1 := by dsimp [t];omega
  have href : (∑j∈Finset.range t,commonDigits q H i (i.val+1+j))=floorLoss q H t := by
    calc
      _ = ∑j∈Finset.range t,commonDigits q H t (t-1-j) :=
        Finset.sum_congr rfl (fun j hj=> reflect_digits _ _ _ _ _ (Finset.mem_range.mp hj))
      _ = ∑j∈Finset.range t,commonDigits q H t j := Finset.sum_range_reflect _ _
      _ = _ := final_coverage q H t hq
  have hseg := Finset.sum_range_add (fun j=>commonDigits q H i j) (i.val+1) t
  rw [ht,Finset.sum_range_succ (f := fun j=>commonDigits q H i j) (i.val),final_coverage q H _ hq,href] at hseg
  have ht' := Finset.sum_erase_add Finset.univ (fun j : Fin (k+1)=>commonDigits q H i j)
    (Finset.mem_univ i)
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>commonDigits q H i j),hseg] at ht'
  change (∑ j∈Finset.univ.erase i,commonDigits q H i j)+commonDigits q H i i = (floorLoss q H i+commonDigits q H i i)+floorLoss q H t at ht'
  change _=floorLoss q H i+floorLoss q H t
  omega

theorem denominator_associated_exact {R : Type*} [CommRing R] [IsLocalRing R]
    (q k : ℕ) (hq : 1<q) (π : R) (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R)
    (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun i=>IsLocalRing.residue R (digit i))) (i : Fin (k+1)) :
    Associated (ScaledGridTransfer.denominator (fun j : Fin (k+1)=>node q hq π digit j) i)
      (π^(factorialLoss q i+factorialLoss q (k-i))) := by
  classical
  have hlt : k+1≤q^(k+1) :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hq _)
  have ha := Associated.prod (Finset.univ.erase i)
    (fun j : Fin (k+1)=>node q hq π digit i-node q hq π digit j)
    (fun j=>π^(commonDigits q (k+1) i j)) (fun j hj=>
      difference_associated q hq π hπ digit h0 hsep (k+1) i j (i.isLt.trans_le hlt)
        (j.isLt.trans_le hlt) (fun he=>(Finset.mem_erase.mp hj).1 (Fin.ext he.symm)))
  rw [Finset.prod_pow_eq_pow_sum,denominator_exponent_exact q (k+1) k hq i,
    floorLoss_stable q hq _ _ (by have := i.isLt;omega),
    floorLoss_stable q hq _ _ (by omega)] at ha
  exact ha

#print axioms denominator_exponent_exact
#print axioms denominator_associated_exact

end Paper7.RadixGrid
