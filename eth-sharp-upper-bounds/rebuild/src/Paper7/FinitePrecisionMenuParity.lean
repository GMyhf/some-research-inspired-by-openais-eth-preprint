import Paper7.FinitePrecisionSelectedRecurrence

/-! Coefficientwise parity of the real complete-grid Cauchy polynomial.
The surviving numerical entry is the unwrapped physical shift. -/

namespace Paper7.MenuParity

open FinitePrecision NativeCauchy NativePackets NativeTiles ModeLabels SelectedRows Polynomial
open scoped Polynomial BigOperators

variable {m a B:ℕ} {R:Type} [CommRing R]

theorem odd_int_of_two (ht:(2:R)=0) (z:ℤ) (hz:Odd z) : (z:R)=1 := by
  obtain ⟨k,h⟩:=hz
  rw [h]
  push_cast
  rw [ht,zero_mul,zero_add]

theorem even_nat_of_two (ht:(2:R)=0) (z:ℕ) (hz:2∣z) : (z:R)=0 := by
  obtain ⟨k,rfl⟩:=hz
  push_cast
  rw [ht,zero_mul]

theorem kernel_of_two (two:(2:R)=0) (center t i:Word m) :
    localKernel R center t i=if t=i then 1 else 0 := by
  classical
  rw [localKernel,odd_int_of_two two _ (denominator_odd_part _),Ring.inverse_one,map_one,one_mul]
  by_cases ht:t=i
  · subst i
    have hs:NativeCauchy.slope t t=1:=by rw [NativeCauchy.slope,content_self,Nat.div_self (Nat.two_pow_pos _)]
    rw [hs,Nat.cast_one,map_one,one_mul,if_pos rfl]
    apply Finset.prod_eq_one
    intro q hq
    have e:t≠q:=(Finset.mem_erase.mp hq).1.symm
    rw [NativeCauchy.factor,odd_int_of_two two _ (oddGap_odd e),even_nat_of_two two _ (slope_even e),map_one,map_zero,zero_mul,add_zero]
  · rw [if_neg ht,even_nat_of_two two _ (slope_even ht),map_zero,zero_mul]

theorem entry_of_two (two:(2:R)=0) (G:Layout a B) (t:Word (a+1)) (v:R) (p:Fin B) (i:Fin (G.rows p)) (j:Fin (G.cols p)) :
    weights G t v p i j=
      if node (origin a) t=(G.colSlot p j).val-(G.rowSlot p i).val then 1 else 0 := by
  have eq:t=address G i j ↔ node (origin a) t=(G.colSlot p j).val-(G.rowSlot p i).val := by
    rw [←address_gap G i j]
    constructor
    · exact congrArg _
    · intro h
      apply ZMod.val_injective
      unfold node gap at h
      omega
  change probe R (origin a) t _ v=_
  rw [probe_eval,kernel_of_two two]
  by_cases same:t=address G i j
  · rw [if_pos same,if_pos (eq.mp same),eval_one]
  · rw [if_neg same,if_neg (fun h=>same (eq.mpr h)),eval_zero]

variable [CharP R 2]

theorem odd_int (z:ℤ) (hz:Odd z) : (z:R)=1 :=
  odd_int_of_two (by exact_mod_cast CharP.cast_eq_zero R 2) z hz

theorem even_nat (z:ℕ) (hz:2∣z) : (z:R)=0 :=
  even_nat_of_two (by exact_mod_cast CharP.cast_eq_zero R 2) z hz

theorem kernel (center t i:Word m) :
    localKernel R center t i=if t=i then 1 else 0 :=
  kernel_of_two (by exact_mod_cast CharP.cast_eq_zero R 2) center t i

theorem entry (G:Layout a B) (t:Word (a+1)) (v:R) (p:Fin B) (i:Fin (G.rows p)) (j:Fin (G.cols p)) :
    weights G t v p i j=if node (origin a) t=(G.colSlot p j).val-(G.rowSlot p i).val then 1 else 0 :=
  entry_of_two (by exact_mod_cast CharP.cast_eq_zero R 2) G t v p i j

#print axioms kernel
#print axioms entry
end Paper7.MenuParity
