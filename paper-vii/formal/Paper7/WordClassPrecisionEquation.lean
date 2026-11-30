import Paper7.WordClassPrecision
import Mathlib.Data.Nat.Prime.Basic

namespace Paper7.WordClass.Dynamic

open WordSimulation WordSimulation.Division

theorem lift_solutions {A D Q k w v : ℕ} (cap : k≤w) (fits : v≤k)
    (factor : 2^v ∣ D) (odd : Odd (D/2^v)) (sol : D*Q ≡ A [MOD 2^w]) :
    ∀r : ℕ,r<2^(k-v) → (D*r ≡ A [MOD 2^k] ↔ r=Q%2^(k-v)) := by
  let S:=2^v
  let M:=2^(k-v)
  let E:=D/S
  have Dval : S*E=D := Nat.mul_div_cancel' factor
  have size : S*M=2^k := by dsimp only [S,M];rw [←pow_add];congr 1;omega
  have solution := sol.of_dvd (pow_dvd_pow 2 cap)
  have can : D*(Q%M) ≡ A [MOD 2^k] := by
    apply Nat.ModEq.trans _ solution
    have h:=((Nat.mod_modEq Q M).mul_left E).mul_left' S
    simpa only [←Nat.mul_assoc,Dval,size] using h
  intro r small
  constructor
  · intro hit
    have both:=hit.trans can.symm
    rw [←Dval,←size,Nat.mul_assoc,Nat.mul_assoc] at both
    have shortened:=Nat.ModEq.mul_left_cancel' (by dsimp [S];positivity : S≠0) both
    have co : Nat.Coprime M E := odd.coprime_two_left.pow_left _
    exact (Nat.ModEq.cancel_left_of_coprime co shortened).eq_of_lt_of_lt small (Nat.mod_lt _ (by dsimp [M];positivity))
  · intro eq
    exact eq ▸ can

theorem exact_current (num den tags : Fin w→I) (a : I→Bool) (v : Fin w) (k : ℕ)
    (capacity : k≤w) (mask : ∀i : Fin w,a (tags i)=decide (i.val<k))
    (zeroExtended : ∀i : Fin w, k ≤ i.val → a (den i)=false)
    (hv : a (den v)=true ∧ clearBelow (a ∘ den) v) :
    let A:=(bitWord (a ∘ num)).toNat
    let D:=(bitWord (a ∘ den)).toNat
    let Q:=(word num den tags a).toNat
    v.val<k ∧ Q<2^(k-v.val) ∧
    ((program num den tags).run a .valid=true ↔ ∃r : ℕ,D*r ≡ A [MOD 2^k]) ∧
    ((program num den tags).run a .valid=true →
      ∀r,r<2^(k-v.val) → (D*r ≡ A [MOD 2^k] ↔ r=Q)) := by
  have range : v.val<k := by
    by_contra! ge
    have err:=zeroExtended v ge
    simp [hv.1] at err
  have divD := (clearBelow_iff (a ∘ den) v).mp hv.2
  have odd : Odd ((bitWord (a ∘ den)).toNat/2^v.val) := by
    apply Nat.odd_iff.mpr
    simpa only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] using odd_after_shift (a ∘ den) v hv.1
  obtain ⟨divA,_,full⟩:=exact_division num den a v hv
  rw [(ports num den tags a v hv k capacity mask).1,representative num den tags a v hv k capacity mask]
  refine ⟨range,Nat.mod_lt _ (by positivity),?_,?_⟩
  · constructor
    · intro valid
      exact ⟨(returned num den a).toNat,(full valid).1.of_dvd (pow_dvd_pow 2 capacity)⟩
    · rintro ⟨r,e⟩
      apply divA.mpr
      have modv:=e.of_dvd (pow_dvd_pow 2 range.le)
      exact Nat.modEq_zero_iff_dvd.mp (modv.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left divD r)))
  · intro valid
    exact lift_solutions capacity range.le divD odd (full valid).1

end Paper7.WordClass.Dynamic
#print axioms Paper7.WordClass.Dynamic.exact_current
