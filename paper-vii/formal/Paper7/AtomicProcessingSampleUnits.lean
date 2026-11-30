import Paper7.FinitePrecisionProductEvaluation

/-! Preprocessing a supplied signed point table uses actual coordinate scans,
signed halving and fixed-width arithmetic. Each separating factor costs at
most B+1 bits of denominator, including the opposite endpoints ±2^B. -/
namespace Paper7.AtomicProcessing.Sample
open FinitePrecision ProductContraction

def axis {n r : ℕ} (raw : Fin n → Fin r → ℤ) (i j : Fin n) : Option (Fin r) :=
  (List.finRange r).find? (fun a => decide (raw i a≠raw j a))

theorem axis_of_distinct {n r : ℕ} (raw : Fin n → Fin r → ℤ) (i j : Fin n) (diff : raw i≠raw j) :
    ∃a, axis raw i j=some a ∧ raw i a≠raw j a := by
  cases h : axis raw i j with
  | some a =>
    have key := List.find?_some (p:=fun a : Fin r => decide (raw i a≠raw j a)) h
    exact ⟨a,rfl,of_decide_eq_true key⟩
  | none =>
    apply False.elim (diff _)
    funext a
    have no := List.find?_eq_none.mp h a (List.mem_finRange a)
    simpa using no

def splitOdd : ℕ → ℤ → ℕ × ℤ
  | 0,z => (0,z)
  | b+1,z => if z%2=0 then
      let q := splitOdd b (z/2)
      (q.1+1,q.2)
    else (0,z)

theorem split_value (b : ℕ) (z : ℤ) :
    (splitOdd b z).1≤b ∧ z=2^((splitOdd b z).1)*(splitOdd b z).2 := by
  induction b generalizing z with
  | zero => simp [splitOdd]
  | succ b ih =>
    by_cases h : z%2=0
    · obtain ⟨le,eq⟩ := ih (z/2)
      simp only [splitOdd,h,↓reduceIte,pow_succ]
      exact ⟨by omega,by rw [mul_right_comm,←eq]; omega⟩
    · simp [splitOdd,h]

theorem split_odd (b : ℕ) (z : ℤ) (nz : z≠0) (lo : -((2:ℤ)^b)≤z) (hi : z≤2^b) :
    Odd (splitOdd b z).2 := by
  induction b generalizing z with
  | zero =>
    simp only [pow_zero] at lo hi
    rcases (show z= -1 ∨ z=1 by omega) with e|e <;> simp [splitOdd,e]
  | succ b ih =>
    rw [splitOdd]
    by_cases h : z%2=0
    · rw [if_pos h]; simp only
      rw [pow_succ] at lo hi
      exact ih _ (by omega) (by omega) (by omega)
    · rw [if_neg h]; exact Int.odd_iff.mpr (by omega)

def unitCoefficient (b H : ℕ) (z : ℤ) : Word H :=
  let q := splitOdd b z
  (2:Word H)^(b-q.1) * geometric (1-(q.2:Word H)) H

theorem unit_value (b H : ℕ) (z : ℤ) (nz : z≠0) (lo : -((2:ℤ)^b)≤z) (hi : z≤2^b) :
    unitCoefficient b H z*(z:Word H)=(2:Word H)^b := by
  let q := splitOdd b z
  obtain ⟨hv,compat⟩ := split_value b z
  change z=(2:ℤ)^q.1*q.2 at compat
  have hu : Odd q.2 := split_odd b z nz lo hi
  have inverse : (q.2:Word H)*geometric (1-(q.2:Word H)) H=1 := by
    have cong := (ZMod.intCast_eq_intCast_iff _ _ (2^H)).mpr
      (show q.2*geometric (1-q.2) H≡1 [ZMOD ((2^H:ℕ):ℤ)] by simpa using inverse_at_precision q.2 hu H)
    have hm := geometric_map (Int.castRingHom (Word H)) (1-q.2) H
    simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_one] at hm
    simpa only [Int.cast_mul,Int.cast_one,hm] using cong
  change (2:Word H)^(b-q.1)*geometric (1-(q.2:Word H)) H*(z:Word H)=_
  conv_lhs => arg 2; rw [compat]
  push_cast
  calc
    _ = ((2:Word H)^(b-q.1)*2^q.1)*((q.2:Word H)*geometric (1-(q.2:Word H)) H) := by ring
    _ = _ := by rw [inverse,mul_one,←pow_add,Nat.sub_add_cancel hv]

end Paper7.AtomicProcessing.Sample
