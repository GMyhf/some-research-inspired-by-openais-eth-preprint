import NativeEscape
import Paper7.FinitePrecisionCreatedFactors
import Paper7.FinitePrecisionDenseTests
import Mathlib.RingTheory.Coprime.Lemmas

/-! A necessary precision for an everywhere-nonzero canonical table
factoring on individual Boolean ports. The explicit one/two contrasts
attain this guard. -/

namespace Paper7.BinaryDensity

open FinitePrecision ProductContraction CreatedFactors
open scoped BigOperators

variable {J:Type} [Fintype J] [DecidableEq J] {p b:ℕ}

theorem marginal_pair (T:(J→Bool)→ℤ) (i:J) : marginal T i false+marginal T i true=total T := by
  rw [marginal,marginal,←Finset.sum_add_distrib,total]
  apply Finset.sum_congr rfl
  intro x _
  cases x i <;> simp

theorem deep_entry (T:(J→Bool)→Word p) (v:Valid b T) (hk:0<Fintype.card J) :
    ∃x,(2:ℤ)^(Fintype.card J)∣normalize b T x := by
  let u:=normalize b T
  have h (i:J) : (marginal u i false + marginal u i true)%2=1 := by
    rw [marginal_pair]
    exact Int.odd_iff.mp v.odd
  obtain ⟨x,hx⟩:=NativeEscape.binary_density_guard (marginal u) h
  rw [int_identity u v.simple hk] at hx
  have hc:IsCoprime (2:ℤ) (total u) := by
    obtain ⟨k,hk'⟩:=v.odd
    refine ⟨-k,1,?_⟩
    change -k*2+1*total (normalize b T)=1
    rw [hk'];ring
  exact ⟨x,hc.pow.dvd_of_dvd_mul_left hx⟩

theorem necessary (T:(J→Bool)→Word p) (v:Valid b T) (hk:0<Fintype.card J) (dense:∀x,T x≠0) :
    b+Fintype.card J<p := by
  obtain ⟨x,hx⟩:=deep_entry T v hk
  by_contra! h
  apply dense x
  have hn : (2:ℕ)^(Fintype.card J)∣(T x).val/2^b := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [CreatedFactors.normalize,Nat.cast_pow,Nat.cast_ofNat] using hx
  have hbig:2^(b+Fintype.card J)∣(T x).val := by
    rw [pow_add,←Nat.mul_div_cancel' (v.divisible x)]
    exact Nat.mul_dvd_mul_left _ hn
  have hz:2^p∣(T x).val := (pow_dvd_pow 2 h).trans hbig
  rw [←ZMod.natCast_zmod_val (T x)]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hz

def binary (ρ x:J→Bool) : ℕ := ∏i,if x i=ρ i then 1 else 2

omit [DecidableEq J] in
theorem binary_pos (ρ x:J→Bool) : 0<binary ρ x := by
  apply Finset.prod_pos
  intro i _;split <;> decide

omit [DecidableEq J] in
theorem binary_le (ρ x:J→Bool) : binary ρ x≤2^Fintype.card J := by
  calc
    _≤∏_i:J,(2:ℕ) := Finset.prod_le_prod' (fun _ _=>by split <;> decide)
    _=_ := by simp

omit [DecidableEq J] in
theorem max_entry (ρ:J→Bool) : binary ρ (fun i=>!(ρ i))=2^Fintype.card J := by simp [binary]

theorem total_binary (ρ:J→Bool) : total (fun x=>(binary ρ x:ℤ))=3^Fintype.card J := by
  let f:=fun i:J=>fun b:Bool=>if b=ρ i then (1:ℤ) else 2
  have he: (fun x=>(binary ρ x:ℤ))=(fun x=>1*∏i,f i (x i)) := by
    funext x;simp [binary,f]
  rw [he,total_product]
  have h (i:J) : ∑v:Bool,f i v=3 := by cases h:ρ i <;> simp [f,h,Fintype.univ_bool]
  simp only [h,Finset.prod_const,Finset.card_univ,one_mul]

omit [DecidableEq J] in
theorem binary_pin (ρ x:J→Bool) : (binary ρ x:ZMod 2)=pin (ZMod 2) ρ x := by
  have h2:(2:ZMod 2)=0:=by decide
  simp only [binary,Nat.cast_prod,apply_ite,Nat.cast_one,Nat.cast_ofNat,h2]
  by_cases h:x=ρ
  · simp [pin,h]
  · obtain ⟨i,hi⟩:=Function.ne_iff.mp h
    rw [pin,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i);rw [if_neg hi]

def witness (p b:ℕ) (ρ x:J→Bool) : Word p := ((2^b*binary ρ x:ℕ):Word p)

omit [DecidableEq J] in
theorem witness_val (ρ x:J→Bool) (h:b+Fintype.card J<p) :
    (witness p b ρ x).val=2^b*binary ρ x := by
  rw [witness,ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  exact (Nat.mul_le_mul_left (2^b) (binary_le ρ x)).trans_lt (by rw [←pow_add];exact Nat.pow_lt_pow_right (by decide) h)

theorem witness_valid (ρ:J→Bool) (h:b+Fintype.card J<p) :
    Valid b (witness p b ρ) ∧ ∀x,witness p b ρ x≠0 := by
  have he (x:J→Bool): normalize b (witness p b ρ) x=(binary ρ x:ℤ) := by
    rw [CreatedFactors.normalize,witness_val ρ x h,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  constructor
  · constructor
    · intro x;rw [witness_val ρ x h];exact dvd_mul_right _ _
    · refine ⟨1,fun i v=>if v=ρ i then (1:ℚ) else 2,fun x=>?_⟩
      simp [he,binary]
    · change Odd (total (CreatedFactors.normalize b (witness p b ρ)))
      rw [show CreatedFactors.normalize b (witness p b ρ)=(fun x=>(binary ρ x:ℤ)) from funext he,total_binary]
      exact (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
  · intro x hx
    have e:=congrArg ZMod.val hx
    rw [witness_val ρ x h,ZMod.val_zero] at e
    exact (Nat.mul_pos (Nat.two_pow_pos _) (binary_pos ρ x)).ne' e

#print axioms necessary
#print axioms max_entry
#print axioms total_binary
#print axioms binary_pin
#print axioms witness_valid

end Paper7.BinaryDensity
