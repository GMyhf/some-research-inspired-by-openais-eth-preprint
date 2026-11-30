import Paper7.AlgebraFourierRows
import Paper7.AlgebraDistributedBit

/-! The mixed-modulus Fourier phase reads exactly the requested raw
bit of the original integer count. -/

namespace Paper7.FourierGroup

open scoped BigOperators

def widths {r : ℕ} (s : Fin r→ℕ) (j : ℕ) (i : Fin r) := j+1-s i

def raw {r j P : ℕ} (s : Fin r→ℕ) (hj : j<P) (u : Group (widths s j)) :
    DistributedBit.Words r P :=
  DistributedBit.expand s hj (fun i => digits _ (u i))

theorem width_le {r j a : ℕ} {s : Fin r→ℕ} (hb : ∀i,a≤s i) (i : Fin r) :
    widths s j i≤j-a+1 := by dsimp [widths]; have := hb i; omega

theorem largest_mult {r j a : ℕ} {s : Fin r→ℕ} (ha : a≤j) (hb : ∀i,a≤s i) :
    multiplicity (j-a+1) (widths s j)=(Finset.univ.filter (fun i => s i=a)).card := by
  dsimp [multiplicity]; congr 1; apply Finset.filter_congr
  intro i _; dsimp [widths]; have := hb i; omega

theorem raw_answer {r j a P : ℕ} {s : Fin r→ℕ} (hj : j<P) (ha : a≤j) (hb : ∀i,a≤s i)
    (u v : Group (widths s j)) :
    DistributedBit.answer s j (raw s hj u) (raw s hj v)=
      (phase (width_le hb) u v).val.testBit (j-a) := by
  let l := widths s j
  have hterm (i : Fin r) : 2^(s i)*(u i).val*(v i).val=
      2^a*(2^(j-a+1-l i)*(u i).val*(v i).val) := by
    by_cases hl : s i≤j
    · have em : s i=a+(j-a+1-l i) := by dsimp [l,widths]; have := hb i; omega
      conv_lhs => rw [em,pow_add]
      ring
    · have el : widths s j i=0 := by dsimp [widths]; omega
      have eh : (u i).val<2^(widths s j i) := ZMod.val_lt _
      have hzero : (u i).val=0 := by
        have one : 2^(widths s j i)=1 := by rw [el,pow_zero]
        omega
      simp [hzero]
  have count : DistributedBit.count s (raw s hj u) (raw s hj v)=
      2^a*(∑i,2^(j-a+1-l i)*(u i).val*(v i).val) := by
    change (∑i,2^(s i)*(u i).val*(v i).val)=_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hterm i)
  rw [DistributedBit.answer,count,phase_nat,ZMod.val_natCast,Nat.testBit_two_pow_mul,Nat.testBit_mod_two_pow]
  simp [ha,l]

theorem raw_good_sign {r j a P : ℕ} {s : Fin r→ℕ} (hj : j<P) (ha : a≤j) (hb : ∀i,a≤s i)
    (u v : Group (widths s j)) :
    FourierProtocol.sign (DistributedBit.answer s j (raw s hj u) (raw s hj v))*
      FourierSine.sample (2^(j-a)) (phase (width_le hb) u v).val=
      |FourierSine.sample (2^(j-a)) (phase (width_le hb) u v).val| := by
  rw [raw_answer hj ha hb]
  exact FourierSine.sign_sample _ _ (ZMod.val_lt _)

#print axioms raw_answer
#print axioms raw_good_sign
#print axioms largest_mult

end Paper7.FourierGroup
