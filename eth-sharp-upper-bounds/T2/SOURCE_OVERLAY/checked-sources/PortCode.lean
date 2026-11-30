import SupportDecodeFast

/-!
# From actual Boolean incidence wires to the compact support code

The wire address is interpreted in little-endian order. This consumes
a physical Boolean list of exactly the designated width rather than
postulating a valid index in the smaller cardinality range.
-/
namespace SharpETH.Compact

def lowNum : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * lowNum bs

def lowBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, r => (decide (r % 2 = 1)) :: lowBits k (r/2)

@[simp] theorem lowBits_length (k r : ℕ) :
    (lowBits k r).length = k := by
  induction k generalizing r <;> simp_all [lowBits]

theorem lowNum_range (bits : List Bool) :
    lowNum bits < 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
    rw [List.length_cons,pow_succ,lowNum]
    cases b <;> simp <;> omega

theorem lowNum_lowBits {k r : ℕ} (hr : r < 2^k) :
    lowNum (lowBits k r) = r := by
  induction k generalizing r with
  | zero =>
    have h0 : r = 0 := by simpa using hr
    simp [lowBits,lowNum,h0]
  | succ k ih =>
    have hd : r/2 < 2^k := by
      rw [pow_succ] at hr
      omega
    simp only [lowBits,lowNum,ih hd]
    by_cases hb : r % 2 = 1
    · simp [hb]
      omega
    · simp [hb]
      omega

theorem lowBits_lowNum (bits : List Bool) :
    lowBits bits.length (lowNum bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,lowNum,lowBits]
    have hdiv : (b.toNat + 2*lowNum bs)/2 = lowNum bs := by
      cases b
      · simp
      · change (1 + 2*lowNum bs)/2 = lowNum bs
        omega
    have hmod : (decide ((b.toNat + 2*lowNum bs) % 2 = 1)) = b := by
      cases b <;> simp
    rw [hmod,hdiv,ih]

namespace ChoiceWord

def encodePorts (w : ChoiceWord n d) : List Bool :=
  lowBits (Nat.clog 2 (binomial n d)) (rankFast w)

def decodePorts (n d : ℕ) (bits : List Bool) : Option (ChoiceWord n d) :=
  if bits.length = Nat.clog 2 (binomial n d) then unrankFast n d (lowNum bits)
  else none

theorem decode_ports_encode (w : ChoiceWord n d) : decodePorts n d (encodePorts w) = some w := by
  unfold decodePorts encodePorts
  simp only [binomial_eq_choose, lowBits_length, if_true, rank_fast_same,
    lowNum_lowBits w.rank_fits, fast_same, unrank_rank]

theorem rejected_ports_iff (n d : ℕ) (bits : List Bool) :
    decodePorts n d bits = none ↔
      bits.length ≠ Nat.clog 2 (n.choose d) ∨ n.choose d ≤ lowNum bits := by
  unfold decodePorts
  by_cases h : bits.length = Nat.clog 2 (n.choose d)
  · simp [h,fast_same,unrank_none_iff]
  · simp [h]

end ChoiceWord

#print axioms lowNum_range
#print axioms lowNum_lowBits
#print axioms lowBits_lowNum
#print axioms ChoiceWord.decode_ports_encode
#print axioms ChoiceWord.rejected_ports_iff
end SharpETH.Compact




