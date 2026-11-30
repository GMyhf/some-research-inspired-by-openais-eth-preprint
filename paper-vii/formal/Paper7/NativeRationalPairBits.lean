import Paper7.NativeBinaryView

namespace Paper7.NativeRational
open NativeBinary FinitePrecision

def pairBits (w:ℕ) (z:ℤ×ℕ):List Bool:=encode w (z.1:Word w)++BitStream.low w z.2 []

theorem pairBits_length (w:ℕ) (z:ℤ×ℕ):(pairBits w z).length=2*w:=by
  simp only [pairBits,List.length_append,encode_length,BitStream.low_length,List.length_nil,Nat.add_zero]
  omega

theorem pairBits_pack (m:ℤ→Bool) (a w:ℕ) (z:ℤ×ℕ)
    (num:view m a w=encode w (z.1:Word w))
    (den:view m (a+w) w=BitStream.low w z.2 []):view m a (2*w)=pairBits w z:=by
  rw [two_mul,view_append,num,den]
  rfl

theorem pairBits_split (m:ℤ→Bool) (a w:ℕ) (z:ℤ×ℕ)
    (bits:view m a (2*w)=pairBits w z):
    view m a w=encode w (z.1:Word w) ∧ view m (a+w) w=BitStream.low w z.2 []:=by
  have h:=view_split m a (encode w (z.1:Word w)) (BitStream.low w z.2 []) (by
    change view m a (pairBits w z).length=pairBits w z
    rw [pairBits_length]
    exact bits)
  simpa only [encode_length,BitStream.low_length,List.length_nil,Nat.add_zero] using h

end Paper7.NativeRational
#print axioms Paper7.NativeRational.pairBits_split
