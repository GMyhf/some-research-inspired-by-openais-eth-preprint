import Paper7.NativeAKSPowerRoot

namespace Paper7.NativeAKS

def rootNext (n k j a:ℕ):ℕ:=if (a+2^j)^k≤n then a+2^j else a
def rootPrefix (n k L:ℕ):ℕ→ℕ
  | 0=>0
  | i+1=>rootNext n k (L-(i+1)) (rootPrefix n k L i)

theorem prefix_room (n k L i:ℕ) (within:i≤L):rootPrefix n k L i+2^(L-i)≤2^L:=by
  induction i with
  | zero=>simp only [rootPrefix,Nat.sub_zero,Nat.zero_add,le_refl]
  | succ i ih=>
    have old:=ih (by omega)
    have pos:L-i=(L-(i+1))+1:=by omega
    rw [pos,pow_succ] at old
    simp only [rootPrefix,rootNext]
    split_ifs <;> omega

theorem prefix_candidate (n k L i:ℕ) (within:i<L):
    rootPrefix n k L i+2^(L-(i+1))<2^L:=by
  have old:=prefix_room n k L i within.le
  have pos:L-i=(L-(i+1))+1:=by omega
  have positive:=Nat.two_pow_pos (L-(i+1))
  rw [pos,pow_succ] at old
  omega

theorem prefix_remaining (n k L i:ℕ) (within:i≤L):
    rootSearch n k (L-i) (rootPrefix n k L i)=rootSearch n k L 0:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    have prev:=ih (by omega)
    have pos:L-i=(L-(i+1))+1:=by omega
    rw [pos,rootSearch] at prev
    exact prev

theorem prefix_complete (n k L:ℕ):rootPrefix n k L L=rootSearch n k L 0:=by
  simpa only [Nat.sub_self,rootSearch] using prefix_remaining n k L L le_rfl

theorem bounded_power (a L k:ℕ) (small:a<2^L) (degree:k≤L):a^k<2^(L*L+1):=by
  calc
    a^k≤(2^L)^k:=Nat.pow_le_pow_left small.le k
    _=2^(L*k):=(pow_mul ..).symm
    _≤2^(L*L):=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L degree)
    _<2^(L*L+1):=Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem powerFree_iff_bounded_roots (n L:ℕ) (large:1<n) (size:n<2^L):PowerFree n ↔
    ∀k,2≤k→k<L→(rootSearch n k L 0)^k≠n:=by
  constructor
  · intro free k kp _ eq_
    have root:1<rootSearch n k L 0:=by
      by_contra fail
      have upper:rootSearch n k L 0≤1:=by omega
      have power:=Nat.pow_le_pow_left upper k
      rw [eq_,one_pow] at power
      omega
    exact free _ k root (by omega) eq_.symm
  · intro tests a k ab kb eq_
    have lower:2^k≤n:=(Nat.pow_le_pow_left (by omega:2≤a) k).trans_eq eq_.symm
    have limit:k<L:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (lower.trans_lt size)
    have found:=exact_power_root n k L a (by omega) size eq_.symm
    exact tests k (by omega) limit (by rw [found,←eq_])

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.prefix_complete
#print axioms Paper7.NativeAKS.powerFree_iff_bounded_roots
