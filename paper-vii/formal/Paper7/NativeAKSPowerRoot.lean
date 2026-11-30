import Paper7.NativeAKSCorrectness

namespace Paper7.NativeAKS

def rootSearch (n k:ℕ):ℕ→ℕ→ℕ
  | 0,a=>a
  | j+1,a=>rootSearch n k j (if (a+2^j)^k≤n then a+2^j else a)

theorem root_interval (n k j a:ℕ) (lower:a^k≤n) (upper:n<(a+2^j)^k):
    (rootSearch n k j a)^k≤n ∧ n<(rootSearch n k j a+1)^k:=by
  induction j generalizing a with
  | zero=>simpa only [rootSearch,pow_zero] using And.intro lower upper
  | succ j ih=>
    rw [rootSearch]
    split_ifs with test
    · apply ih _ test
      have eq_:a+2^(j+1)=a+2^j+2^j:=by rw [pow_succ];omega
      rw [←eq_]
      exact upper
    · exact ih _ lower (by omega)

theorem root_bounded (n k j a:ℕ):a≤rootSearch n k j a ∧ rootSearch n k j a<a+2^j:=by
  induction j generalizing a with
  | zero=>simp only [rootSearch,pow_zero];omega
  | succ j ih=>
    rw [rootSearch]
    split_ifs
    · have bound:=ih (a+2^j)
      rw [pow_succ]
      omega
    · have bound:=ih a
      have pos:=Nat.two_pow_pos j
      rw [pow_succ]
      omega

theorem root_from_zero (n k L:ℕ) (positive:0<k) (size:n<2^L):
    (rootSearch n k L 0)^k≤n ∧ n<(rootSearch n k L 0+1)^k:=by
  apply root_interval
  · rw [zero_pow (by omega:k≠0)]
    omega
  · rw [Nat.zero_add]
    have h:2^L≤(2^L)^k:=by
      have p:=Nat.pow_le_pow_right (Nat.two_pow_pos L) positive
      simpa only [pow_one] using p
    exact size.trans_le h

theorem exact_power_root (n k L a:ℕ) (positive:0<k) (size:n<2^L) (power:a^k=n):
    rootSearch n k L 0=a:=by
  have bounds:=root_from_zero n k L positive size
  have left:rootSearch n k L 0≤a:=by
    apply (Nat.pow_le_pow_iff_left (by omega:k≠0)).mp
    exact bounds.1.trans_eq power.symm
  have right:a<rootSearch n k L 0+1:=by
    apply (Nat.pow_lt_pow_iff_left (by omega:k≠0)).mp
    exact power ▸ bounds.2
  omega

theorem perfect_power_exponent (n a k:ℕ) (large:1<a) (power:n=a^k):k<n.size:=by
  have lower:2^k≤n:=(Nat.pow_le_pow_left (by omega:2≤a) k).trans_eq power.symm
  exact (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (lower.trans_lt (Nat.lt_size_self n))

theorem powerFree_iff_roots (n:ℕ) (large:1<n):PowerFree n ↔
    ∀k,2≤k→k<n.size→(rootSearch n k n.size 0)^k≠n:=by
  constructor
  · intro free k kp _ eq_
    have root:1<rootSearch n k n.size 0:=by
      by_contra fail
      have upper:rootSearch n k n.size 0≤1:=by omega
      have pow:=(Nat.pow_le_pow_left upper k)
      rw [eq_,one_pow] at pow
      omega
    exact free _ k root (by omega) eq_.symm
  · intro tests a k ab kb eq_
    have limit:=perfect_power_exponent n a k ab eq_
    have found:=exact_power_root n k n.size a (by omega) (Nat.lt_size_self n) eq_.symm
    exact tests k (by omega) limit (by rw [found,←eq_])

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.powerFree_iff_roots
