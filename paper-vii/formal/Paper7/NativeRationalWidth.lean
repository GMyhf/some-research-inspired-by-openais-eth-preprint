import Paper7.NativeRationalPairCanonical

namespace Paper7.NativeRational

def candidateCount (P:ℕ):ℕ:=2*(P+1)+1
def wordWidth (P:ℕ):ℕ:=(P+2)*(candidateCount P+2)+2

theorem base_size (P:ℕ):2^P+2≤2^(P+2):=by
  have pos:1≤2^P:=Nat.one_le_pow _ _ (by decide)
  rw [pow_add]
  norm_num
  omega

theorem table_size (P N:ℕ):(2^P+2)^N≤2^((P+2)*N):=by
  calc
    (2^P+2)^N≤(2^(P+2))^N:=Nat.pow_le_pow_left (base_size P) N
    _=2^((P+2)*N):=(pow_mul 2 (P+2) N).symm

theorem precision_lt (P:ℕ):P<wordWidth P:=by
  unfold wordWidth
  nlinarith

theorem table_width (P:ℕ):(2^P+2)^candidateCount P<2^wordWidth P:=by
  apply lt_of_le_of_lt (table_size P (candidateCount P))
  exact Nat.pow_lt_pow_right (by decide) (by unfold wordWidth;nlinarith)

theorem candidate_width (P r n:ℕ) (rb:r≤2^P) (nb:n<candidateCount P):
    (candidate r (2^P) n).1.natAbs<2^(wordWidth P-1) ∧
      (candidate r (2^P) n).2<2^wordWidth P:=by
  let K:=2^((P+2)*candidateCount P)
  have table: (2^P+2)^(n+1)≤K:=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (table_size P (candidateCount P))
  have pair:=pair_size r (2^P) (2^P) n rb le_rfl
  have un:(convPair r (2^P) n).1≤K:=pair.1.trans table
  have vn:(convPair r (2^P) n).2≤K:=pair.2.trans table
  have absbound:(candidate r (2^P) n).1.natAbs≤2*(2^P)*K:=by
    change ((r:ℤ)*(convPair r (2^P) n).2-((2^P:ℕ):ℤ)*(convPair r (2^P) n).1).natAbs≤_
    have diff:=Int.natAbs_sub_le ((r:ℤ)*(convPair r (2^P) n).2) (((2^P:ℕ):ℤ)*(convPair r (2^P) n).1)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at diff
    nlinarith [Nat.mul_le_mul rb vn,Nat.mul_le_mul_left (2^P) un]
  have product:2*(2^P)*K=2^(P+(P+2)*candidateCount P+1):=by
    dsimp only [K]
    rw [pow_add,pow_add,pow_one]
    ring
  have key:P+(P+2)*candidateCount P+1<wordWidth P-1:=by
    unfold wordWidth
    rw [Nat.mul_add]
    omega
  constructor
  · apply lt_of_le_of_lt absbound
    rw [product]
    exact Nat.pow_lt_pow_right (by decide) key
  · change (convPair r (2^P) n).2<2^wordWidth P
    apply lt_of_le_of_lt vn
    exact Nat.pow_lt_pow_right (by decide) (by unfold wordWidth;nlinarith)

end Paper7.NativeRational
#print axioms Paper7.NativeRational.candidate_width
