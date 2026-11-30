import Paper7.CircuitSparseWords
import Mathlib.Data.Nat.Log

/-! Physical bit length of all four fields and of the actual question
series. Trial-prime magnitude is polynomial in the number of queries. -/

namespace Paper7.CircuitLanguages.Sparse
open Fields

theorem width_of_lt (x h : ℕ) (pos : 0<h) (lt : x<2^h) : width x≤h := by
  by_cases empty : x=0
  · simpa [width,empty] using pos
  · exact Nat.succ_le_of_lt (by simpa [width,Nat.log2_eq_log_two] using Nat.log_lt_of_lt_pow empty lt)

theorem query_cap (n d : ℕ) : limit (quantity n d)<2^(26+4*(width n+d)) := by
  let m := width n+d
  have z : 0<2^m := Nat.two_pow_pos m
  have product : n*2^d≤2^m := by
    rw [show m=width n+d from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (width_pos n).le
  have count : quantity n d+1≤4*2^m := by unfold quantity; omega
  have fourth := Nat.pow_le_pow_left count 4
  have orig := polynomial_limit (quantity n d)
  have times : 69696*(quantity n d+1)^4≤69696*(4*2^m)^4 := Nat.mul_le_mul_left _ fourth
  refine (orig.trans times).trans_lt ?_
  change 69696*(4*2^m)^4<2^(26+4*m)
  rw [pow_add (2:ℕ) 26 (4*m),show 4*m=m*4 by omega,pow_mul (2:ℕ) m 4,mul_pow]
  norm_num
  nlinarith only [pow_pos z 4]

theorem Question.size (q : Question) :
    q.write.length=q.d+2*width q.n+2*width q.p+2*width q.r+4 := by
  simp [write,unary,field_size]
  omega

theorem short_words (x : Fin n→Bool) (d : ℕ) (s : List Bool) (issued : s∈questions x d) :
    s.length≤110+19*(d+width n) := by
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp issued
  have ⟨prime,small⟩ := (exact_list (quantity n d)).2.2 p mem
  have cap := query_cap n d
  have pwidth := width_of_lt p _ (by omega : 0<26+4*(width n+d)) (small.trans_lt cap)
  have rem : scan p n x 0<p := by rw [scan_value _ prime.pos _ _ _ prime.pos]; exact Nat.mod_lt _ prime.pos
  have rwidth := width_of_lt (scan p n x 0) _ (by omega : 0<26+4*(width n+d)) ((rem.trans_le small).trans cap)
  rw [Question.size]
  dsimp only
  omega

theorem length_from_padding (k n d : ℕ) (guard : n≤d^k) : width n≤k*d+1 := by
  have h := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=d)).le k
  rw [←pow_mul, Nat.mul_comm d] at h
  have strict := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self (k*d))
  exact width_of_lt n (k*d+1) (by omega) ((guard.trans h).trans_lt strict)

theorem issued_size (k n d : ℕ) (guard : n≤d^k) (x : Fin n→Bool) (s : List Bool) (mem : s∈questions x d) :
    s.length≤129+19*(k+1)*d := by
  have a := short_words x d s mem
  have b := length_from_padding k n d guard
  nlinarith

end Paper7.CircuitLanguages.Sparse
#print axioms Paper7.CircuitLanguages.Sparse.issued_size
