import Paper7.NormalBarrierPrimes
import Mathlib.Data.List.Range

/-! Deterministically produce a requested number of small primes.
The finite bound uses the already proved elementary central-binomial
primorial estimate. Each trial candidate is tested against actual
possible proper divisors. -/

namespace Paper7.CircuitLanguages.Sparse
open NormalBarrier.Isolation
open scoped BigOperators

def exponent (Q : ℕ) := 64*(Q+1)^2
def limit (Q : ℕ) := cap (exponent Q)

theorem limit_bound (Q : ℕ) : limit Q≤2^(18+4*(Q+1)) := by
  let t := Q+1
  have pos : 1≤t := Nat.succ_pos _
  have pow : t≤2^t := (Nat.lt_two_pow_self (n:=t)).le
  have sq := Nat.mul_le_mul pow pow
  have inside : 64*t^2+2≤2^(7+2*t) := by
    rw [pow_add,two_mul t,pow_add]
    norm_num
    nlinarith [Nat.one_le_pow 2 t pos]
  change 16*(64*t^2+2)^2≤2^(18+4*t)
  have e : 18+4*t=4+((7+2*t)+(7+2*t)) := by omega
  rw [e,pow_add (2:ℕ) 4,pow_add]
  norm_num
  nlinarith [Nat.mul_le_mul inside inside]

theorem enough (Q : ℕ) : Q<(primes (limit Q)).card := by
  by_contra! bad
  let S := primes (limit Q)
  have product : (∏p∈S,p)≤∏_p∈S,2^(18+4*(Q+1)) := by
    apply Finset.prod_le_prod'
    intro p hp
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact (Nat.le_of_lt_succ lt).trans (limit_bound Q)
  have size : S.card≤Q := bad
  have power : (18+4*(Q+1))*S.card≤exponent Q := by
    have scaled := Nat.mul_le_mul_left (18+4*(Q+1)) size
    unfold exponent
    nlinarith
  rw [Finset.prod_const,←pow_mul] at product
  have upper := product.trans (Nat.pow_le_pow_right (by decide : 0<2) power)
  exact (Nat.not_lt_of_ge upper) (primorial_lower (exponent Q))

def trial (p : ℕ) := decide (2≤p) && (List.range p).all (fun j => decide (j<2 ∨ p%j≠0))

theorem trial_iff (p : ℕ) : trial p=true ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨size,ok⟩
    exact ⟨size,fun j lo hi divides => ((ok j hi).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd divides)⟩
  · rintro ⟨size,ok⟩
    refine ⟨size,fun j hi => ?_⟩
    by_cases lt : j<2
    · exact Or.inl lt
    · exact Or.inr (fun e => ok j (by omega) hi (Nat.dvd_of_mod_eq_zero e))

def sift (Q : ℕ) := (List.range (limit Q+1)).filter trial
def first (Q : ℕ) := (sift Q).take Q

theorem sift_set (Q : ℕ) : (sift Q).toFinset=primes (limit Q) := by
  ext p
  simp [sift,primes,trial_iff]

theorem exact_list (Q : ℕ) : (first Q).length=Q ∧ (first Q).Nodup ∧
    ∀p∈first Q,p.Prime ∧ p≤limit Q := by
  have nd : (sift Q).Nodup := List.Nodup.filter _ List.nodup_range
  have cap : Q<(sift Q).length := by
    rw [←List.toFinset_card_of_nodup nd,sift_set]
    exact enough Q
  refine ⟨by simp [first,Nat.min_eq_left cap.le],nd.take,?_⟩
  intro p hp
  have mem : p∈sift Q := List.mem_of_mem_take hp
  obtain ⟨i,h⟩ := List.mem_filter.mp mem
  exact ⟨(trial_iff p).mp h,Nat.le_of_lt_succ (List.mem_range.mp i)⟩

theorem polynomial_limit (Q : ℕ) : limit Q≤69696*(Q+1)^4 := by
  dsimp [limit,cap,exponent]
  nlinarith [Nat.one_le_pow 2 (Q+1) (Nat.succ_pos _)]

end Paper7.CircuitLanguages.Sparse
#print axioms Paper7.CircuitLanguages.Sparse.exact_list
#print axioms Paper7.CircuitLanguages.Sparse.polynomial_limit
