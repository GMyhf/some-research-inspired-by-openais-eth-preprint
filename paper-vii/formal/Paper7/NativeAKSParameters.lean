import Paper7.NativeIntegerPrimes
import Mathlib.Data.Nat.Size

namespace Paper7.NativeAKS
open scoped BigOperators
open NormalBarrier.Isolation

def orderBudget (L:ℕ):ℕ:=16*L^2
def obstruction (n K:ℕ):ℕ:=n*∏i∈Finset.range K,(n^(i+1)-1)
def obstructionHeight (L K:ℕ):ℕ:=L*(K*K+1)
def primeLimit (L:ℕ):ℕ:=cap (obstructionHeight L (orderBudget L))

theorem obstruction_positive (n K:ℕ) (large:1<n):0<obstruction n K:=by
  apply Nat.mul_pos (by omega)
  apply Finset.prod_pos
  intro i _
  have power:1<n^(i+1):=Nat.one_lt_pow (by omega) large
  omega

theorem obstruction_bound (n L K:ℕ) (size:n≤2^L):
    obstruction n K≤2^obstructionHeight L K:=by
  have each:∀i∈Finset.range K,n^(i+1)-1≤2^(L*K):=by
    intro i hi
    apply (Nat.sub_le _ _).trans
    apply (Nat.pow_le_pow_left size _).trans
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_left _ (Finset.mem_range.mp hi)
  have product:(∏i∈Finset.range K,(n^(i+1)-1))≤2^(L*K*K):=by
    calc
      _≤∏_i∈Finset.range K,2^(L*K):=Finset.prod_le_prod' each
      _=2^(L*K*K):=by rw [Finset.prod_const,Finset.card_range,←pow_mul]
  calc
    obstruction n K≤2^L*2^(L*K*K):=Nat.mul_le_mul size product
    _=2^obstructionHeight L K:=by rw [←pow_add];congr 1;unfold obstructionHeight;ring

theorem separating_prime (n L:ℕ) (large:1<n) (size:n≤2^L):
    ∃r,r.Prime ∧ r≤primeLimit L ∧ ¬r∣n ∧ ∀i,0<i→i≤orderBudget L→¬r∣n^i-1:=by
  obtain ⟨r,member,avoid⟩:=prime_avoids (obstruction_positive n (orderBudget L) large) (obstruction_bound n L (orderBudget L) size)
  have prime:=(Finset.mem_filter.mp member).2
  have bound:r≤primeLimit L:=by
    have h:=Finset.mem_range.mp (Finset.mem_filter.mp member).1
    exact Nat.le_of_lt_succ h
  refine ⟨r,prime,bound,fun dvd=>avoid (dvd_mul_of_dvd_left dvd _),?_⟩
  intro i pos limit dvd
  have index:i-1∈Finset.range (orderBudget L):=Finset.mem_range.mpr (by omega)
  have mem:(n^i-1)∣∏j∈Finset.range (orderBudget L),(n^(j+1)-1):=by
    have h:=Finset.dvd_prod_of_mem (fun j=>n^(j+1)-1) index
    simpa only [Nat.sub_add_cancel pos] using h
  exact avoid (dvd_mul_of_dvd_right (dvd.trans mem) n)

theorem original_prime (n:ℕ) (large:1<n):
    ∃r,r.Prime ∧ r≤primeLimit n.size ∧ ¬r∣n ∧ ∀i,0<i→i≤orderBudget n.size→¬r∣n^i-1:=
  separating_prime n n.size large (Nat.lt_size_self n).le

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.original_prime
