import Paper7.CircuitSparsePrimes
import Paper7.FiniteThreshold
import Paper7.ReductionLanguageModel

/-! A fixed sparse language is decided by the conjunction of actual
input-specific residue questions. The positive slice is used only in
the counting proof; the algorithm's list of primes is independent of it. -/

namespace Paper7.CircuitLanguages.Sparse
open NormalBarrier.Isolation FiniteThreshold ReductionLanguages
open scoped BigOperators

theorem few_factors (m n : ℕ) (pos : 0<m) (small : m<2^n) : m.primeFactors.card≤n := by
  have lo : (∏_p∈m.primeFactors,2)≤∏p∈m.primeFactors,p :=
    Finset.prod_le_prod' (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
  rw [Finset.prod_const] at lo
  have bounded := (lo.trans (Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd m))).trans_lt small
  by_contra! bad
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) bad.le)) bounded

def excluded (x : Fin n→Bool) (Y : Finset (Fin n→Bool)) :=
  Y.biUnion (fun y => (gap (number x) (number y)).primeFactors)

theorem gap_bounds (x y : Fin n→Bool) (ne : x≠y) : 0<gap (number x) (number y) ∧ gap (number x) (number y)<2^n := by
  have hi := number_lt x
  have hj := number_lt y
  have diff : number x≠number y := fun e => ne (number_injective n e)
  unfold gap
  omega

theorem excluded_count (x : Fin n→Bool) (Y : Finset (Fin n→Bool)) (absent : x∉Y) :
    (excluded x Y).card≤n*Y.card := by
  calc
    _ ≤ ∑y∈Y,(gap (number x) (number y)).primeFactors.card := Finset.card_biUnion_le
    _ ≤ ∑_y∈Y,n := Finset.sum_le_sum (fun y hy => by
      have bounds := gap_bounds x y (fun eq => absent (eq ▸ hy))
      exact few_factors _ n bounds.1 bounds.2)
    _ = _ := by simp [Nat.mul_comm]

def quantity (n d : ℕ) := n*2^d+1

def decideWith (oracle : ℕ→ℕ→Bool) (x : Fin n→Bool) (d : ℕ) :=
  (first (quantity n d)).all (fun p => oracle p (number x%p))

def residueQuestion (L : Language) (k n d p r : ℕ) : Prop :=
  n≤d^k ∧ 1<p ∧ ∃y : Fin n→Bool,L ⟨n,y⟩ ∧ number y%p=r

theorem algorithm (x : Fin n→Bool) (Y : Finset (Fin n→Bool)) (d : ℕ) (sparse : Y.card≤2^d)
    (oracle : ℕ→ℕ→Bool) (answer : ∀p r,p.Prime→(oracle p r=true ↔ ∃y∈Y,number y%p=r)) :
    decideWith oracle x d=true ↔ x∈Y := by
  rw [decideWith,List.all_eq_true]
  have ⟨len,nd,prime⟩ := exact_list (quantity n d)
  constructor
  · intro yes
    by_contra no
    have included : (first (quantity n d)).toFinset ⊆ excluded x Y := by
      intro p hp
      have inside := List.mem_toFinset.mp hp
      have isPrime := (prime p inside).1
      obtain ⟨y,hy,e⟩ := (answer _ _ isPrime).mp (yes p inside)
      have ne : x≠y := fun eq => no (eq ▸ hy)
      exact Finset.mem_biUnion.mpr ⟨y,hy,Nat.mem_primeFactors.mpr
        ⟨isPrime,gap_dvd e.symm,(gap_bounds x y ne).1.ne'⟩⟩
    have num := (Finset.card_le_card included).trans (excluded_count x Y no)
    rw [List.toFinset_card_of_nodup nd,len,quantity] at num
    exact (Nat.not_succ_le_self _ ) (num.trans (Nat.mul_le_mul_left _ sparse))
  · intro member p hp
    exact (answer p _ (prime p hp).1).mpr ⟨x,member,rfl⟩

noncomputable def slice (L : Language) (n : ℕ) : Finset (Fin n→Bool) := by
  classical exact Finset.univ.filter (fun y => L ⟨n,y⟩)

theorem original (L : Language) (k n d : ℕ) (valid : n≤d^k) (density : (slice L n).card≤2^d)
    (oracle : ℕ→ℕ→Bool) (answers : ∀p r,oracle p r=true ↔ residueQuestion L k n d p r) (x : Fin n→Bool) :
    decideWith oracle x d=true ↔ L ⟨n,x⟩ := by
  classical
  have run := algorithm x (slice L n) d density oracle (fun p r prime => by
    rw [answers]
    simp [residueQuestion,valid,prime.one_lt,slice])
  simpa [slice] using run

end Paper7.CircuitLanguages.Sparse
#print axioms Paper7.CircuitLanguages.Sparse.algorithm
#print axioms Paper7.CircuitLanguages.Sparse.original
