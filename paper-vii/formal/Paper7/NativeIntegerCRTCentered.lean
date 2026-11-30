import Paper7.NativeIntegerCRTSequence
import Paper7.NativeIntegerPrimes

namespace Paper7.NativeIntegerCRT
open scoped BigOperators

def centered (m x:ℕ):ℤ:=if 2*x<m then (x:ℤ) else (x:ℤ)-(m:ℤ)

theorem centered_interval (m x:ℕ) (small:x<m):
    -(m:ℤ)≤2*centered m x ∧ 2*centered m x<(m:ℤ):=by
  unfold centered
  split_ifs with low <;>omega

theorem centered_difference (m x:ℕ):(m:ℤ)∣centered m x-(x:ℤ):=by
  unfold centered
  split_ifs <;>simp

theorem centered_unique (m x:ℕ) (z:ℤ) (small:x<m) (bound:2*z.natAbs<m)
    (same:(m:ℤ)∣z-(x:ℤ)):centered m x=z:=by
  obtain ⟨lower,upper⟩:=centered_interval m x small
  have diff:(m:ℤ)∣z-centered m x:=by
    have h:=dvd_sub same (centered_difference m x)
    simpa only [sub_sub_sub_cancel_right] using h
  have zhi:z≤(z.natAbs:ℤ):=Int.le_natAbs
  have zneg:(-z)≤((-z).natAbs:ℤ):=Int.le_natAbs
  rw [Int.natAbs_neg] at zneg
  have zlo:-(z.natAbs:ℤ)≤z:=by omega
  have budget:2*(z.natAbs:ℤ)<(m:ℤ):=by exact_mod_cast bound
  have dhi:z-centered m x<(m:ℤ):=by omega
  have dlo:-(m:ℤ)<z-centered m x:=by omega
  have absSmall:(z-centered m x).natAbs<(m:ℤ).natAbs:=by
    by_cases positive:0≤z-centered m x
    · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt positive dhi
    · have h:=Int.natAbs_lt_natAbs_of_nonneg_of_lt (show 0≤-(z-centered m x) by omega)
        (show -(z-centered m x)<(m:ℤ) by omega)
      simpa only [Int.natAbs_neg] using h
  have zero:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs diff absSmall
  omega

def primeList (B:ℕ):List ℕ:=(List.range (NormalBarrier.Isolation.cap B+1)).filter
  (fun q=>decide (q.Prime ∧ q≠2))

theorem members (B q:ℕ):q∈primeList B ↔ q∈NativeIntegerPrimes.oddPrimes B:=by
  simp only [primeList,List.mem_filter,List.mem_range,decide_eq_true_eq,
    NativeIntegerPrimes.oddPrimes,Finset.mem_erase,NormalBarrier.Isolation.primes,Finset.mem_filter,Finset.mem_range]
  tauto

theorem primeList_nodup (B:ℕ):(primeList B).Nodup:=List.Nodup.filter _ List.nodup_range

theorem primeList_product (B:ℕ):(primeList B).prod=∏q∈NativeIntegerPrimes.oddPrimes B,q:=by
  have same:(primeList B).toFinset=NativeIntegerPrimes.oddPrimes B:=by
    ext q;rw [List.mem_toFinset,members]
  have h:=List.prod_toFinset (fun q:ℕ=>q) (primeList_nodup B)
  simpa only [same,List.map_id'] using h.symm

theorem exact_integer (B:ℕ) (z:ℤ) (r:ℕ→ℕ) (bound:z.natAbs≤2^B)
    (answers:∀q∈primeList B,r q=(z:ZMod q).val):
    centered (primeList B).prod (reconstruct r (primeList B))=z:=by
  have primes:∀q∈primeList B,q.Prime:=by
    intro q hq;exact (NativeIntegerPrimes.members B q ((members B q).mp hq)).1
  have pairwise_:=prime_pairwise (primeList B) (primeList_nodup B) primes
  have small:∀q∈primeList B,r q<q:=by
    intro q hq;letI:Fact q.Prime:=⟨primes q hq⟩
    rw [answers q hq];exact ZMod.val_lt _
  have full:=complete r (primeList B) primes pairwise_ small
  have large:2^(B+1)<(primeList B).prod:=by rw [primeList_product];exact NativeIntegerPrimes.odd_product B
  have enough:2*z.natAbs<(primeList B).prod:=by rw [pow_succ] at large;omega
  exact centered_unique _ _ z full.1 enough (signed_congruence r _ z primes pairwise_ answers)

end Paper7.NativeIntegerCRT
#print axioms Paper7.NativeIntegerCRT.centered_unique
#print axioms Paper7.NativeIntegerCRT.exact_integer
