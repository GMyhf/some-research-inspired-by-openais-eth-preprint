import Paper7.NativeIntegerCRTCentered

namespace Paper7.NativeIntegerCRT

def width (B:ℕ):ℕ:=(NormalBarrier.Isolation.cap B+1)^2+1

theorem product_bound (qs:List ℕ) (cap:ℕ) (small:∀q∈qs,q≤cap):
    qs.prod≤2^(cap*qs.length):=by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    have one:q≤2^cap:=(small q (List.mem_cons_self ..)).trans (show cap<2^cap from Nat.lt_two_pow_self).le
    have tail:=ih (fun p hp=>small p (List.mem_cons_of_mem q hp))
    have h:=Nat.mul_le_mul one tail
    simpa only [List.prod_cons,List.length_cons,pow_add,show cap*(qs.length+1)=cap+cap*qs.length by ring] using h

theorem primeList_length (B:ℕ):(primeList B).length≤NormalBarrier.Isolation.cap B+1:=by
  exact (List.length_filter_le ..).trans (by simp)

theorem width_enough (B:ℕ) (qs:List ℕ)
    (members_:∀q∈qs,q≤NormalBarrier.Isolation.cap B)
    (count:qs.length≤NormalBarrier.Isolation.cap B+1):qs.prod<2^(width B):=by
  let C:=NormalBarrier.Isolation.cap B
  have bound:=product_bound qs C members_
  have exp:C*qs.length≤(C+1)^2:=by
    have h:=Nat.mul_le_mul_left C count
    nlinarith
  have step:2^(C*qs.length)<2^((C+1)^2+1):=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact bound.trans_lt step

theorem full_width (B:ℕ):(primeList B).prod<2^(width B):=by
  apply width_enough B (primeList B) _ (primeList_length B)
  intro q hq
  exact (NativeIntegerPrimes.members B q ((members B q).mp hq)).2.2

end Paper7.NativeIntegerCRT
#print axioms Paper7.NativeIntegerCRT.full_width
