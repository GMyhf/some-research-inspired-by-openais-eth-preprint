import Paper7.NativeIntegerCRTStep

namespace Paper7.NativeIntegerCRT

def reconstruct (r:ℕ→ℕ):List ℕ→ℕ
  | []=>0
  | q::qs=>merge qs.prod (reconstruct r qs) (r q) q

theorem prime_pairwise (qs:List ℕ) (unique:qs.Nodup) (primes:∀q∈qs,q.Prime):qs.Pairwise Nat.Coprime:=by
  induction qs with
  | nil=>exact List.Pairwise.nil
  | cons q qs ih=>
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp unique
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih nd (fun p hp=>primes p (List.mem_cons_of_mem q hp))⟩
    intro p hp
    exact (Nat.coprime_primes (primes q List.mem_cons_self) (primes p (List.mem_cons_of_mem q hp))).mpr
      (fun eq=>fresh (eq ▸ hp))

theorem member_divides (qs:List ℕ) (p:ℕ) (h:p∈qs):p∣qs.prod:=by
  induction qs with
  | nil=>simp at h
  | cons q qs ih=>
    rcases List.mem_cons.mp h with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) q

theorem coprime_nonzero (m q:ℕ) (prime:q.Prime) (cop:Nat.Coprime m q):m%q≠0:=by
  intro zero
  have divides:q∣m:=Nat.dvd_of_mod_eq_zero zero
  have h:q∣Nat.gcd m q:=Nat.dvd_gcd divides (dvd_refl q)
  rw [cop.gcd_eq_one] at h
  have :=Nat.le_of_dvd (by decide:0<1) h
  have :=prime.two_le
  omega

theorem complete (r:ℕ→ℕ) (qs:List ℕ) (primes:∀q∈qs,q.Prime) (cop:qs.Pairwise Nat.Coprime)
    (small:∀q∈qs,r q<q):
    reconstruct r qs<qs.prod ∧ ∀q∈qs,reconstruct r qs%q=r q:=by
  induction qs with
  | nil=>exact ⟨by change 0<1;decide,by simp⟩
  | cons q qs ih=>
    have prime:=primes q List.mem_cons_self
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp cop
    obtain ⟨bound,correct⟩:=ih (fun p hp=>primes p (List.mem_cons_of_mem q hp)) tail
      (fun p hp=>small p (List.mem_cons_of_mem q hp))
    have pq:Nat.Coprime qs.prod q:=(Nat.coprime_list_prod_right_iff.mpr head).symm
    have unit_:=coprime_nonzero qs.prod q prime pq
    refine ⟨?_,?_⟩
    · simpa only [reconstruct,List.prod_cons,Nat.mul_comm] using merge_small qs.prod (reconstruct r qs) (r q) q prime bound
    · intro p hp
      rcases List.mem_cons.mp hp with same|old
      · subst p
        exact merge_new qs.prod (reconstruct r qs) (r q) q prime unit_ (small q List.mem_cons_self)
      · have eq:Nat.ModEq qs.prod (merge qs.prod (reconstruct r qs) (r q) q) (reconstruct r qs):=merge_old ..
        have h:merge qs.prod (reconstruct r qs) (r q) q%p=reconstruct r qs%p:=
          eq.of_dvd (member_divides qs p old)
        exact h.trans (correct p old)

theorem product_divides (qs:List ℕ) (cop:qs.Pairwise Nat.Coprime) (N:ℕ)
    (all_:∀q∈qs,q∣N):qs.prod∣N:=by
  induction qs with
  | nil=>exact one_dvd N
  | cons q qs ih=>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp cop
    have cp:Nat.Coprime q qs.prod:=Nat.coprime_list_prod_right_iff.mpr head
    exact cp.mul_dvd_of_dvd_of_dvd (all_ q List.mem_cons_self)
      (ih tail (fun p hp=>all_ p (List.mem_cons_of_mem q hp)))

theorem signed_congruence (r:ℕ→ℕ) (qs:List ℕ) (z:ℤ)
    (primes:∀q∈qs,q.Prime) (cop:qs.Pairwise Nat.Coprime)
    (answers:∀q∈qs,r q=(z:ZMod q).val):
    (qs.prod:ℤ)∣z-(reconstruct r qs:ℤ):=by
  have bounds:∀q∈qs,r q<q:=by
    intro q hq
    letI:Fact q.Prime:=⟨primes q hq⟩
    rw [answers q hq];exact ZMod.val_lt _
  have result:=complete r qs primes cop bounds
  apply Int.natCast_dvd.mpr
  apply product_divides qs cop
  intro q hq
  letI:Fact q.Prime:=⟨primes q hq⟩
  have same:((reconstruct r qs:ℕ):ZMod q)=(z:ZMod q):=by
    apply ZMod.val_injective
    rw [ZMod.val_natCast,result.2 q hq,answers q hq]
  have zero:((z-(reconstruct r qs:ℤ):ℤ):ZMod q)=0:=by
    rw [Int.cast_sub,Int.cast_natCast,same,sub_self]
  exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp zero)

end Paper7.NativeIntegerCRT
#print axioms Paper7.NativeIntegerCRT.complete
#print axioms Paper7.NativeIntegerCRT.signed_congruence
