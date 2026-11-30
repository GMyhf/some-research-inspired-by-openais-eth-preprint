import Paper7.WilliamsIKWRates

noncomputable section
namespace Paper7.WilliamsIKW.Rates
open Filter Generator WilliamsHierarchy WilliamsCertificate ReductionLanguages
theorem as_poly {f:ℕ→ℕ} (b:∃B:ℕ,∀n,f n≤B*(n+1)^2):PolyBound f:=by
  obtain ⟨B,H⟩:=b;exact ⟨B,2,H⟩
theorem advice_bound (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape):∃C:ℕ,∀u:Word,
    (setup p A S u).advice.length≤C*(u.length+1):=by
  obtain ⟨X,sx⟩:=log_affine (as_poly (s_quadratic p A))
  obtain ⟨Y,qy⟩:=log_affine (q_poly p A S)
  refine ⟨2*X+2*Y+3,?_⟩;intro u
  simp only [setup,Setting.advice,NativeDfsLeaf.Product.pair_size,CircuitEncoding.Code.field_length]
  nlinarith only [sx u.length,qy u.length,Nat.zero_le u.length]
theorem polynomial_proof (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape):
    PolyBound (fun n=>S.proofSize.at_ (n+Q p A S n)):=field_poly _ (PolyBound.add PolyBound.identity (q_poly p A S))
theorem seed_exponent (p:WilliamsHierarchy.Program) (A:ℕ) (S:Shape):
    ∃B:ℕ,∀n,bits (Q p A S n)*(m p A n*s p A n)≤B*(n+1)^4:=by
  obtain ⟨C,hc⟩:=log_affine (q_poly p A S)
  obtain ⟨M,hm⟩:=history_linear p A
  obtain ⟨P,hp⟩:=s_quadratic p A
  refine ⟨C*(M*P),?_⟩;intro n
  exact (Nat.mul_le_mul (hc n) (Nat.mul_le_mul (hm n) (hp n))).trans_eq (by ring)
theorem cap_four (B n:ℕ) (large:B≤n) (h:Setting) (same:h.u.length=n):
    2^(B*(n+1)^4)≤h.cap:=by
  have below:n≤h.length_:=by rw [←same];unfold Setting.length_;omega
  apply Nat.pow_le_pow_right Nat.zero_lt_two
  calc B*(n+1)^4≤(n+1)*(n+1)^4:=Nat.mul_le_mul_right _ (large.trans (Nat.le_succ n))
       _=(n+1)^5:=(pow_succ' ..).symm
       _≤(h.length_+1)^5:=Nat.pow_le_pow_left (Nat.add_le_add_right below 1) 5
theorem first_power (n:ℕ):n+1≤(n+1)^4:=by
  simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1≤4 by decide)
theorem valid (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (S:Shape):∀ᶠn:ℕ in atTop,∀u:Word,
    u.length=n→Budget p A (k S) S (setup p A S u):=by
  obtain ⟨sC,slog⟩:=log_affine (as_poly (s_quadratic p A))
  obtain ⟨qC,qlog⟩:=log_affine (q_poly p A S)
  obtain ⟨B,room⟩:=seed_exponent p A S
  obtain ⟨M,hm⟩:=history_linear p A
  have small:=poly_floor (polynomial_proof p A S) (J:=1) (by decide)
  filter_upwards [design_room p A pos S,small,eventually_ge_atTop sC,eventually_ge_atTop qC,eventually_ge_atTop B,
    eventually_ge_atTop (M+2)] with n design proof_ largeS largeQ largeB largeM
  intro u hn;subst n;let n:=u.length;let h:=setup p A S u
  have fit (D:ℕ) (large:D≤n):2^(D*(n+1)^4)≤h.cap:=cap_four D n large h rfl
  have linear (D:ℕ) (large:D≤n):2^(D*(n+1))≤h.cap:=
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left D (first_power n))).trans (fit D large)
  refine ⟨(modulus _).2.1.le,design,?_,?_,?_,?_⟩
  · exact (Nat.pow_le_pow_right Nat.zero_lt_two (slog n)).trans (linear sC largeS)
  · exact (Nat.pow_le_pow_right Nat.zero_lt_two (qlog n)).trans (linear qC largeQ)
  · change (Q p A S n)^(m p A n*s p A n)≤h.cap
    calc _≤(2^bits (Q p A S n))^(m p A n*s p A n):=Nat.pow_le_pow_left (Nat.lt_log2_self (n:=Q p A S n)).le _
         _=2^(bits (Q p A S n)*(m p A n*s p A n)):=(pow_mul ..).symm
         _≤2^(B*(n+1)^4):=Nat.pow_le_pow_right Nat.zero_lt_two (room n)
         _≤_:=fit B largeB
  · change 2^(m p A n)+S.proofSize.at_ (n+Q p A S n)≤h.cap
    let t:=(M+1)*(n+1)
    have ht:m p A n≤t:=(hm n).trans (Nat.mul_le_mul_right _ (Nat.le_succ M))
    have nt:n≤t:=by dsimp [t];nlinarith only [Nat.zero_le (M*(n+1))]
    have pn:S.proofSize.at_ (n+Q p A S n)≤2^n:=by simpa only [Nat.div_one] using proof_
    have ee:t+1≤(M+2)*(n+1):=by dsimp [t];nlinarith only [Nat.zero_le n]
    calc _≤2^t+2^t:=Nat.add_le_add (Nat.pow_le_pow_right Nat.zero_lt_two ht) (pn.trans (Nat.pow_le_pow_right Nat.zero_lt_two nt))
         _=2^(t+1):=by rw [pow_succ];omega
         _≤2^((M+2)*(n+1)):=Nat.pow_le_pow_right Nat.zero_lt_two ee
         _≤_:=linear (M+2) largeM
end Paper7.WilliamsIKW.Rates
#print axioms Paper7.WilliamsIKW.Rates.advice_bound
#print axioms Paper7.WilliamsIKW.Rates.valid
