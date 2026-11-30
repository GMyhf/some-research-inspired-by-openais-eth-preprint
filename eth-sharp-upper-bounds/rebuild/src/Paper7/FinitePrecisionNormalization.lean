import Paper7.FinitePrecisionPrimitiveSample
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Primitive normalization is extracted from actual coefficients. It is
used for the shared finite trace witness, with no given content certificate. -/

namespace Paper7.RadixGrid

open scoped BigOperators

variable {I R : Type*} [Fintype I] [CommRing R] [IsDomain R] [IsLocalRing R]

noncomputable def scalePoly (c : R) (F : MvPolynomial I R) : MvPolynomial I R :=
  ∑ α ∈ F.support, MvPolynomial.monomial α (c^(order α)*F.coeff α)

omit [IsDomain R] [IsLocalRing R] in
theorem coeff_scalePoly (c : R) (F : MvPolynomial I R) (α : I→₀ℕ) :
    (scalePoly c F).coeff α = c^(order α)*F.coeff α := by
  classical
  simp only [scalePoly,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [MvPolynomial.notMem_support_iff.mp h]

omit [IsDomain R] [IsLocalRing R] in
theorem eval_scalePoly (c : R) (F : MvPolynomial I R) (z : I→R) :
    MvPolynomial.eval z (scalePoly c F) = MvPolynomial.eval (fun i => c*z i) F := by
  classical
  conv_rhs => rw [MvPolynomial.as_sum F]
  simp only [scalePoly,map_sum,MvPolynomial.eval_monomial]
  simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,order]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem uniformizer_divides {S : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (π : S) (hp : Irreducible π) (z : S) (hz : IsLocalRing.residue S z=0) : π ∣ z := by
  have he := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hp
  apply Ideal.mem_span_singleton.mp
  rw [← he]
  exact (IsLocalRing.residue_eq_zero_iff z).mp hz

omit [Fintype I] [IsDomain R] in
/-- Derive the actual common content exponent, a factorization and a primitive
quotient from the first exponent at which not all coefficients vanish. -/
theorem primitive_part (π : R) (hgen : ∀ z, IsLocalRing.residue R z=0 → π∣z)
    (F : MvPolynomial I R) (U : ℕ) (hfail : ¬MvPolynomial.C (π^(U+1)) ∣ F) :
    ∃ a ≤ U, ∃ Q : MvPolynomial I R, F = MvPolynomial.C (π^a)*Q ∧
      MvPolynomial.map (IsLocalRing.residue R) Q ≠ 0 := by
  classical
  let P (k : ℕ) := ¬MvPolynomial.C (π^k) ∣ F
  have hex : ∃ k,P k := ⟨U+1,hfail⟩
  let v := Nat.find hex
  have hv : P v := Nat.find_spec hex
  have hvU : v ≤ U+1 := Nat.find_min' hex hfail
  have hpos : 0 < v := by
    by_contra! hz
    have h0 : v=0 := by omega
    apply hv
    simp [h0]
  obtain ⟨a,ha⟩ : ∃ a, v=a+1 := ⟨v-1,by omega⟩
  have has : MvPolynomial.C (π^a) ∣ F := Classical.not_not.mp (Nat.find_min hex (by change a<v; omega))
  obtain ⟨Q,hQ⟩ := has
  refine ⟨a,by omega,Q,hQ,?_⟩
  intro hz
  have hd : MvPolynomial.C π ∣ Q := by
    apply (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro β
    apply hgen
    simpa only [MvPolynomial.coeff_map,MvPolynomial.coeff_zero] using congrArg (MvPolynomial.coeff β) hz
  obtain ⟨V,hV⟩ := hd
  apply hv
  refine ⟨V,?_⟩
  rw [ha,pow_succ,map_mul,hQ,hV,mul_assoc]

/-- A nonzero erroneous residue coefficient through order d forces the
primitive dilation to have content at most bd and residual degree at most d. -/
theorem normalize_low_error (π : R) (hπ0 : π≠0) (hπ : IsLocalRing.residue R π=0)
    (hgen : ∀ z, IsLocalRing.residue R z=0 → π∣z) (b d : ℕ) (hb : 0<b)
    (F : MvPolynomial I R) (hbad : ∃ α, order α ≤ d ∧ IsLocalRing.residue R (F.coeff α) ≠ 0) :
    ∃ a ≤ b*d, ∃ Q : MvPolynomial I R, scalePoly (π^b) F = MvPolynomial.C (π^a)*Q ∧
      MvPolynomial.map (IsLocalRing.residue R) Q ≠ 0 ∧
      (MvPolynomial.map (IsLocalRing.residue R) Q).totalDegree ≤ d := by
  classical
  obtain ⟨α,hα,hc⟩ := hbad
  have hfail : ¬MvPolynomial.C (π^(b*d+1)) ∣ scalePoly (π^b) F := by
    intro hdiv
    have h := (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp hdiv α
    rw [coeff_scalePoly,← pow_mul] at h
    have hh := (pow_dvd_pow π (Nat.succ_le_succ (Nat.mul_le_mul_left b hα))).trans h
    rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at hh
    obtain ⟨v,hv⟩ := hh
    exact hc (by rw [hv,map_mul,hπ,zero_mul])
  obtain ⟨a,ha,Q,hQ,hprim⟩ := primitive_part π hgen _ _ hfail
  refine ⟨a,ha,Q,hQ,hprim,?_⟩
  apply Finset.sup_le
  intro β hβ
  rw [order_sum]
  by_contra! hh
  have hbound : a+1 ≤ b*order β := ha.trans_lt (Nat.mul_lt_mul_of_pos_left hh hb)
  have hcoef := congrArg (MvPolynomial.coeff β) hQ
  simp only [coeff_scalePoly,← pow_mul,MvPolynomial.coeff_C_mul] at hcoef
  have hd := dvd_mul_of_dvd_left (pow_dvd_pow π hbound) (F.coeff β)
  rw [hcoef,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at hd
  obtain ⟨v,hv⟩ := hd
  exact (MvPolynomial.mem_support_iff.mp hβ) (by rw [MvPolynomial.coeff_map,hv,map_mul,hπ,zero_mul])

#print axioms uniformizer_divides
#print axioms primitive_part
#print axioms normalize_low_error

end Paper7.RadixGrid
