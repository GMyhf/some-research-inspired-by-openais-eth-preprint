import Paper7.FinitePrecisionNormalization

/-! The zero-prefix BT case. A single product test point serves every
possible trace, while the leading precision term is bd, independent of
the number of realized traces. -/

namespace Paper7.RadixGrid

open scoped BigOperators

variable {I T R : Type*} [Fintype I] [Fintype T] [CommRing R] [IsDomain R] [IsLocalRing R]

/-- Simultaneous primitive factors and a single common grid witness. Membership
in the product grid is a conclusion. Every factor is a tested numerical value. -/
theorem simultaneous_primitive_sample (q : ℕ) (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d)))
    (Q : T→MvPolynomial I R) (prim : ∀ t, MvPolynomial.map (IsLocalRing.residue R) (Q t) ≠ 0)
    (D : ℕ) (sumdeg : (∑ t,(MvPolynomial.map (IsLocalRing.residue R) (Q t)).totalDegree) ≤ D) :
    ∃ u : I→ℕ, (∑ i,u i) ≤ D ∧ ∀t, ¬π^(factorialLoss q D+1) ∣
      MvPolynomial.eval (fun i => node q hq π digit (u i)) (Q t) := by
  classical
  let P := ∏ t, Q t
  have rp : MvPolynomial.map (IsLocalRing.residue R) P ≠ 0 := by
    simpa only [P,map_prod] using Finset.prod_ne_zero_iff.mpr (fun t _ => prim t)
  have rd : (MvPolynomial.map (IsLocalRing.residue R) P).totalDegree ≤ D := by
    simp only [P,map_prod]
    exact (MvPolynomial.totalDegree_finset_prod _ _).trans sumdeg
  obtain ⟨u,hu,hn⟩ := primitive_sample q hq π hπ0 hπ digit h0 hsep P rp D rd
  refine ⟨u,hu,fun t ht => hn ?_⟩
  rw [show P=∏ t,Q t from rfl,map_prod]
  exact ht.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))

/-- At p ≥ 1+bd+W_q(Jd), an actual realized selected trace has all low
error coefficients zero in the residue field. Both input behavior and the
realizing point are included. Selectors may inspect arbitrary information. -/
theorem bounded_trace_zero_prefix (q : ℕ) (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (hgen : ∀ z, IsLocalRing.residue R z=0 → π∣z)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d)))
    (b d p : ℕ) (hb : 0<b) (hp : b*d+factorialLoss q (Fintype.card T*d)+1≤p)
    (E : T→MvPolynomial I R) (selector : (I→ℕ)→T)
    (realized : ∀t, ∃u, (∑ i,u i) ≤ Fintype.card T*d ∧ selector u=t)
    (works : ∀u, (∑ i,u i) ≤ Fintype.card T*d → π^p ∣
      MvPolynomial.eval (fun i => π^b*node q hq π digit (u i)) (E (selector u))) :
    ∃ t u, (∑ i,u i) ≤ Fintype.card T*d ∧ selector u=t ∧
      ∀ α, order α ≤ d → IsLocalRing.residue R ((E t).coeff α)=0 := by
  classical
  have hex : ∃t, ∀α, order α ≤ d → IsLocalRing.residue R ((E t).coeff α)=0 := by
    by_contra! hbad
    choose a ha Q hQ hprim hdeg using (fun t =>
      normalize_low_error π hπ0 hπ hgen b d hb (E t) (hbad t))
    let D := Fintype.card T*d
    have hsum : (∑ t,(MvPolynomial.map (IsLocalRing.residue R) (Q t)).totalDegree) ≤ D := by
      have hh := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hdeg t)
      simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,D] using hh
    obtain ⟨u,hu,hcommon⟩ := simultaneous_primitive_sample q hq π hπ0 hπ digit h0 hsep Q hprim D hsum
    let t := selector u
    have hreal := works u hu
    have heval := congrArg (MvPolynomial.eval (fun i => node q hq π digit (u i))) (hQ t)
    simp only [eval_scalePoly,map_mul,MvPolynomial.eval_C] at heval
    change π^p ∣ MvPolynomial.eval _ (E t) at hreal
    rw [heval] at hreal
    have hbound : a t+(factorialLoss q D+1) ≤ p := by have hh := ha t; dsimp [D]; omega
    have hres := (pow_dvd_pow π hbound).trans hreal
    rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at hres
    exact hcommon t hres
  obtain ⟨t,ht⟩ := hex
  obtain ⟨u,hu,hsel⟩ := realized t
  exact ⟨t,u,hu,hsel,ht⟩

#print axioms simultaneous_primitive_sample
#print axioms bounded_trace_zero_prefix

end Paper7.RadixGrid
