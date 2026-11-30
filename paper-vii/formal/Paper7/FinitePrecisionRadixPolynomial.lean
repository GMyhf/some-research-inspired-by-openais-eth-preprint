import Paper7.FinitePrecisionRadixSharp

/-! Quotient-valued simplex extraction and its attained scaled-ball polynomial witness. -/

namespace Paper7.RadixGrid

open scoped BigOperators

theorem factorialLoss_mono (q : ℕ) (hq : 1<q) {k d : ℕ} (h : k ≤ d) :
    factorialLoss q k ≤ factorialLoss q d := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (factorialLoss_superadd q hq k l)

variable {I R : Type*} [Fintype I] [CommRing R] [IsDomain R] [IsLocalRing R]

theorem node_injective (q : ℕ) (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d))) :
    Function.Injective (node q hq π digit) := by
  intro u v he
  by_contra huv
  let H := max u v + 1
  have hb : H ≤ q^H := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hq _)
  have h := difference_associated q hq π hπ digit h0 hsep H u v
    ((Nat.lt_succ_of_le (le_max_left u v)).trans_le hb)
    ((Nat.lt_succ_of_le (le_max_right u v)).trans_le hb) huv
  rw [he,sub_self] at h
  exact (pow_ne_zero _ hπ0) (h.eq_zero_iff.mp rfl)

/-- Arbitrary degrees, coefficients already in the finite quotient, and only
observations on the simplex of total node-index at most d. -/
theorem residue_simplex_jet (q : ℕ) (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d)))
    (b p d : ℕ) (hb : 0<b) (hp : factorialLoss q d + b*d+1 ≤ p)
    (F G : MvPolynomial I (R ⧸ Ideal.span ({π^p} : Set R)))
    (heq : ∀ u : I→ℕ, (∑ i,u i) ≤ d →
      MvPolynomial.eval (fun i => Ideal.Quotient.mk _ (π^b*node q hq π digit (u i))) F =
      MvPolynomial.eval (fun i => Ideal.Quotient.mk _ (π^b*node q hq π digit (u i))) G)
    (α : I →₀ ℕ) (hα : (∑ i, α i)≤d) :
    ScaledGridTransfer.residueProjection π p (by omega) (F.coeff α) =
    ScaledGridTransfer.residueProjection π p (by omega) (G.coeff α) := by
  have hprec : (∑ i, factorialLoss q (α i))+b*(∑ i,α i)+1 ≤ p :=
    (Nat.succ_le_succ (Nat.add_le_add ((sum_factorialLoss q hq α).trans (factorialLoss_mono q hq hα))
      (Nat.mul_le_mul_left b hα))).trans hp
  exact ScaledGridTransfer.residue_coefficient_from_box α (fun _ j => node q hq π digit j)
    (fun _ => (node_injective q hq π hπ0 hπ digit h0 hsep).comp Fin.val_injective)
    π hπ0 b hb (fun i => factorialLoss q (α i)) (fun i j => denominator_dvd q (α i) hq π hπ digit h0 hsep j)
    p hprec F G (fun u => heq (fun i => (u i).val)
      ((Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (u i).isLt)).trans hα))

noncomputable def scaledWitness (q : ℕ) (hq : 1<q) (π : R) (digit : Fin q→R)
    (b : ℕ) (α : I →₀ ℕ) : MvPolynomial I R :=
  ∏ i, ∏ j ∈ Finset.range (α i), (MvPolynomial.X i - MvPolynomial.C (π^b*node q hq π digit j))

omit [IsDomain R] [IsLocalRing R] in
theorem scaledWitness_eval (q : ℕ) (hq : 1<q) (π : R) (digit : Fin q→R)
    (b : ℕ) (α : I →₀ ℕ) (z : I→R) :
    MvPolynomial.eval (fun i => π^b*z i) (scaledWitness q hq π digit b α) =
      π^(b*(∑ i, α i)) * ∏ i, productAt q hq π digit (α i) (z i) := by
  classical
  simp only [scaledWitness,map_prod,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,← mul_sub,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,productAt,← pow_mul,Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_sum]

omit [IsDomain R] in
theorem scaledWitness_residue (q : ℕ) (hq : 1<q) (π : R) (hπ : IsLocalRing.residue R π=0)
    (digit : Fin q→R) (b : ℕ) (hb : 0<b) (α : I→₀ℕ) :
    MvPolynomial.map (IsLocalRing.residue R) (scaledWitness q hq π digit b α) = MvPolynomial.monomial α 1 := by
  classical
  simp only [scaledWitness,map_prod,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,map_mul,map_pow,hπ,
    zero_pow hb.ne',zero_mul,map_zero,sub_zero,Finset.prod_const,Finset.card_range,
    MvPolynomial.monic_monomial_eq]
  exact (Finsupp.prod_fintype α _ (fun _ => pow_zero _)).symm

/-- The same polynomial has a unit target coefficient, vanishes throughout
the entire scaled ball at the preceding precision, and at the endpoint has
exactly that valuation. The witness is independent of the input table. -/
theorem scaled_ball_sharpness (q : ℕ) (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun d => IsLocalRing.residue R (digit d)))
    (hcover : ∀ z : R, ∃ t, π ∣ z-digit t) (b : ℕ) (hb : 0<b) (α : I→₀ℕ) :
    let e := b*(∑ i,α i) + ∑ i, factorialLoss q (α i)
    let P := scaledWitness q hq π digit b α
    IsLocalRing.residue R (P.coeff α) = 1 ∧
    (∀ z : I→R, π^e ∣ MvPolynomial.eval (fun i => π^b*z i) P) ∧
    ¬ π^(e+1) ∣ MvPolynomial.eval (fun i => π^b*node q hq π digit (α i)) P := by
  classical
  dsimp only
  constructor
  · have hc := congrArg (MvPolynomial.coeff α) (scaledWitness_residue q hq π hπ digit b hb α)
    simpa only [MvPolynomial.coeff_map,MvPolynomial.coeff_monomial,if_true] using hc
  constructor
  · intro z
    rw [scaledWitness_eval,pow_add,← Finset.prod_pow_eq_pow_sum]
    exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ (fun i _ =>
      ball_product_divisible q hq π hπ digit h0 hsep hcover (α i) (z i)))
  · rw [scaledWitness_eval]
    have ha := Associated.prod Finset.univ _ _ (fun i _ =>
      ball_product_at_node q hq π hπ digit h0 hsep (α i))
    rw [Finset.prod_pow_eq_pow_sum] at ha
    have hh := (Associated.refl (π^(b*∑ i,α i))).mul_mul ha
    rw [← pow_add] at hh
    intro hd
    have hz := hh.dvd_iff_dvd_right.mp hd
    have hn : ¬IsUnit π := fun u => ((IsLocalRing.residue_ne_zero_iff_isUnit π).mpr u) hπ
    exact (Nat.not_succ_le_self _) ((pow_dvd_pow_iff hπ0 hn).mp hz)

#print axioms residue_simplex_jet
#print axioms scaledWitness_residue
#print axioms scaled_ball_sharpness

end Paper7.RadixGrid
