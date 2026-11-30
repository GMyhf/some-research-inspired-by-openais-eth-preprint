import Paper7.FinitePrecisionRadixPolynomial
import Mathlib.FieldTheory.Finite.Basic

/-! The second X4 sharpness example on all unscaled inputs at b=1.
The exact residue polynomial and its signed coefficient are derived
from the genuine digit enumeration over the full finite residue field. -/

namespace Paper7.RadixGrid

open scoped BigOperators
open MvPolynomial

theorem factorialLoss_mul_base (q : ℕ) (hq : 1<q) (k : ℕ) :
    factorialLoss q (q*k)=k+factorialLoss q k := by
  let H := q*k+k+1
  rw [← floorLoss_stable q hq (q*k) (H+1) (by dsimp [H];omega),
    ← floorLoss_stable q hq k H (by dsimp [H];omega)]
  simp only [floorLoss,Finset.sum_range_succ',Nat.zero_add,pow_one,Nat.mul_div_cancel_left _ (by omega : 0<q)]
  rw [Nat.add_comm k]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ',Nat.mul_div_mul_left _ _ (by omega)]

variable {I R : Type*} [Fintype I] [CommRing R] [IsDomain R] [IsLocalRing R]

omit [IsDomain R] in
private theorem residue_digits_onto {q : ℕ} (π : R) (hπ : IsLocalRing.residue R π=0)
    (digit : Fin q→R) (hcover : ∀z : R, ∃t,π∣z-digit t) :
    Function.Surjective (fun t => IsLocalRing.residue R (digit t)) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t,w,hw⟩ := hcover x
  refine ⟨t,?_⟩
  have he := congrArg (IsLocalRing.residue R) hw
  rw [map_sub,map_mul,hπ,zero_mul,sub_eq_zero] at he
  exact he.symm

private theorem field_block {F : Type*} [Field F] (q : ℕ) (hq : 1<q)
    (f : Fin q→F) (hf : Function.Bijective f) :
    (∏ t, (Polynomial.X-Polynomial.C (f t)))=(Polynomial.X^q-Polynomial.X : Polynomial F) := by
  classical
  let e := Equiv.ofBijective f hf
  letI : Fintype F := Fintype.ofEquiv (Fin q) e
  have hc : Fintype.card F=q := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  let P : Polynomial F := Polynomial.X^q-Polynomial.X
  have hroots : P.roots=Finset.univ.val := by simpa only [P,hc] using FiniteField.roots_X_pow_card_sub_X F
  have hm : P.Monic := Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hq)
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    (show P.roots.card=P.natDegree from by
      rw [hroots,Finset.card_val,Finset.card_univ,hc]
      exact (FiniteField.X_pow_card_sub_X_natDegree_eq F hq).symm)
  rw [hroots] at hp
  exact (e.prod_comp (fun x : F => Polynomial.X-Polynomial.C x)).trans hp

omit [Fintype I] [IsDomain R] in
private theorem polynomial_blocks {q : ℕ} (hq : 1<q) (π : R)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun x => IsLocalRing.residue R (digit x)))
    (hcover : ∀z : R, ∃t,π∣z-digit t) (i : I) (k : ℕ) :
    (∏ j∈Finset.range (q*k),(X i-C (IsLocalRing.residue R (node q hq π digit j)))) =
      ((X i)^q-X i : MvPolynomial I (IsLocalRing.ResidueField R))^k := by
  classical
  let f (t : Fin q) := IsLocalRing.residue R (digit t)
  have hnode (j) : IsLocalRing.residue R (node q hq π digit j)=f (digitIndex q hq j) := by
    rw [node_unfold _ _ _ _ h0,map_add,map_mul,hπ,zero_mul,add_zero]
  have b (s : ℕ) : (∏ j∈Finset.range q,(X i-C (f (digitIndex q hq (q*s+j))))) =
      ((X i)^q-X i : MvPolynomial I (IsLocalRing.ResidueField R)) := by
    have hd (j : Fin q) : digitIndex q hq (q*s+j.val)=j := by
      apply Fin.ext
      simp [digitIndex,Nat.mod_eq_of_lt j.isLt]
    rw [← Fin.prod_univ_eq_prod_range]
    simp only [hd]
    let φ := Polynomial.eval₂RingHom (C : IsLocalRing.ResidueField R→+*MvPolynomial I _) (X i)
    have hb := congrArg φ (field_block q hq f ⟨hsep,residue_digits_onto π hπ digit hcover⟩)
    simpa only [φ,map_prod,map_sub,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C,map_pow] using hb
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.prod_range_add,ih,pow_succ]
    congr 1
    simpa only [hnode] using b k

noncomputable def unscaledWitness {q : ℕ} (hq : 1<q) (π : R) (digit : Fin q→R)
    (α : I→₀ℕ) : MvPolynomial I R :=
  ∏ i,∏j∈Finset.range (q*α i),(X i-C (node q hq π digit j))

omit [IsDomain R] in
/-- The whole-ring counterexample. Its exact signed residue coefficient
is independent of the system of representatives. -/
theorem unscaled_ring_sharpness {q : ℕ} (hq : 1<q) (π : R)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun x => IsLocalRing.residue R (digit x)))
    (hcover : ∀z : R, ∃t,π∣z-digit t) (α : I→₀ℕ) :
    let P := unscaledWitness hq π digit α
    MvPolynomial.map (IsLocalRing.residue R) P = ∏i,((X i)^q-X i)^(α i) ∧
    IsLocalRing.residue R (coeff α P) = (-1)^(∑i,α i) ∧
    ∀x : I→R,π^((∑i,α i)+∑i,factorialLoss q (α i))∣eval x P := by
  classical
  dsimp only
  have hred : MvPolynomial.map (IsLocalRing.residue R) (unscaledWitness hq π digit α) =
      ∏i,((X i)^q-X i)^(α i) := by
    simp only [unscaledWitness,map_prod,map_sub,map_X,map_C]
    exact Finset.prod_congr rfl (fun i _ => polynomial_blocks hq π hπ digit h0 hsep hcover i (α i))
  refine ⟨hred,?_,?_⟩
  · rw [← coeff_map,hred]
    let K := IsLocalRing.ResidueField R
    have hx (i : I) : ((X i)^q-X i : MvPolynomial I K)=X i*(X i^(q-1)-1) := by
      have e : q-1+1=q := by omega
      conv_lhs => rw [← e,pow_succ]
      ring
    simp only [hx,mul_pow,Finset.prod_mul_distrib]
    have hm : (∏i,(X i : MvPolynomial I K)^(α i))=monomial α 1 := by
      rw [monic_monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hm]
    have he := MvPolynomial.coeff_monomial_mul 0 α (1 : K) (∏i,(X i^(q-1)-1)^(α i))
    rw [add_zero] at he
    rw [he]
    simp only [one_mul,← constantCoeff_eq,map_prod,map_pow,map_sub,constantCoeff_X,
      zero_pow (by omega : q-1≠0),map_one,zero_sub,Finset.prod_pow_eq_pow_sum]
  · intro x
    simp only [unscaledWitness,map_prod,map_sub,eval_X,eval_C]
    rw [← Finset.sum_add_distrib,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    rw [← factorialLoss_mul_base q hq (α i)]
    exact ball_product_divisible q hq π hπ digit h0 hsep hcover (q*α i) (x i)

#print axioms factorialLoss_mul_base
#print axioms unscaled_ring_sharpness

end Paper7.RadixGrid
