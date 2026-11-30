import Paper7.AlgebraDiagonal
import Paper7.AlgebraPacking
import Mathlib.Algebra.Order.Floor.Div

/-! D7a and the mixed-ring triangular part of NB5b. The final theorems
quantify over literal quotient rings at every positive precision, every
positive truncation length, and every monic coefficient polynomial with
irreducible reduction modulo two. -/

namespace Paper7.AlgebraCapacity

open Polynomial
open scoped Polynomial BigOperators

variable {D K : Type*} [CommRing D] [Field K] {p ell : ℕ}

noncomputable def jetResidue (w : CoefficientWord D K p) (hl : 0 < ell) :
    Jet D ell →+* K := w.red.comp (jetConstant hl)

theorem jetResidue_onto (w : CoefficientWord D K p) (hl : 0 < ell) :
    Function.Surjective (jetResidue w hl) := w.onto.comp (jetConstant_surjective hl)

theorem jetResidue_detects_units (w : CoefficientWord D K p) (hl : 0 < ell)
    (x : Jet D ell) (hx : jetResidue w hl x ≠ 0) : IsUnit x := by
  exact isUnit_of_nilpotent_kernel (jetV D ell) (jetConstant hl) (jetConstant_surjective hl)
    (jetConstant_kernel hl) ⟨ell, jetV_pow D ell⟩ x
      (isUnit_of_nilpotent_kernel 2 w.red w.onto w.kernel ⟨p,w.truncates⟩ _
        (isUnit_iff_ne_zero.mpr hx))

theorem jet_equality_iff (w : CoefficientWord D K p) (hl : 0 < ell) (n h : ℕ) :
    EqualityTable (Jet D ell) n h ↔ n ≤ h * min p ell := by
  constructor
  · rintro ⟨L,B,hoff,hnz⟩
    exact strict_diagonal_bound (jetResidue w hl) (jetResidue_detects_units w hl)
      (jet_ideal_generators 2 w.red w.onto w.kernel w.truncates hl) L B hoff hnz
  · exact jet_equality_construct w

/-- The full residue alphabet multiplies any nonzero word into |K| distinct
values. A cut word has |K|^(p ell) values in the unramified presentation. -/
theorem jet_triangular_iff [Finite D] [Finite K] (w : CoefficientWord D K p)
    (hcard : Nat.card D = Nat.card K ^ p) (hl : 0 < ell) (n h : ℕ) :
    TriangularTable (Jet D ell) n h ↔ n ≤ h * (p*ell) := by
  classical
  constructor
  · rintro ⟨L,B,hu,hnz⟩
    letI : Nontrivial D := nontrivial_of_ne _ _ w.lastNonzero
    letI : Finite (Jet D ell) := finite_monic_quotient (monic_X_pow ell)
    letI := Fintype.ofFinite (Jet D ell)
    letI := Fintype.ofFinite K
    choose lift hlift using jetResidue_onto w hl
    have hinj (i : Fin n) : Function.Injective (fun t : K => cutValue L B i i * lift t) := by
      intro a b hab
      by_contra hn
      have hunit := jetResidue_detects_units w hl (lift a-lift b) (by
        rw [map_sub, hlift, hlift]; exact sub_ne_zero.mpr hn)
      dsimp only at hab
      have hzero : cutValue L B i i * (lift a-lift b) = 0 := by rw [mul_sub, hab, sub_self]
      exact hnz i (hunit.mul_left_injective (by simpa only [zero_mul] using hzero : cutValue L B i i * (lift a - lift b) = 0 * (lift a - lift b)))
    have hcount := triangular_alphabet_bound L B (fun _ => K) (fun _ t => lift t) hu hinj
    have hJ : Nat.card (Jet D ell) = Nat.card K ^ (p*ell) := by
      rw [card_monic_quotient (monic_X_pow ell), hcard, natDegree_X_pow, pow_mul]
    have hcnt : Nat.card K ^ n ≤ Nat.card (Jet D ell) ^ h := by
      simpa [Nat.card_eq_fintype_card] using hcount
    rw [hJ, ← pow_mul] at hcnt
    have hK : 1 < Nat.card K := by simpa [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := K))
    simpa [Nat.mul_comm h] using (Nat.pow_le_pow_iff_right hK).mp hcnt
  · exact jet_triangular_construct w

theorem unit_equality_iff_of_finite {R : Type*} [CommRing R] [Finite R] [Nontrivial R] (n h : ℕ) :
    UnitEqualityTable R n h ↔ n ≤ h := by
  constructor
  · rintro ⟨L,B,hoff,hunit⟩
    letI := Fintype.ofFinite R
    exact triangular_unit_bound L B (fun i j hj => hoff i j (ne_of_gt hj)) hunit
  · exact unit_equality_construct

/-- The coefficient ring in the paper in its finite presentation. -/
abbrev MixedWord (p : ℕ) (f : (ZMod (2^p))[X]) (ell : ℕ) := Jet (AdjoinRoot f) ell

/-- Sharp necessity and sufficiency for the actual mixed ring, including
all unramified degrees. Only a monic lift of an irreducible mod-2
polynomial is an arithmetic hypothesis. -/
theorem mixed_equality_iff (p ell : ℕ) (hp : 0 < p) (hl : 0 < ell)
    (f : (ZMod (2^p))[X]) (hf : f.Monic) [Fact (Irreducible (f.map (binaryReduction p hp)))]
    (n h : ℕ) : EqualityTable (MixedWord p f ell) n h ↔ n ≤ h * min p ell :=
  jet_equality_iff (unramifiedWord (binaryWord p hp) f hf) hl n h

theorem mixed_triangular_iff (p ell : ℕ) (hp : 0 < p) (hl : 0 < ell)
    (f : (ZMod (2^p))[X]) (hf : f.Monic) [Fact (Irreducible (f.map (binaryReduction p hp)))]
    (n h : ℕ) : TriangularTable (MixedWord p f ell) n h ↔ n ≤ h * (p*ell) := by
  letI := finite_monic_quotient hf
  letI := finite_monic_quotient (hf.map (binaryReduction p hp))
  apply jet_triangular_iff (unramifiedWord (binaryWord p hp) f hf) _ hl
  rw [card_unramified p f hf, card_unramified_residue p hp f hf]

theorem mixed_unit_equality_iff (p ell : ℕ) (hp : 0 < p) (hl : 0 < ell)
    (f : (ZMod (2^p))[X]) (hf : f.Monic) [Fact (Irreducible (f.map (binaryReduction p hp)))]
    (n h : ℕ) : UnitEqualityTable (MixedWord p f ell) n h ↔ n ≤ h := by
  let w := unramifiedWord (binaryWord p hp) f hf
  letI := finite_monic_quotient hf
  letI : Finite (MixedWord p f ell) := finite_monic_quotient (monic_X_pow ell)
  letI : Nontrivial (MixedWord p f ell) :=
    nontrivial_of_ne _ _ (show (1 : MixedWord p f ell) ≠ 0 from fun he => by
      have hh := congrArg (jetResidue w hl) he
      simp at hh)
  exact unit_equality_iff_of_finite n h

/-- The complete dense mixed word has exactly e p ell binary coordinates. -/
theorem mixed_word_card (p ell : ℕ) (hp : 0 < p)
    (f : (ZMod (2^p))[X]) (hf : f.Monic) [Fact (Irreducible (f.map (binaryReduction p hp)))] :
    Nat.card (MixedWord p f ell) = 2^(f.natDegree*p*ell) := by
  let w := unramifiedWord (binaryWord p hp) f hf
  letI : Nontrivial (AdjoinRoot f) := nontrivial_of_ne _ _ w.lastNonzero
  rw [card_monic_quotient (monic_X_pow ell), natDegree_X_pow, card_unramified p f hf,
    ← pow_mul, ← pow_mul, Nat.mul_assoc]

/-- For positive symbol counts, the least dense full-word size at fixed
degree e and address count h is attained with both dimensions equal to the
ceiling. The feasible set records both positive dimensions. -/
theorem least_dense_word_cost (e n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    IsLeast {b : ℕ | ∃ p ell : ℕ, 0 < p ∧ 0 < ell ∧ n ≤ h*min p ell ∧ b = e*p*ell}
      (e*(n ⌈/⌉ h)*(n ⌈/⌉ h)) := by
  have hreq : n ≤ h*(n ⌈/⌉ h) := (ceilDiv_le_iff_le_mul hh).mp le_rfl
  have hpos : 0 < n ⌈/⌉ h := by
    by_contra! hz
    rw [Nat.le_zero.mp hz, Nat.mul_zero] at hreq
    omega
  refine ⟨⟨_,_,hpos,hpos,by simpa using hreq,rfl⟩, ?_⟩
  rintro b ⟨p,ell,_,_,hcap,rfl⟩
  have hsmall := (ceilDiv_le_iff_le_mul hh).mpr hcap
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hsmall.trans (min_le_left _ _)))
    (hsmall.trans (min_le_right _ _))

#print axioms jetResidue_onto
#print axioms jetResidue_detects_units
#print axioms jet_equality_iff
#print axioms jet_triangular_iff
#print axioms unit_equality_iff_of_finite
#print axioms mixed_equality_iff
#print axioms mixed_triangular_iff
#print axioms mixed_unit_equality_iff
#print axioms mixed_word_card
#print axioms least_dense_word_cost

end Paper7.AlgebraCapacity
