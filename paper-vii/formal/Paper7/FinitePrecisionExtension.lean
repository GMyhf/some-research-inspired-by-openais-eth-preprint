import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Construction, rank and cardinality of the residue extension used in
primitive-pair cancellation. All roots of the separable splitting
polynomial are fixed by a power of the field Frobenius. -/

namespace Paper7.RadixGrid

open Polynomial

variable (F : Type*) [Field F] [Fintype F]

noncomputable abbrev DigitExtension (e : ℕ) := SplittingField (X^(Fintype.card F)^e-X : Polynomial F)

theorem digitExtension_card (e : ℕ) (he : 0<e) :
    Nat.card (DigitExtension F e)=(Fintype.card F)^e := by
  classical
  let E := DigitExtension F e
  let P := (X^(Fintype.card F)^e-X : Polynomial F)
  letI : Fintype E := Fintype.ofFinite E
  have hP : P≠0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F he.ne' Fintype.one_lt_card
  obtain ⟨n,_,hn⟩ := FiniteField.card F (ringChar F)
  have hdiv : ringChar F∣(Fintype.card F)^e := by
    rw [hn];exact dvd_pow (dvd_pow (dvd_refl _) n.pos.ne') he.ne'
  have hcard := card_rootSet_eq_natDegree (galois_poly_separable (ringChar F) _ hdiv (K:=F))
    (SplittingField.splits P)
  have hdeg : P.natDegree=(Fintype.card F)^e :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq F he.ne' Fintype.one_lt_card
  have hroot (z : E) : z∈P.rootSet E ↔ z^(Fintype.card F)^e=z := by
    rw [mem_rootSet_of_ne hP]
    simp [P,sub_eq_zero]
  have hf : (FiniteField.frobeniusAlgHom F E)^e=1 := by
    apply AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet P)
    intro z hz
    change ((FiniteField.frobeniusAlgHom F E)^e) z = (1 : E→ₐ[F] E) z
    simpa only [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,AlgHom.one_apply]
      using (hroot z).mp hz
  have huniv : P.rootSet E=Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro z
    apply (hroot z).mpr
    simpa only [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,AlgHom.one_apply]
      using DFunLike.congr_fun hf z
  change Nat.card E=_
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (P.rootSet E)=P.natDegree at hcard
  have heq : (P.rootSet E) ≃ E := (Equiv.setCongr huniv).trans (Equiv.Set.univ E)
  exact (Fintype.card_congr heq).symm.trans (hcard.trans hdeg)

theorem digitExtension_rank (e : ℕ) (he : 0<e) : Module.finrank F (DigitExtension F e)=e := by
  classical
  letI := Fintype.ofFinite (DigitExtension F e)
  have h := digitExtension_card F e he
  rw [Nat.card_eq_fintype_card,@Module.card_eq_pow_finrank (K := F)] at h
  exact Nat.pow_right_injective Fintype.one_lt_card h

/-- The digit count may be smaller than the residue cardinality. -/
theorem digitExtension_large {q : ℕ} (hq : 1<q) (hsize : q≤Fintype.card F) (S : ℕ) :
    S<Nat.card (DigitExtension F (max 1 (Nat.clog q (S+1)))) := by
  rw [digitExtension_card _ _ (by omega)]
  have hh := Nat.le_pow_clog hq (S+1)
  have h1 := Nat.pow_le_pow_right (by omega : 0<q) (Nat.le_max_right 1 (Nat.clog q (S+1)))
  have h2 := Nat.pow_le_pow_left hsize (max 1 (Nat.clog q (S+1)))
  omega

#print axioms digitExtension_card
#print axioms digitExtension_rank
#print axioms digitExtension_large

end Paper7.RadixGrid
