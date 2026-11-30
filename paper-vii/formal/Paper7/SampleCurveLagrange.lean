import Paper7.SampleCurveDenominator
import Mathlib.Algebra.Polynomial.Roots

/-! A scaled highest divided difference of an integral polynomial is divisible
by its common dyadic denominator. The proof uses a monic polynomial remainder. -/

namespace Paper7.SampleCurve

open Finset Polynomial
open TruncatedProbeMenu (Base)
open scoped BigOperators

noncomputable def vanishing (S : Finset ℕ) : Polynomial Base := ∏ x ∈ S, (X-C (x:Base))

theorem vanishing_monic (S : Finset ℕ) : (vanishing S).Monic := monic_prod_X_sub_C _ _

theorem vanishing_degree (S : Finset ℕ) : (vanishing S).natDegree=S.card :=
  natDegree_finset_prod_X_sub_C_eq_card _ _

theorem vanishing_root {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : (vanishing S).eval (x:Base)=0 := by
  simp only [vanishing,eval_prod,eval_sub,eval_X,eval_C]
  exact prod_eq_zero hx (sub_self _)

theorem vanishing_diagonal (S : Finset ℕ) (x : ℕ) :
    (vanishing (S.erase x)).eval (x:Base) = ((denominator S x : ℤ):Base) := by
  simp [vanishing,denominator,eval_prod]

private theorem cast_inj : Function.Injective (fun x:ℕ => (x:Base)) := by
  intro a b h
  have e : algebraMap ℤ Base (a:ℤ) = algebraMap ℤ Base (b:ℤ) := by simpa only [eq_intCast,Int.cast_natCast] using h
  exact Nat.cast_injective (R:=ℤ) (IsLocalization.injective Base PromisePrecision.odd_regular e)

/-- Root counting at the original measured scalar integers (without extending scalars). -/
theorem unique {S : Finset ℕ} {F G : Polynomial Base}
    (df : F.natDegree<S.card) (dg : G.natDegree<S.card)
    (eqn : ∀x∈S,F.eval (x:Base)=G.eval (x:Base)) : F=G := by
  classical
  by_contra he
  have hn := sub_ne_zero.mpr he
  have hroot : (S.image (fun x:ℕ => (x:Base))).val ⊆ (F-G).roots := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_roots hn).mpr (by simp only [IsRoot,eval_sub,eqn x hx,sub_self])
  have count := card_le_degree_of_subset_roots hroot
  rw [card_image_of_injective S cast_inj] at count
  exact (not_le.mpr ((natDegree_sub_le F G).trans_lt (max_lt df dg))) count

/-- This weighted functional applies to an arbitrary polynomial numerator; its
degree and its values outside the measured promise are unrestricted. -/
theorem integral_difference {S : Finset ℕ} (hs : S.Nonempty) (D : ℕ) (w : ℕ → Base)
    (hw : ∀x∈S,w x * ((denominator S x:ℤ):Base) = 2^D) (P : Polynomial Base) :
    (2:Base)^D ∣ ∑ x ∈ S, w x * P.eval (x:Base) := by
  classical
  let k := S.card-1
  let F := ∑x ∈ S, C (w x * P.eval (x:Base)) * vanishing (S.erase x)
  let R := P %ₘ vanishing S
  have hd (x : ℕ) (hx : x∈S) : (vanishing (S.erase x)).natDegree=k :=
    (vanishing_degree _).trans (card_erase_of_mem hx)
  have hpos := hs.card_pos
  have df : F.natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro x hx
    exact (natDegree_C_mul_le _ _).trans_eq (hd _ hx)
  have vne : vanishing S ≠ 1 := by
    intro he
    have e := congrArg Polynomial.natDegree he
    rw [vanishing_degree,natDegree_one] at e
    omega
  have dr : R.natDegree < S.card := (natDegree_modByMonic_lt P (vanishing_monic S) vne).trans_eq (vanishing_degree S)
  have idn : F=C ((2:Base)^D)*R := by
    apply unique (df.trans_lt (by dsimp only [k];omega)) ((natDegree_C_mul_le _ _).trans_lt dr)
    intro x hx
    have er : R.eval (x:Base)=P.eval (x:Base) := by
      rw [show R=P-vanishing S*(P /ₘ vanishing S) from modByMonic_eq_sub_mul_div P (vanishing_monic S)]
      simp [vanishing_root hx]
    simp only [F,eval_finset_sum,eval_mul,eval_C,er]
    rw [sum_eq_single_of_mem x hx]
    · rw [vanishing_diagonal, mul_right_comm,hw x hx]
    · intro y _ hy
      rw [vanishing_root (mem_erase.mpr ⟨hy.symm,hx⟩),mul_zero]
  have ec := congrArg (fun q : Polynomial Base => q.coeff k) idn
  simp only [F,finset_sum_coeff,coeff_C_mul] at ec
  have em (x : ℕ) (hx : x ∈ S) : (vanishing (S.erase x)).coeff k=1 := by
    rw [← hd x hx,coeff_natDegree]
    exact vanishing_monic _
  refine ⟨R.coeff k,?_⟩
  convert ec using 1
  exact sum_congr rfl fun x hx => (by rw [em x hx,mul_one])

#print axioms integral_difference

end Paper7.SampleCurve
