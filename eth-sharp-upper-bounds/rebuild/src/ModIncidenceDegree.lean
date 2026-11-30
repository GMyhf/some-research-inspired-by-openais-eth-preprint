import ModParityJet
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Degree bookkeeping for the original shared-order sparse parity construction.
Source adapted from CP74 Paper7/MainParityDegree.lean: coefficients now live in the actual truncated finite ring, with independent working width and total order. -/

namespace SharpETH.Compact.ModDegree
open scoped BigOperators Polynomial
open Polynomial Paper7.MainParity

variable {U : Type} {w : ℕ}
abbrev MV (U : Type) (w : ℕ) := MvPolynomial U (Coeff w)

noncomputable def evalDigit (p : ℤ[X]) (y : MV U w) : MV U w :=
  p.eval₂ (MvPolynomial.C.comp (Int.castRingHom (Coeff w))) y

theorem digit_substitution_degree (p : ℤ[X]) (y : MV U w) :
    (evalDigit p y).totalDegree≤p.natDegree*y.totalDegree := by
  classical
  rw [evalDigit,eval₂_eq_sum]
  unfold Polynomial.sum
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [RingHom.comp_apply,MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ (le_natDegree_of_mem_supp j hj))

noncomputable def trackMV (d : ℕ) (y : MV U w) : Polynomial (MV U w) :=
  ∑ j∈Finset.range (d+1), monomial j (evalDigit (digit (printed d) j) y*(evalDigit h y)^j)

def Layers (k count : ℕ) (p : Polynomial (MV U w)) := ∀j, (p.coeff j).totalDegree≤k*(count+2*j)

theorem track_layers (d : ℕ) (y : MV U w) (k : ℕ) (hy : y.totalDegree≤k) :
    Layers k 1 (trackMV d y) := by
  intro j
  have hc : (trackMV d y).coeff j=if j<d+1 then evalDigit (digit (printed d) j) y*(evalDigit h y)^j else 0 := by
    simp [trackMV,finset_sum_coeff,coeff_monomial]
  rw [hc]
  split
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    have he := (digit_substitution_degree (digit (printed d) j) y).trans (Nat.mul_le_mul (digit_degree ..) hy)
    have hh := (digit_substitution_degree h y).trans (Nat.mul_le_mul_left _ hy)
    rw [h_degree] at hh
    have hp := (MvPolynomial.totalDegree_pow (evalDigit h y) j).trans (Nat.mul_le_mul_left _ hh)
    calc
      _ ≤ 1*k+j*(2*k) := Nat.add_le_add he hp
      _ = _ := by ring
  · simp

theorem layers_one (k : ℕ) : Layers (U := U) (w := w) k 0 1 := by
  intro j
  simp [coeff_one]
  split <;> simp

theorem layers_mul {p q : Polynomial (MV U w)} {k a b : ℕ} (hp : Layers k a p) (hq : Layers k b q) :
    Layers k (a+b) (p*q) := by
  intro j
  rw [coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hm := Nat.add_le_add (hp s.1) (hq s.2)
  apply hm.trans_eq
  rw [← Finset.mem_antidiagonal.mp hs]
  ring

theorem layers_product {F : Type} (s : Finset F) (p : F→Polynomial (MV U w)) (k : ℕ)
    (h : ∀f∈s, Layers k 1 (p f)) : Layers k s.card (∏ f∈s, p f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using layers_one k
  | insert v s hv ih =>
    rw [Finset.card_insert_of_notMem hv,Finset.prod_insert hv,Nat.add_comm]
    exact layers_mul (h v (Finset.mem_insert_self ..)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))



noncomputable def ringAt (ell : ℕ) : Coeff w→+*Jet w ell := (takeJet w ell).comp C

noncomputable def collapse (ell : ℕ) : Polynomial (MV U w)→+*MvPolynomial U (Jet w ell) :=
  eval₂RingHom (MvPolynomial.map (ringAt ell)) (MvPolynomial.C (takeJet w ell X))

theorem root_power (w ell j : ℕ) (hj : ell≤j) : ((takeJet w ell X : Jet w ell)^j)=0 := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add,←map_pow]
  have hz : takeJet w ell ((X:(Coeff w)[X])^ell)=0 := AdjoinRoot.mk_self
  rw [hz,zero_mul]

theorem collapsed_degree (d m k : ℕ) (p : Polynomial (MV U w)) (hp : Layers k m p) :
    (collapse (d+1) p).totalDegree ≤ k*(m+2*d) := by
  classical
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  rw [map_mul,map_pow]
  simp only [collapse,coe_eval₂RingHom,eval₂_C,eval₂_X]
  rw [← map_pow (MvPolynomial.C : Jet w (d+1)→+*MvPolynomial U _) (takeJet w (d+1) X) j]
  by_cases hj : d+1≤j
  · simp [root_power _ _ _ hj]
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,add_zero]
    have hm : (MvPolynomial.map (ringAt (d+1)) (p.coeff j)).totalDegree ≤ (p.coeff j).totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset ..)
    exact (hm.trans (hp j)).trans (Nat.mul_le_mul_left _ (by omega))

theorem product_incidence_degree {F : Type} [Fintype F] (d k : ℕ) (y : F→MV U w)
    (hy : ∀f,(y f).totalDegree≤k) :
    (∏ f, collapse (d+1) (trackMV d (y f))).totalDegree≤k*(Fintype.card F+2*d) := by
  rw [←map_prod]
  exact collapsed_degree _ _ _ _ (layers_product _ _ _ (fun f _ => track_layers d (y f) k (hy f)))

end SharpETH.Compact.ModDegree

#print axioms SharpETH.Compact.ModDegree.digit_substitution_degree
#print axioms SharpETH.Compact.ModDegree.product_incidence_degree


