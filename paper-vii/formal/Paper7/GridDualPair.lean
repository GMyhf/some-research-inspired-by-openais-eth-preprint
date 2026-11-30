import Paper7.AlgebraReadoutExamples
import Mathlib.Algebra.Polynomial.Roots

/-! The exact degree-K two-state dual pair on an actual K-point grid.
It works integrally for monic polynomials and does not use field division. -/

namespace Paper7.GridDualPair

open Polynomial
open scoped Polynomial BigOperators Classical

variable {R : Type*} [CommRing R] [Nontrivial R]

noncomputable def read (f : R[X]) (P : R[X]) : R := (P %ₘ f).coeff (f.natDegree-1)

theorem read_small (f : R[X]) (hf : f.Monic) (j : ℕ) (hj : j<f.natDegree) :
    read f (X^j)=if f.natDegree-1=j then 1 else 0 := by
  rw [read,(modByMonic_eq_self_iff hf).mpr (degree_lt_degree (by simpa using hj))]
  exact coeff_X_pow j _

theorem top_remainder (f : R[X]) (hf : f.Monic) : X^f.natDegree %ₘ f=X^f.natDegree-f := by
  have hd : (X^f.natDegree : R[X]).degree=f.degree := by
    rw [degree_X_pow,degree_eq_natDegree hf.ne_zero]
  have hlt := degree_sub_lt hd (monic_X_pow _).ne_zero ((monic_X_pow _).trans hf.symm)
  exact (div_modByMonic_unique 1 (X^f.natDegree-f) hf ⟨by ring,hd ▸ hlt⟩).2

theorem read_next (f : R[X]) (hf : f.Monic) (hpos : 0<f.natDegree) :
    read f (X^f.natDegree)=-f.coeff (f.natDegree-1) := by
  rw [read,top_remainder f hf,coeff_sub,coeff_X_pow,if_neg (by omega),zero_sub]

omit [Nontrivial R] in
theorem read_sub (f P Q : R[X]) : read f (P-Q)=read f P-read f Q := by
  simp only [read,sub_modByMonic,coeff_sub]

omit [Nontrivial R] in
theorem read_C_mul (f P : R[X]) (a : R) : read f (C a*P)=a*read f P := by
  rw [show C a*P=a • P by rw [smul_eq_C_mul]]
  change ((Polynomial.modByMonicHom f) (a • P)).coeff _=a*_
  rw [map_smul,coeff_smul,smul_eq_mul]
  rfl

noncomputable def left (z : Bool) : R[X] := if z then X else 1
noncomputable def right (f : R[X]) (z : Bool) : R[X] :=
  if z then X^(f.natDegree-2) else X^(f.natDegree-2)*(X+C (f.coeff (f.natDegree-1)))

theorem pairing (f : R[X]) (hf : f.Monic) (hk : 2≤f.natDegree) (a b : Bool) :
    read f (left a*right f b)=if a=b then 1 else 0 := by
  have hk0 := read_small f hf (f.natDegree-2) (by omega)
  have hk1 := read_small f hf (f.natDegree-1) (by omega)
  have hk2 := read_next f hf (by omega)
  have h1 : f.natDegree-2+1=f.natDegree-1 := by omega
  have hm1 : (X : R[X])*X^(f.natDegree-2)=X^(f.natDegree-1) := by
    rw [← pow_succ',h1]
  have hprod : (X : R[X])* (X^(f.natDegree-2)*
      (X+C (f.coeff (f.natDegree-1))))=
      X^f.natDegree-C (-f.coeff (f.natDegree-1))*X^(f.natDegree-1) := by
    rw [← mul_assoc,hm1,mul_add,← pow_succ,
      show f.natDegree-1+1=f.natDegree by omega]
    simp only [map_neg]
    ring
  cases a <;> cases b
  · simp only [left,right,Bool.false_eq_true,if_false,one_mul,if_true]
    have he : X^(f.natDegree-2)*(X+C (f.coeff (f.natDegree-1)))=
        X^(f.natDegree-1)-C (-f.coeff (f.natDegree-1))*X^(f.natDegree-2) := by
      rw [mul_add,← pow_succ,h1,map_neg]
      ring
    rw [he,read_sub,read_C_mul,hk0,hk1]
    simp [show f.natDegree-1≠f.natDegree-2 by omega]
  · simp only [left,right,Bool.false_eq_true,if_false,if_true,one_mul]
    rw [hk0,if_neg (by omega)]
  · simp only [left,right,Bool.false_eq_true,if_false,if_true]
    rw [hprod,read_sub,read_C_mul,hk2,hk1,if_pos rfl]
    simp
  · simp only [left,right,if_true,hm1,hk1]

noncomputable def vanishing (S : Finset R) : R[X] := ∏ a∈S, (X-C a)

theorem grid_pairing (S : Finset R) (hS : 2≤S.card) (a b : Bool) :
    read (vanishing S) (left a*right (vanishing S) b)=if a=b then 1 else 0 := by
  apply pairing _ (monic_prod_X_sub_C id S)
  simpa [vanishing] using hS

theorem printed_pair (S : Finset R) (hS : 0<S.card) :
    right (vanishing S) false=X^(S.card-2)*(X-C (∑ a∈S,a)) := by
  have hh := prod_X_sub_C_coeff_card_pred S id hS
  simp only [id_eq] at hh
  simp only [right,vanishing,Bool.false_eq_true,if_false,natDegree_finset_prod_X_sub_C_eq_card]
  rw [hh]
  simp only [map_neg,sub_eq_add_neg]

#print axioms top_remainder
#print axioms read_next
#print axioms pairing
#print axioms grid_pairing
#print axioms printed_pair

end Paper7.GridDualPair
