import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Preserve all strict signs while making every r-row minor of the
left factors invertible. The Vandermonde leading coefficient gives
only finitely many forbidden scalar perturbations. -/

noncomputable section
namespace Paper7.ReadoutForster
open scoped BigOperators Polynomial Matrix
variable {I J:Type*} [Fintype I] [Fintype J] {r:ℕ}

def submatrix (U:I→Fin r→ℝ) (s:Fin r↪I) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => U (s i) j

def FullSpark (U:I→Fin r→ℝ) := ∀s:Fin r↪I,(submatrix U s).det≠0

def mark (i:I) : ℝ := ((Fintype.equivFin I i).val:ℝ)
theorem mark_injective : Function.Injective (mark (I := I)) := by
  intro a b eq
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  change ((Fintype.equivFin I a).val:ℝ)=((Fintype.equivFin I b).val:ℝ) at eq
  exact_mod_cast eq

def perturb (U:I→Fin r→ℝ) (t:ℝ) (i:I) (j:Fin r) := t*(mark i)^j.val+U i j

def minorPolynomial (U:I→Fin r→ℝ) (s:Fin r↪I) : Polynomial ℝ :=
  (((Polynomial.X:Polynomial ℝ) • (Matrix.vandermonde (fun j => mark (s j))).map Polynomial.C)+(submatrix U s).map Polynomial.C).det

theorem minor_nonzero (U:I→Fin r→ℝ) (s:Fin r↪I) : minorPolynomial U s≠0 := by
  have top := Polynomial.coeff_det_X_add_C_card (Matrix.vandermonde (fun j => mark (s j))) (submatrix U s)
  have nz := Matrix.det_vandermonde_ne_zero_iff.mpr (mark_injective.comp s.injective)
  intro zero
  change (minorPolynomial U s).coeff (Fintype.card (Fin r))=_ at top
  rw [zero,Polynomial.coeff_zero] at top
  exact nz top.symm

theorem minor_eval (U:I→Fin r→ℝ) (s:Fin r↪I) (t:ℝ) :
    (minorPolynomial U s).eval t=(submatrix (perturb U t) s).det := by
  change Polynomial.evalRingHom t _=_
  rw [minorPolynomial,RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply,submatrix,perturb,Matrix.smul_apply,smul_eq_mul]

def Signs (H:I→J→ℝ) (U:I→Fin r→ℝ) (B:J→Fin r→ℝ) := ∀i j,0<H i j*(∑k,U i k*B j k)

theorem spark_perturbation [Nonempty I] [Nonempty J] (H:I→J→ℝ) (U:I→Fin r→ℝ) (B:J→Fin r→ℝ)
    (strict:Signs H U B) : ∃U':I→Fin r→ℝ,FullSpark U' ∧ Signs H U' B := by
  classical
  let base (p:I×J) := H p.1 p.2*(∑k,U p.1 k*B p.2 k)
  let slope (p:I×J) := H p.1 p.2*(∑k,(mark p.1)^k.val*B p.2 k)
  let safe (p:I×J) := base p/(1+|slope p|)
  let D := Finset.univ.inf' (Finset.univ_nonempty (α := I×J)) safe
  have pos : 0<D := by
    dsimp [D]; rw [Finset.lt_inf'_iff]
    intro p _; exact div_pos (strict p.1 p.2) (by positivity)
  let bad := Finset.univ.biUnion (fun s:Fin r↪I => (minorPolynomial U s).roots.toFinset)
  obtain ⟨t,inside,avoid⟩ := ((Set.Ioo_infinite pos).diff bad.finite_toSet).nonempty
  refine ⟨perturb U t,?_,?_⟩
  · intro s zero
    apply avoid
    apply Finset.mem_biUnion.mpr
    refine ⟨s,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (minor_nonzero U s)).mpr ?_)⟩
    exact (minor_eval U s t).trans zero
  · intro i j
    let p := (i,j)
    have bound : t<safe p := inside.2.trans_le (Finset.inf'_le safe (Finset.mem_univ p))
    have work := (lt_div_iff₀ (by positivity : 0<1+|slope p|)).mp bound
    have lower := mul_le_mul_of_nonneg_left (neg_abs_le (slope p)) inside.1.le
    have answer : 0<base p+t*slope p := by nlinarith only [work,lower,inside.1]
    have expand : H i j*(∑k,perturb U t i k*B j k)=base p+t*slope p := by
      simp only [perturb,add_mul,Finset.sum_add_distrib,base,slope,p]
      simp_rw [mul_assoc,←Finset.mul_sum]; ring
    rw [expand]; exact answer

end Paper7.ReadoutForster

#print axioms Paper7.ReadoutForster.spark_perturbation
