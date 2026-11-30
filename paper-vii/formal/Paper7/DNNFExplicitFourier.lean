import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Counting-measure Fourier identities on the actual finite square.
The two-dimensional norm identity follows from the checked one-dimensional
DFT inversion formula. No spectral gap is assumed here. -/
noncomputable section
namespace Paper7.DNNF.Explicit
open scoped BigOperators ComplexConjugate
open Complex ZMod
variable {N : ℕ} [NeZero N]

theorem dft_pair (f g : ZMod N→ℂ) :
    (∑k,dft f k*g k)=∑j,f j*dft g j := by
  simp only [dft_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm k j]
  ring

theorem dft_conjugate (f : ZMod N→ℂ) (k : ZMod N) :
    conj (dft f k)=dft (fun j=>conj (f j)) (-k) := by
  simp only [dft_apply,smul_eq_mul,map_sum,map_mul,mul_neg,neg_neg]
  apply Finset.sum_congr rfl
  intro j _
  rw [←AddChar.map_neg_eq_conj,neg_neg]

theorem dft_conj_dft (f : ZMod N→ℂ) :
    dft (fun k=>conj (dft f k))=fun j=>(N:ℂ)*conj (f j) := by
  have eq:(fun k=>conj (dft f k))=fun k=>dft (fun j=>conj (f j)) (-k):=
    funext (dft_conjugate f)
  rw [eq,dft_comp_neg,dft_dft]
  simp only [neg_neg,smul_eq_mul]

theorem dft_mass (f : ZMod N→ℂ) :
    (∑k,normSq (dft f k))=(N:ℝ)*∑j,normSq (f j) := by
  apply Complex.ofReal_injective
  push_cast
  calc
    (∑k,((normSq (dft f k):ℝ):ℂ))=∑k,dft f k*conj (dft f k):=by simp only [mul_conj]
    _=∑j,f j*dft (fun k=>conj (dft f k)) j:=dft_pair ..
    _=(N:ℂ)*∑j,((normSq (f j):ℝ):ℂ):=by
      rw [dft_conj_dft,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [←mul_conj]
      ring

abbrev Square (N : ℕ) := ZMod N×ZMod N

def transform (f : Square N→ℂ) (k : Square N) : ℂ :=
  dft (fun i=>dft (fun j=>f (i,j)) k.2) k.1

def energy (f : Square N→ℂ) : ℝ := ∑z,normSq (f z)

theorem transform_mass (f : Square N→ℂ) :
    energy (transform f)=(N:ℝ)^2*energy f := by
  simp only [energy,transform,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [dft_mass,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,dft_mass]
  rw [←Finset.mul_sum]
  ring

theorem transform_zero (f : Square N→ℂ) : transform f (0,0)=∑v,f v := by
  simp only [transform,dft_apply_zero,Fintype.sum_prod_type]

def kernel (v k : Square N) : ℂ := stdAddChar (-(v.1*k.1+v.2*k.2))

theorem transform_formula (f : Square N→ℂ) (k : Square N) :
    transform f k=∑v,kernel v k*f v := by
  simp only [transform,dft_apply,smul_eq_mul,Finset.mul_sum,Fintype.sum_prod_type,kernel]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_assoc,←AddChar.map_add_eq_mul,←neg_add]

theorem transform_sub (f g : Square N→ℂ) :
    transform (fun v=>f v-g v)=fun k=>transform f k-transform g k := by
  funext k
  simp only [transform_formula,mul_sub,Finset.sum_sub_distrib]

#print axioms transform_mass
#print axioms transform_zero
#print axioms transform_formula
end Paper7.DNNF.Explicit
