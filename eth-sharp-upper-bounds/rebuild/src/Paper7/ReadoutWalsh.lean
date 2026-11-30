import Paper7.ReadoutForsterProjection
import Paper7.ReadoutPolynomialRank
import Paper7.QuadraticVerifierCount
import Mathlib.Data.Finset.Sort

/-! The exact distinct scalar outputs are sorted on the true binary
inner-product box. Walsh orthogonality and the proved real sign-rank
bound force the binomial switch lower bound there. -/

noncomputable section
namespace Paper7.ReadoutForster
open scoped BigOperators
open QuadraticVerifier ReadoutSwitches

def walsh {k:ℕ} (x y:X k) : ℝ := -((phase (dot x y):ℤ):ℝ)

theorem phase_mul (a b:F) : phase a*phase b=phase (a+b) := by decide +revert

theorem walsh_orthogonal (k:ℕ) : Orthogonal (walsh (k := k)) := by
  intro x z
  have eq : (∀i,x i+z i=0)↔x=z := by
    have bitEq (a b:F) : a+b=0↔a=b := by decide +revert
    simp only [bitEq,funext_iff]
  have intEq := QuadraticVerifier.orthogonal k (fun i => x i+z i)
  simp only [eq] at intEq
  simp only [QuadraticVerifier.dot_add,←phase_mul] at intEq
  by_cases same:x=z
  · rw [if_pos same,card_cube]
    rw [if_pos same] at intEq
    simpa only [walsh,neg_mul_neg,←Int.cast_mul,←Int.cast_sum,Nat.cast_pow,Nat.cast_ofNat,Int.cast_pow,Int.cast_ofNat]
      using congrArg (fun u:ℤ => (u:ℝ)) intEq
  · rw [if_neg same]; rw [if_neg same] at intEq
    simpa only [walsh,neg_mul_neg,←Int.cast_mul,←Int.cast_sum,Int.cast_zero]
      using congrArg (fun u:ℤ => (u:ℝ)) intEq

theorem walsh_units (k:ℕ) (x y:X k) : walsh x y=1 ∨ walsh x y= -1 := by
  by_cases h:dot x y=0 <;> simp [walsh,phase,h]

def attained {A B:Type*} [Fintype A] [Fintype B] (Z:A→B→ℝ) : Finset ℝ := Finset.univ.image (fun p:A×B => Z p.1 p.2)

def ordered {A B:Type*} [Fintype A] [Fintype B] (Z:A→B→ℝ) : List ℝ := (attained Z).sort (·≤·)

theorem scalar_mem {A B:Type*} [Fintype A] [Fintype B] (Z:A→B→ℝ) (a:A) (b:B) : Z a b∈ordered Z :=
  (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩)

theorem walsh_switch_bound {k h:ℕ} (L R:X k→Fin h→ℝ) (D:ℝ→Bool)
    (correct:∀x y,D (∑j,L x j*R y j)=decide (dot x y≠0)) :
    let d := switches D (ordered (fun x y => ∑j,L x j*R y j))
    2^k≤((h+d).choose d)^2 := by
  let Z (x y:X k) := ∑j,L x j*R y j
  obtain ⟨n,bound,U,B,labels⟩ := sign_realization L R D (ordered Z) (Finset.sort_sorted_lt _) (scalar_mem Z)
  have strict : Signs (walsh (k := k)) U B := by
    intro x y
    have hit := labels x y
    rw [correct] at hit
    by_cases z:dot x y=0
    · simpa [strictLabel,walsh,phase,z] using hit
    · simpa [strictLabel,walsh,phase,z] using hit
  have size := hadamard_sign_bound walsh (walsh_orthogonal k) (walsh_units k) U B strict
  rw [card_cube] at size
  exact size.trans (Nat.pow_le_pow_left bound 2)

end Paper7.ReadoutForster

#print axioms Paper7.ReadoutForster.walsh_switch_bound
