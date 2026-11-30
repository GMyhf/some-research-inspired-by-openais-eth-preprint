import Paper7.MainParityTracked
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Powerset

/-! Actual independent literal variables distinguish each complete marked pattern.
The printed modular parity family has coefficientwise divisibility in Z[U]. -/

namespace Paper7.MainMarks
open scoped BigOperators
open MvPolynomial

variable {V A F R : Type} [Fintype V] [DecidableEq V] [Fintype A] [CommSemiring R]

noncomputable def exponent (b : V→Bool) : V×Bool→₀ℕ := ∑ v, Finsupp.single (v,b v) 1

theorem exponent_at (b : V→Bool) (v : V) (z : Bool) : exponent b (v,z)=if b v=z then 1 else 0 := by
  classical
  rw [exponent,Finsupp.finset_sum_apply]
  calc
    _ = ∑ w:V, if w=v then (if b w=z then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : w=v <;> simp [Finsupp.single_apply,h]
    _ = _ := by simp

theorem exponent_injective : Function.Injective (exponent (V := V)) := by
  intro b b' h
  funext v
  have hv := congrArg (fun s : V×Bool→₀ℕ => s (v,b v)) h
  change exponent b (v,b v)=exponent b' (v,b v) at hv
  rw [exponent_at,exponent_at,if_pos rfl] at hv
  split at hv
  · rename_i e; exact e.symm
  · contradiction

noncomputable def formal (tag : A→V→Bool) (w : A→R) : MvPolynomial (V×Bool) R :=
  ∑ a, monomial (exponent (tag a)) (w a)

omit [DecidableEq V] in
theorem marker_identity (tag : A→V→Bool) (w : A→R) :
    formal tag w=∑ a, (C (w a)*∏ v, X (v,tag a v)) := by
  apply Finset.sum_congr rfl
  intro a _
  exact monomial_sum_index _ _ _

theorem named_coeff (tag : A→V→Bool) (w : A→R) (b : V→Bool) :
    coeff (exponent b) (formal tag w)=∑ a∈Finset.univ.filter (fun a => tag a=b), w a := by
  classical
  rw [formal,Finset.sum_filter]
  simp only [coeff_sum,coeff_monomial,exponent_injective.eq_iff]

theorem other_coeff (tag : A→V→Bool) (w : A→R) (s : V×Bool→₀ℕ) (other : ∀ b,s≠exponent b) :
    coeff s (formal tag w)=0 := by
  classical
  rw [formal,coeff_sum]
  exact Finset.sum_eq_zero (fun a _ => by simp [coeff_monomial,Ne.symm (other (tag a))])

variable [Fintype F]

noncomputable def printedWeight (d:ℕ) (y:A→F→ℤ) (a:A) : ℤ :=
  MainParity.retain (d+1) (∏ i, MainParity.track d (y a i))

noncomputable def accepts (y:A→F→ℤ) (a:A) : ℤ := ∏ i, if 2∣y a i then 1 else 0

theorem coefficientwise (d : ℕ) (y:A→F→ℤ) (tag:A→V→Bool) (s : V×Bool→₀ℕ) :
    (coeff s (formal tag (printedWeight d y))) ≡ (coeff s (formal tag (accepts y))) [ZMOD (2:ℤ)^(d+1)] := by
  classical
  by_cases he : ∃b,s=exponent b
  · obtain ⟨b,rfl⟩ := he
    rw [named_coeff,named_coeff]
    exact MainParity.mod_sum _ (fun a _ => MainParity.tracked_equations d (y a))
  · have other b := not_exists.mp he b
    simp only [other_coeff _ _ s other,Int.ModEq.refl]

omit [DecidableEq V] in
theorem formal_divisible (d : ℕ) (y:A→F→ℤ) (tag:A→V→Bool) :
    C ((2:ℤ)^(d+1)) ∣ formal tag (printedWeight d y) - formal tag (accepts y) := by
  classical
  let delta (a:A) := printedWeight d y a-accepts y a
  have hd a : (2:ℤ)^(d+1)∣delta a := (MainParity.tracked_equations d (y a)).symm.dvd
  choose m hm using hd
  refine ⟨formal tag m,?_⟩
  rw [marker_identity,marker_identity,marker_identity,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [←sub_mul,←map_sub,←mul_assoc,←map_mul]
  exact congrArg (fun z : ℤ => C z*(∏ v, X (v,tag a v))) (hm a)

end Paper7.MainMarks

#print axioms Paper7.MainMarks.named_coeff
#print axioms Paper7.MainMarks.coefficientwise
#print axioms Paper7.MainMarks.formal_divisible
