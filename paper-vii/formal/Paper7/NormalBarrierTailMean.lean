import Paper7.NormalBarrierRecordLaw
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite layer-cake proof with the exact additive constant one.
There are no regularity or limiting assumptions on the finite law. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
variable {A:Type} [Fintype A] (ν:A→ℝ) (d:A→ℝ)

theorem layers (tail:∀u,0≤u→mass ν (fun z => u≤d z)≤Real.exp (-u))
    (xs:List ℝ) (sorted:xs.Pairwise (·≤·)) (a:ℝ) (a0:0≤a) (below:∀b∈xs,a≤b)
    (covered:∀z,d z≤a ∨ d z∈xs) :
    ∑z,ν z*max 0 (d z-a)≤Real.exp (-a) := by
  induction xs generalizing a with
  | nil =>
    have van (z:A) : max 0 (d z-a)=0 := max_eq_left (sub_nonpos.mpr ((covered z).resolve_right List.not_mem_nil))
    simp only [van,mul_zero,Finset.sum_const_zero]; exact (Real.exp_pos _).le
  | cons b xs ih =>
    have ab := below b List.mem_cons_self
    have next (z:A) : d z≤b ∨ d z∈xs := by
      rcases covered z with h|h
      · exact Or.inl (h.trans ab)
      · rcases List.mem_cons.mp h with eq|mem
        · exact Or.inl eq.le
        · exact Or.inr mem
    have hb := ih (List.pairwise_cons.mp sorted).2 b (a0.trans ab) (List.pairwise_cons.mp sorted).1 next
    have point (z:A) : max 0 (d z-a)=(b-a)*ind (b≤d z)+max 0 (d z-b) := by
      by_cases h:b≤d z
      · rw [max_eq_right (sub_nonneg.mpr (ab.trans h)),max_eq_right (sub_nonneg.mpr h)]
        simp only [ind,if_pos h,mul_one]; ring
      · have old : d z≤a := by
          rcases covered z with r|r
          · exact r
          · rcases List.mem_cons.mp r with e|e
            · exact (h e.ge).elim
            · exact (h ((List.pairwise_cons.mp sorted).1 _ e)).elim
        simp [ind,h,max_eq_left (sub_nonpos.mpr old),max_eq_left (sub_nonpos.mpr (old.trans ab))]
    have eq : (∑z,ν z*max 0 (d z-a))=(b-a)*mass ν (fun z => b≤d z)+∑z,ν z*max 0 (d z-b) := by
      rw [mass,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _; rw [point]; ring
    rw [eq]
    have exp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos (-b)).le
    rw [←Real.exp_add,show b-a+-b= -a by ring] at exp
    calc
      _ ≤ (b-a)*Real.exp (-b)+Real.exp (-b) := add_le_add (mul_le_mul_of_nonneg_left (tail b (a0.trans ab)) (sub_nonneg.mpr ab)) hb
      _ ≤ _ := by linarith only [exp]

theorem mean_from_tail (positive:∀z,0≤ν z) (tail:∀u,0≤u→mass ν (fun z => u≤d z)≤Real.exp (-u)) :
    ∑z,ν z*d z≤1 := by
  classical
  let xs := (Finset.univ.image d).filter (fun a => 0≤a)
  have bound := layers ν d tail (xs.sort (·≤·)) (Finset.sort_sorted _ _) 0 (by norm_num)
    (fun a h => (Finset.mem_filter.mp ((Finset.mem_sort (·≤·)).mp h)).2) (fun z => by
      by_cases h:d z≤0
      · exact Or.inl h
      · exact Or.inr ((Finset.mem_sort (·≤·)).mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem d (Finset.mem_univ z),(lt_of_not_ge h).le⟩)))
  have le := Finset.sum_le_sum (s := Finset.univ) (fun z _ => mul_le_mul_of_nonneg_left (le_max_right 0 (d z)) (positive z))
  exact le.trans (by simpa using bound)

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.mean_from_tail
