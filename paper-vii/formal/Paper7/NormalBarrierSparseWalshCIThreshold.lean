import Paper7.NormalBarrierSparseWalshCIRIP
import Paper7.NormalBarrierSparseWalshCILargest

/-! Threshold a list of candidate addresses. The unknown comparator
set U appears only in the proof of the approximation bound. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.Decoding
open Finset
open scoped Classical BigOperators
variable {I : Type*} [Fintype I]

def support (x : I→ℤ) : Finset I := univ.filter (fun i=>x i≠0)
def keep (S : Finset I) (x : I→ℤ) (i : I) := if i∈S then x i else 0
def dist (x y : I→ℤ) := l1 (fun i=>x i-y i)

omit [Fintype I] in
theorem part_nonneg (S : Finset I) (x : I→ℤ) : 0≤part S x := sum_nonneg (fun _ _=>abs_nonneg _)

omit [Fintype I] in
theorem part_mono {S T : Finset I} (h : S⊆T) (x : I→ℤ) : part S x≤part T x :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>abs_nonneg _)

theorem part_le (S : Finset I) (x : I→ℤ) : part S x≤l1 x := part_mono (subset_univ _) x

theorem abs_tri (a b c : ℤ) : |a-c|≤|a-b|+|b-c| := abs_sub_le .. 

theorem dist_triangle (x y z : I→ℤ) : dist x z≤dist x y+dist y z := by
  unfold dist l1;rw [←sum_add_distrib]
  exact sum_le_sum (fun i _=>abs_tri ..)

theorem dist_comm (x y : I→ℤ) : dist x y=dist y x :=
  sum_congr rfl (fun i _=>abs_sub_comm (x i) (y i))

theorem keep_support (S : Finset I) (x : I→ℤ) : support (keep S x)⊆S := by
  intro i hi
  by_contra off
  exact (mem_filter.mp hi).2 (if_neg off)

theorem keep_loss (S : Finset I) (x : I→ℤ) : dist x (keep S x)=part Sᶜ x := by
  unfold dist l1 part
  have eq : Sᶜ=univ.filter (fun i=>i∉S) := by ext;simp
  rw [eq,sum_filter]
  apply sum_congr rfl;intro i _;by_cases e:i∈S <;> simp [e,keep]

theorem support_sum (x y : I→ℤ) : support (fun i=>x i+y i)⊆support x ∪ support y := by
  intro i hi
  by_contra absent
  have eqs : x i=0 ∧ y i=0 := by simpa [support] using absent
  exact (mem_filter.mp hi).2 (by simp [eqs])

theorem outside (x y : I→ℤ) (S : Finset I) (contains : support y⊆S) :
    part Sᶜ (fun i=>x i-y i)=part Sᶜ x := by
  apply sum_congr rfl;intro i hi
  have zero : y i=0 := by
    by_contra ne
    exact (mem_compl.mp hi) (contains (mem_filter.mpr ⟨mem_univ _,ne⟩))
  simp [zero]

theorem tail_stable (x y : I→ℤ) (S : Finset I) :
    part Sᶜ y≤dist x y+part Sᶜ x := by
  have point := sum_le_sum (s:=Sᶜ) (fun i _=>abs_sub_le (y i) (x i) 0)
  simp only [sub_zero,abs_sub_comm (y _) (x _),sum_add_distrib] at point
  exact point.trans (add_le_add_right (part_le Sᶜ (fun i=>x i-y i)) _)

theorem cut_comparator (x : I→ℤ) (S K : Finset I) (contains : support x⊆K) :
    part (S∩K) x=part S x := by
  unfold part;apply sum_subset inter_subset_left
  intro i hi absent
  have off : i∉K := fun inside=>absent (mem_inter.mpr ⟨hi,inside⟩)
  have zero : x i=0 := by
    by_contra ne
    exact off (contains (mem_filter.mpr ⟨mem_univ _,ne⟩))
  rw [zero,abs_zero]

end Paper7.NormalBarrier.SparseWalshCI.Decoding
#print axioms Paper7.NormalBarrier.SparseWalshCI.Decoding.cut_comparator
