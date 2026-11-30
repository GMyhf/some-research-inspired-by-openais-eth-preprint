import Paper7.AlgebraPermissionPermCoupling
import Paper7.AlgebraBlockSpread

/-! Swapping two labels of the actual common vertex permutation changes
only the disjoint blocks containing those labels, even when each expected
mark depends on all four sampled endpoints. -/

namespace Paper7.PermissionBlockSensitivity

open Equiv Finset TourSampling DrawLaw PermissionPermCoupling
open scoped Classical BigOperators

variable {N k:ℕ} (fit:6*k≤N) (σ:Perm (Fin N))

noncomputable def occurs (v:Fin N) := univ.filter (fun i:Fin k=>∃j:End4,project (BlockSpread.actual fit i) σ j=v)

theorem unique (v:Fin N) : (occurs fit σ v).card≤1 := by
  apply card_le_one.mpr
  intro i hi l hl
  obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
  obtain ⟨b,hb⟩ := (mem_filter.mp hl).2
  have eq := ha.trans hb.symm
  change σ (SixSwitch.index fit (i,BlockSpread.slot a))=σ (SixSwitch.index fit (l,BlockSpread.slot b)) at eq
  exact congrArg (fun p:Fin k×Fin 6=>p.1) (SixSwitch.index_inj fit (σ.injective eq))

theorem unaffected (a b:Fin N) (i:Fin k) (out:i∉occurs fit σ a∪occurs fit σ b) :
    project (BlockSpread.actual fit i) (swap a b*σ)=project (BlockSpread.actual fit i) σ := by
  apply Function.Embedding.ext
  intro j
  apply swap_apply_of_ne_of_ne
  · exact fun h=>out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,j,h⟩))
  · exact fun h=>out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,j,h⟩))

noncomputable def sum (G:Fin k→(End4↪Fin N)→ℝ) (τ:Perm (Fin N)) :=
   ∑i,G i (project (BlockSpread.actual fit i) τ)

theorem bound (G:Fin k→(End4↪Fin N)→ℝ) (cap:∀i a, |G i a|≤1) :
    bounded (sum fit G) 4 := by
  intro a b τ
  let A := occurs fit τ a∪occurs fit τ b
  have small : A.card≤2 := (card_union_le ..).trans (Nat.add_le_add (unique fit τ a) (unique fit τ b))
  let change_ (i:Fin k) := G i (project (BlockSpread.actual fit i) (swap a b*τ))-G i (project (BlockSpread.actual fit i) τ)
  have flat : (∑i,change_ i)=∑i∈A,change_ i := by
    apply (sum_subset (subset_univ A) _).symm
    intro i _ hi
    simp [change_,unaffected fit τ a b i hi]
  change |_ - _|≤4
  rw [sum,sum,←sum_sub_distrib]
  change |∑i,change_ i|≤_
  rw [flat]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i∈A,(2:ℝ) := sum_le_sum (fun i _=>(abs_sub ..).trans (by linarith only [cap i (project (BlockSpread.actual fit i) (swap a b*τ)),cap i (project (BlockSpread.actual fit i) τ)]))
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul];exact_mod_cast (show A.card*2≤4 by omega)

#print axioms unique
#print axioms unaffected
#print axioms bound
end Paper7.PermissionBlockSensitivity
