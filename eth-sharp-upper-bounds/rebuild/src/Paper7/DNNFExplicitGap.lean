import Paper7.DNNFExplicitCentral
import Paper7.DNNFExplicitPartialEnergy

/-! A uniform, concrete spectral gap on every finite modular square.
The argument is entirely finite: central two-child injection, actual
finite Fourier identities, and the two translation tail charges. -/
noncomputable section
namespace Paper7.DNNF.Explicit
open scoped BigOperators
open Complex
variable {N : ℕ} [NeZero N]

theorem central_mass (f : Square N→ℂ) (zero : f (0,0)=0) :
    mass (centerSet N) f=lowMass f := by
  classical
  apply Finset.sum_subset
  · intro k mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mem).2.1⟩
  · intro k mem outside
    have eq:k=(0,0):=by
      by_contra h
      exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mem).2,h⟩)
    rw [eq,zero,map_zero]

def shearTotal (f : Square N→ℂ) : ℝ := ∑j : Fin 4,(shearEnergy f j false+shearEnergy f j true)

theorem central_energy (f : Square N→ℂ) :
    branchEnergy (centerSet N) f frequencyChild≤shearTotal f := by
  let cost : Fin 4→Square N→ℝ:=fun j v=>
    normSq (f v-f (outwardM j false v))+normSq (f v-f (outwardM j true v))
  have nonneg (j : Fin 4) (v : Square N) : 0≤cost j v:=add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  calc
    branchEnergy (centerSet N) f frequencyChild=
        ∑v∈centerSet N,cost (sector (representative v)) v:=rfl
    _≤∑v∈centerSet N,∑j : Fin 4,cost j v:=by
      apply Finset.sum_le_sum
      intro v _
      exact Finset.single_le_sum (fun j _=>nonneg j v) (Finset.mem_univ _)
    _≤∑v : Square N,∑j : Fin 4,cost j v:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun v _ _=>Finset.sum_nonneg (fun j _=>nonneg j v))
    _=shearTotal f:=by
      rw [Finset.sum_comm]
      simp only [cost,Finset.sum_add_distrib,shearTotal,shearEnergy,energy]

theorem frequency_gap (f : Square N→ℂ) (zero : f (0,0)=0) :
    energy f≤6*shearTotal f+3*highMass f := by
  have h:=partial_support_gap (centerSet N) f frequencyChild central_injection
  rw [central_mass f zero] at h
  change 3*lowMass f≤6*branchEnergy (centerSet N) f frequencyChild+2*energy f at h
  have bound:=central_energy f
  have partition:=mass_partition f
  linarith

theorem shears_transform (f : Square N→ℂ) : shearTotal (transform f)=(N:ℝ)^2*shearTotal f := by
  simp only [shearTotal,shear_parseval,Bool.not_false,Bool.not_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem spectral_gap (f : Square N→ℂ) (mean : (∑z,f z)=0) :
    energy f≤6*(shearTotal f+(shiftEnergy f true+shiftEnergy f false)) := by
  have zero:transform f (0,0)=0:=(transform_zero f).trans mean
  have gap:=frequency_gap (transform f) zero
  have tail:=tail_from_shifts f
  rw [transform_mass,shears_transform] at gap
  have shifts:0≤shiftEnergy f true+shiftEnergy f false:=
    add_nonneg (Finset.sum_nonneg (fun _ _=>normSq_nonneg _))
      (Finset.sum_nonneg (fun _ _=>normSq_nonneg _))
  have positive:0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos positive)).mp
  nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) shifts]

#print axioms frequency_gap
#print axioms spectral_gap
end Paper7.DNNF.Explicit
