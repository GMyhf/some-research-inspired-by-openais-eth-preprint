import Paper7.CircuitLanguageFields
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max

/-! A computed ceiling of the real kth root. The original input's
length gives a finite search bound even at zero. -/

namespace Paper7.CircuitLanguages.Fields

def roots (k n : ℕ) := (Finset.range (n+1)).filter (fun d => n≤d^(k+1))

theorem nonempty (k n : ℕ) : (roots k n).Nonempty := by
  refine ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
  by_cases h : n=0
  · simp [h]
  · simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by omega : 1≤k+1)

def root (k n : ℕ) := (roots k n).min' (nonempty k n)

theorem minima (k n : ℕ) : n≤(root k n)^(k+1) ∧ ∀d,n≤d^(k+1)→ root k n≤d := by
  have mem : root k n∈roots k n := Finset.min'_mem _ _
  have pair := Finset.mem_filter.mp mem
  refine ⟨pair.2,fun d pass => ?_⟩
  by_cases h : d≤n
  · have member : d∈roots k n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),pass⟩
    exact Finset.min'_le (roots k n) d member
  · have small := Finset.mem_range.mp pair.1
    omega

theorem root_exact (k n : ℕ) : root k n=⌈(n:ℝ)^(((k+1:ℕ):ℝ)⁻¹)⌉₊ := by
  let t := (n:ℝ)^(((k+1:ℕ):ℝ)⁻¹)
  have tpos : 0≤t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have power : t^(k+1)=(n:ℝ) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_inv_rpow (Nat.cast_nonneg _) (by positivity)
  refine Nat.le_antisymm ((minima k n).2 ⌈t⌉₊ ?_) ?_
  · have h := pow_le_pow_left₀ tpos (Nat.le_ceil t) (k+1)
    rw [power] at h
    exact_mod_cast h
  · apply Nat.ceil_le.mpr
    have bound : (n:ℝ)≤(root k n:ℝ)^(k+1) := by exact_mod_cast (minima k n).1
    rw [←power] at bound
    exact (pow_le_pow_iff_left₀ tpos (by positivity : (0:ℝ)≤root k n) (by omega : k+1≠0)).mp bound

theorem root_upper (k n : ℕ) : (root k n:ℝ)<(n:ℝ)^(((k+1:ℕ):ℝ)⁻¹)+1 := by
  rw [root_exact]
  exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Paper7.CircuitLanguages.Fields
#print axioms Paper7.CircuitLanguages.Fields.root_exact
