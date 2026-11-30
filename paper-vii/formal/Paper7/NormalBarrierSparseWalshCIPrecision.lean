import Mathlib.Algebra.Order.Round
import Mathlib.Data.Real.Archimedean
import Paper7.NormalBarrierQuotientWalsh

/-! The integer rounding guarantee of Cheraghchi and Indyk, Proposition 23.
The tail is the actual sum outside a set of retained indices. The estimate
may be real. The proof works for every finite index set and retained set. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def error (y : I→ℝ) (x : I→ℤ) : ℝ := ∑i,|y i-(x i:ℝ)|
def mass (x : I→ℤ) : ℝ := ∑i,|(x i:ℝ)|
def tail (x : I→ℤ) (keep : Finset I) : ℤ := ∑i∈keepᶜ,|x i|
def rounded (y : I→ℝ) (i : I) : ℤ := round (y i)

theorem tail_nonneg (x : I→ℤ) (keep : Finset I) : 0≤tail x keep :=
  Finset.sum_nonneg (fun _ _=>abs_nonneg _)

theorem tail_real (x : I→ℤ) (keep : Finset I) :
    (tail x keep:ℝ)=∑i∈keepᶜ,|(x i:ℝ)| := by
  simp only [tail,Int.cast_sum,Int.cast_abs]

theorem tail_sparse (x : I→ℤ) (keep : Finset I) (cover : ∀i, x i≠0 → i∈keep) : tail x keep=0 := by
  apply Finset.sum_eq_zero
  intro i outside
  have xi : x i=0 := by_contra (fun h=>Finset.mem_compl.mp outside (cover i h))
  simp [xi]

omit [DecidableEq I] in
theorem mass_le (x : I→ℤ) (L : ℕ) (bounded : ∀i,|x i|≤(L:ℤ)) :
    mass x≤(Fintype.card I:ℝ)*L := by
  calc
    _≤∑_i:I,(L:ℝ) := Finset.sum_le_sum (fun i _=>by exact_mod_cast bounded i)
    _=_ := by simp

theorem round_coordinate (y : ℝ) (x : ℤ) : |(round y:ℝ)-x|≤2*|y-x| := by
  have near:=round_le y x
  have triangle:=abs_sub_le (round y:ℝ) y (x:ℝ)
  rw [abs_sub_comm (round y:ℝ) y] at triangle
  linarith

omit [DecidableEq I] in
theorem rounded_bound (y : I→ℝ) (x : I→ℤ) :
    error (fun i=>(rounded y i:ℝ)) x≤2*error y x := by
  unfold error
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>round_coordinate (y i) (x i))

omit [DecidableEq I] in
theorem exact_quarter (y : I→ℝ) (x : I→ℤ) (small : error y x≤1/4) : rounded y=x := by
  funext i
  have one : |y i-(x i:ℝ)|≤error y x := Finset.single_le_sum (fun j _=>abs_nonneg (y j-(x j:ℝ))) (Finset.mem_univ i)
  have twice:=round_coordinate (y i) (x i)
  have pos : |(rounded y i:ℝ)-x i|<1 := by change |(round (y i):ℝ)-x i|<1;linarith
  have ipos : |rounded y i-x i|<(1:ℤ) := by exact_mod_cast pos
  have := abs_lt.mp ipos
  omega

omit [DecidableEq I] in
theorem relative_budget [Nonempty I] (x : I→ℤ) (L : ℕ) (posL : 0<L)
    (bounded : ∀i,|x i|≤(L:ℤ)) (ν : ℝ) (nonneg : 0≤ν)
    (precision : ν≤1/(4*(Fintype.card I:ℝ)*L)) : ν*mass x≤1/4 := by
  have N : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have Lpos : (0:ℝ)<L := by exact_mod_cast posL
  have div := (le_div_iff₀ (show 0<4*(Fintype.card I:ℝ)*L by positivity)).mp precision
  calc
    _≤ν*((Fintype.card I:ℝ)*L) := mul_le_mul_of_nonneg_left (mass_le x L bounded) nonneg
    _≤_ := by linarith

theorem proposition23 [Nonempty I] (x : I→ℤ) (y : I→ℝ) (keep : Finset I)
    (L : ℕ) (posL : 0<L) (bounded : ∀i,|x i|≤(L:ℤ))
    (C ν : ℝ) (nonnegC : 0≤C) (nonnegν : 0≤ν)
    (precision : ν≤1/(4*(Fintype.card I:ℝ)*L))
    (approximation : error y x≤C*(tail x keep:ℝ)+ν*mass x) :
    error (fun i=>(rounded y i:ℝ)) x≤(3*C+1/2)*(tail x keep:ℝ) ∧
      (tail x keep=0 → rounded y=x) := by
  have room:=relative_budget x L posL bounded ν nonnegν precision
  have exact_ (z : tail x keep=0) : rounded y=x := by
    rw [z,Int.cast_zero,mul_zero,zero_add] at approximation
    exact exact_quarter y x (approximation.trans room)
  refine ⟨?_,exact_⟩
  by_cases z : tail x keep=0
  · simp [exact_ z,z,error]
  · have integer_min : 1≤tail x keep := by have:=tail_nonneg x keep;omega
    have lo : (1:ℝ)≤(tail x keep:ℝ) := by exact_mod_cast integer_min
    have ctail : 0≤C*(tail x keep:ℝ) := mul_nonneg nonnegC (by linarith)
    have b:=rounded_bound y x
    nlinarith only [room,approximation,lo,ctail,b]

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.proposition23
#print axioms Paper7.NormalBarrier.SparseWalshCI.exact_quarter
