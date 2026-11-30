import Paper7.DNNFExplicitEnergy
import Paper7.DNNFCover
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Paper7.DNNF.Explicit
open scoped BigOperators
open Complex
variable {V : Type} [Fintype V] [DecidableEq V]

def centeredSignal (S : Finset V) (v : V) : ℂ :=
  (((if v∈S then 1 else 0 : ℝ)-(S.card:ℝ)/(Fintype.card V:ℝ)):ℂ)

theorem signal_mean [Nonempty V] (S : Finset V) : (∑v,centeredSignal S v)=0 := by
  have n:(Fintype.card V:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have real:(∑v : V,((if v∈S then 1 else 0 : ℝ)-(S.card:ℝ)/(Fintype.card V:ℝ)))=0:=by
    rw [Finset.sum_sub_distrib]
    simp
    field_simp
    ring
  simpa only [centeredSignal,Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_zero] using congrArg Complex.ofReal real

theorem signal_mass [Nonempty V] (S : Finset V) :
    (Fintype.card V:ℝ)*(∑v,normSq (centeredSignal S v))=
      (S.card:ℝ)*((Fintype.card V:ℝ)-(S.card:ℝ)) := by
  let c : ℝ:=(S.card:ℝ)/(Fintype.card V:ℝ)
  have point (v : V) : normSq (centeredSignal S v)=
      (if v∈S then 1 else 0 : ℝ)*(1-2*c)+c^2:=by
    by_cases h:v∈S <;> simp [centeredSignal,h,normSq_apply,c] <;> ring
  have n:(Fintype.card V:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp_rw [point,Finset.sum_add_distrib,←Finset.sum_mul]
  simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp [c]
  field_simp
  ring

theorem balanced_signal [Nonempty V] (S : Finset V) (balanced : Balanced (Fintype.card V) S) :
    2*(Fintype.card V:ℝ)≤9*(∑v,normSq (centeredSignal S v)) := by
  have lo:(Fintype.card V:ℝ)≤3*(S.card:ℝ):=by exact_mod_cast balanced.1
  have hi:3*(S.card:ℝ)≤2*(Fintype.card V:ℝ):=by exact_mod_cast balanced.2
  have n:0<(Fintype.card V:ℝ):=by exact_mod_cast Fintype.card_pos
  have identity:=signal_mass S
  apply (mul_le_mul_iff_right₀ n).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem signal_difference (S : Finset V) (u v : V) :
    normSq (centeredSignal S u-centeredSignal S v)=
      (if u∈S ∧ v∉S then 1 else 0 : ℝ)+(if u∉S ∧ v∈S then 1 else 0 : ℝ) := by
  have diff:centeredSignal S u-centeredSignal S v=
      (((if u∈S then 1 else 0 : ℝ)-(if v∈S then 1 else 0 : ℝ)):ℂ):=by
    unfold centeredSignal
    push_cast
    ring
  rw [diff]
  by_cases hu:u∈S <;> by_cases hv:v∈S <;> norm_num [hu,hv]

#print axioms balanced_signal
#print axioms signal_difference
end Paper7.DNNF.Explicit
