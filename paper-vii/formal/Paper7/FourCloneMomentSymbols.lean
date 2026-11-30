import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact public law on the designated pin column, its subdivision,
and its private clone. Two exterior mates may reuse A without changing
any of these individual-cell calculations. -/
namespace Paper7.FourCloneMoment.Symbols
open scoped BigOperators
abbrev S:=Fin 64
def sameElse (i j:S) (yes no:ℚ):ℚ:=if i=j then yes else no
theorem summation (j:S) (yes no:ℚ):(∑i,sameElse i j yes no)=yes+63*no:=by
  have term (i:S):sameElse i j yes no=(if i=j then yes-no else 0)+no:=by by_cases h:i=j <;>simp [sameElse,h]
  simp_rw [term];rw [Finset.sum_add_distrib];simp;ring

def rowLaw (a s:S):ℚ:=sameElse s a 0 (1/63)
def cloneLaw (s b:S):ℚ:=sameElse b s (2/64) (62/(64*63))
def atom (a s b:S):ℚ:=(1/64)*rowLaw a s*cloneLaw s b

theorem row_mass (a:S):∑s,rowLaw a s=1:=by change (∑s,sameElse s a 0 (1/63))=1;rw [summation];norm_num
theorem clone_mass (s:S):∑b,cloneLaw s b=1:=by change (∑b,sameElse b s (2/64) (62/(64*63)))=1;rw [summation];norm_num
theorem unit (a:S):∑s,∑b,atom a s b=1/64:=by simp only [atom,←Finset.mul_sum,clone_mass,mul_one,row_mass]

theorem pin_cell (a s:S):(∑b,atom a s b)=if s=a then 0 else 1/(64*63):=by
  simp only [atom,←Finset.mul_sum,clone_mass,mul_one]
  by_cases eq_:s=a <;>norm_num [rowLaw,sameElse,eq_]
theorem paired_cell (s b:S):(∑a,atom a s b)=if s=b then 2/64^2 else 62/(64^2*63):=by
  have swap(a:S):rowLaw a s=rowLaw s a:=by
    by_cases h:a=s
    · subst a;rfl
    · simp [rowLaw,sameElse,h,Ne.symm h]
  simp only [atom,swap,←Finset.sum_mul,←Finset.mul_sum,row_mass,mul_one]
  by_cases eq_:s=b
  · subst b;norm_num [cloneLaw,sameElse]
  · norm_num [cloneLaw,sameElse,eq_,Ne.symm eq_]
theorem both_cells (r c:S):(∑b,atom c r b)+(∑a,atom a r c)=2/64^2:=by
  rw [pin_cell,paired_cell]
  split <;>norm_num

theorem each_symbol :
    (∀a:S,∑s,∑b,atom a s b=1/64) ∧ (∀s:S,∑a,∑b,atom a s b=1/64) ∧
    (∀b:S,∑s,∑a,atom a s b=1/64):=by
  refine ⟨unit,?_,?_⟩
  · intro s;simp_rw [pin_cell]
    have e(a:S):(if s=a then (0:ℚ) else 1/(64*63))=sameElse a s 0 (1/(64*63)):=by
      by_cases h:a=s
      · subst a;rfl
      · simp [sameElse,h,Ne.symm h]
    simp_rw [e];rw [summation];norm_num
  · intro b;simp_rw [paired_cell]
    change (∑s,sameElse s b (2/64^2) (62/(64^2*63)))=_
    rw [summation];norm_num

end Paper7.FourCloneMoment.Symbols
#print axioms Paper7.FourCloneMoment.Symbols.both_cells
#print axioms Paper7.FourCloneMoment.Symbols.each_symbol
