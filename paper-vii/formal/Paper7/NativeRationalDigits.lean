import Paper7.NativeEuclidSequence
import Paper7.NativeRationalPair

namespace Paper7.NativeRational

def digits (a b N:ℕ):List ℕ:=(List.range N).map (quotientAt a b)
def pairFold:List ℕ→ℕ×ℕ
  | []=>(0,1)
  | q::qs=>convStep q (pairFold qs)

theorem zero_quotient (a j:ℕ):quotientAt a 0 j=0:=by
  rw [quotientAt,zero_fixed,Nat.div_zero]

theorem zero_numerator_quotient (b j:ℕ):quotientAt 0 b j=0:=by
  cases j with
  | zero=>exact Nat.zero_div _
  | succ j=>
    by_cases bz:b=0
    · subst b;exact zero_quotient 0 (j+1)
    · have state:euclidRun 0 b (j+1)=euclidRun b 0 j:=by
        simp only [euclidRun,Function.iterate_succ_apply,euclidStep,if_neg bz,Nat.zero_mod]
      rw [quotientAt,state,zero_fixed,Nat.div_zero]

theorem quotient_shift (a b j:ℕ):quotientAt a b (j+1)=quotientAt b (a%b) j:=by
  by_cases bz:b=0
  · subst b;rw [zero_quotient,Nat.mod_zero,zero_numerator_quotient]
  · simp only [quotientAt,euclidRun,Function.iterate_succ_apply,euclidStep,if_neg bz]

theorem digits_succ (a b n:ℕ):digits a b (n+1)=a/b::digits b (a%b) n:=by
  simp only [digits,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,quotient_shift]
  rfl

theorem folded (a b n:ℕ):pairFold (digits a b (n+1))=convPair a b n:=by
  induction n generalizing a b with
  | zero=>
    rw [digits_succ]
    rfl
  | succ n ih=>rw [digits_succ,pairFold,ih,convPair]

end Paper7.NativeRational
#print axioms Paper7.NativeRational.folded
