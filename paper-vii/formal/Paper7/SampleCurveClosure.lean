import Paper7.SampleCurveProgram
import Paper7.FinitePrecisionPromiseConductor

/-! The parallel binary binomial-product example uses the actual 3 by 3 box,
at its original product-closure and final-division interfaces. -/

namespace Paper7.SampleCurve

open FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
open scoped BigOperators

abbrev PairBox := Box (fun _ : Bool => 3)

def pairRaw (i:Bool) (x:PairBox) : ℤ := (x i).val

def pairInteger (x:PairBox) : ℤ := ∏i : Bool,binomial (x i).val 2

def pairVal (x:PairBox) : Word 1 := (pairInteger x : Word 1)

private theorem half_row (i:Bool) :
    (fun x:PairBox => ((x i).val.choose 2:Base)) ∈ quotients 1 (evaluationOrder pairRaw) := by
  let V (x:PairBox) : Base := (x i).val
  have mem : V ∈ evaluationOrder pairRaw := by
    convert Algebra.subset_adjoin (Set.mem_range_self (f:=fun j => fun x => (pairRaw j x : Base)) i) using 1
  change scale 1 _ ∈ evaluationOrder pairRaw
  convert (evaluationOrder pairRaw).mul_mem mem ((evaluationOrder pairRaw).sub_mem mem ((evaluationOrder pairRaw).one_mem)) using 1
  funext x
  change 2^1 * ((x i).val.choose 2:Base) = ((x i).val:Base)*(((x i).val:Base)-1)
  generalize x i=j
  fin_cases j <;> norm_num [Nat.choose]

theorem parallel : Program pairRaw [1] 1 pairVal := by
  let F (x:PairBox) : Base := ∏i : Bool, ((x i).val.choose 2:Base)
  have hF : F ∈ scheduleOrder pairRaw [1] := by
    have h := (phaseOrder 1 (evaluationOrder pairRaw)).prod_mem (t:=Finset.univ)
      (f:=fun i => fun x:PairBox => ((x i).val.choose 2:Base))
      (fun i _ => Algebra.subset_adjoin (half_row i))
    simpa only [F,Finset.prod_fn] using h
  convert order_realizable pairRaw [1] hF 1 using 1
  funext x
  simp [F,pairVal,pairInteger,binomial]

theorem pair_least : IsLeast {a | WordTerminal 1 a pairInteger} 2 := by
  have h := least_word_terminal_exponent 1 pairInteger
  let index : PairBox := fun _ => 2
  have he := binomial_terminal_price 1 (by decide) index
  change terminalPrice 1 pairInteger = _ at he
  have hw : factorialWeight index = 4 := by decide
  rw [hw] at he
  have ef : (4:ℕ).factorization 2=2 := by
    rw [show (4:ℕ)=2^2 by decide,Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self]
  rwa [he,ef] at h

theorem outside : ¬PromisePrecision.Terminal pairRaw [] 1 1 pairVal := by
  intro h
  obtain ⟨P,hP⟩ := original_numerator pairInteger h
  have hw : WordTerminal 1 1 pairInteger := by
    rw [wordTerminal_iff_terminal,terminal_iff_numerator]
    exact ⟨P,hP⟩
  exact (by decide : ¬2≤1) (pair_least.2 hw)

#print axioms parallel
#print axioms outside
#print axioms pair_least

end Paper7.SampleCurve
