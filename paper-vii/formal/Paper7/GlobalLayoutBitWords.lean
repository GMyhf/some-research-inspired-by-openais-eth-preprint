import Paper7.GlobalLayoutTraces

/-! An actual returned binary word may charge the sum of the degrees of
its component bits, even when the word operation is constructed after
earlier replies. -/
noncomputable section
namespace Paper7.GlobalLayout.Cube
open Finset MvPolynomial BooleanSection
open scoped BigOperators Classical

def bitTest {A:Type} (q:P A) (bit:Bool):P A:=if bit then q else 1-q
def wordTest {A:Type} (q:Fin w→P A) (v:Fin w→Bool):P A:=∏j,bitTest (q j) (v j)

theorem bit_cost {A:Type} (q:P A) (b:Bool):(bitTest q b).totalDegree≤q.totalDegree:=by
  cases b
  · apply (totalDegree_sub ..).trans;simp
  · exact le_rfl
theorem word_cost {A:Type} (q:Fin w→P A) (v:Fin w→Bool) (fee:Fin w→ℕ)
    (budget:∀j,(q j).totalDegree≤fee j):(wordTest q v).totalDegree≤∑j,fee j:=
  (totalDegree_finset_prod ..).trans (sum_le_sum (fun j _=>(bit_cost _ _).trans (budget j)))
theorem bit_eq {A:Type} (q:P A) (x:A→Bool) (b t:Bool) (h:value q x=bitValue b):
    value (bitTest q t) x=if b=t then 1 else 0:=by
  have sub:value (1-q) x=1-value q x:=by simp [value]
  cases t <;> cases b <;>simp [bitTest,sub,h,bitValue]
theorem word_eq {A:Type} (q:Fin w→P A) (v:Fin w→Bool) (read_:(A→Bool)→Fin w→Bool)
    (bits:∀j x,value (q j) x=bitValue (read_ x j)) (x:A→Bool):
    value (wordTest q v) x=if read_ x=v then 1 else 0:=by
  unfold wordTest value;rw [map_prod]
  change (∏j,value (bitTest (q j) (v j)) x)=_
  simp_rw [fun j=>bit_eq (q j) x _ (v j) (bits j x)]
  by_cases h:read_ x=v
  · simp [h]
  · rw [if_neg h];obtain ⟨j,ne⟩:=Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (if_neg ne)

end Paper7.GlobalLayout.Cube
#print axioms Paper7.GlobalLayout.Cube.word_cost
#print axioms Paper7.GlobalLayout.Cube.word_eq
