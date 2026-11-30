import Paper7.QuantumTensorBudget

/-! Isolated one-wire circuits contribute only their numerical final
scalars and leave the active graph. The resulting active tensor count
is at most five times the number of original two-wire gates. -/
noncomputable section
namespace Paper7.QuantumBudget
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit QuantumNetwork QuantumMarginal
open scoped BigOperators Classical
def quietProduct (gs:List (Gate n)) (x z:Basis n):ℂ:=
  ∏i∈(Finset.univ\support gs),value ((prepared gs x).2.mat i (z i) (x i))
def activeFactor (gs:List (Gate n)) (x z:Basis n) (s:Internal gs):ℂ:=
  score (prepared gs x).1 (extend s)*(∏i∈support gs,value (wire gs x (extend s) i (z i)))
theorem factorization (gs:List (Gate n)) (x z:Basis n):
    value (numerator gs x z)=quietProduct gs x z*(∑s:Internal gs,activeFactor gs x z s):=by
  rw [←QuantumNetwork.original_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro s _
  rw [score_ends]
  let f:=fun i=>value (wire gs x (extend s) i (z i))
  have partition:(∏i∈support gs,f i)*(∏i∈(Finset.univ\support gs),f i)=∏i,f i:=by
    rw [←Finset.prod_union (Finset.disjoint_sdiff : Disjoint (support gs) (Finset.univ\support gs)),
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have rest_:(∏i∈(Finset.univ\support gs),f i)=quietProduct gs x z:=by
    unfold quietProduct;apply Finset.prod_congr rfl;intro i hi;exact congrArg value (scalar gs x (extend s) i (Finset.mem_sdiff.mp hi).2 (z i))
  change score (prepared gs x).1 (extend s)*(∏i,f i)=quietProduct gs x z*(score (prepared gs x).1 (extend s)*(∏i∈support gs,f i))
  rw [←partition,rest_];ring
theorem active_count (gs:List (Gate n)) (x z:Basis n):
    (prepared gs x).1.length=3*stages gs ∧ (prepared gs x).1.length+(support gs).card≤5*stages gs:=by
  obtain ⟨orig,_,cnt,_⟩:=exact_bill gs x z
  have len:=congrArg List.length orig
  rw [List.length_map,cnt,list_,emitted,List.length_append,finished,List.length_ofFn] at len
  have co:=(support_count gs)
  change 3*stages gs+n=(prepared gs x).1.length+n at len
  constructor <;>omega
#print axioms factorization
#print axioms active_count
end Paper7.QuantumBudget
end
