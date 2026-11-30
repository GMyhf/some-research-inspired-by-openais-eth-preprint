import Paper7.QuantumDoubledOrderedPolynomial
import Paper7.QuantumLocalSpinSource

/-! The D1 port word carried by a single vertex determines its four
original integer coefficients. The opposite-colour constant-one rows
give exactly the same amplitude polynomial before monic reduction. -/
noncomputable section
namespace Paper7.QuantumLocalEntries
open Polynomial QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubled QuantumPolynomial QuantumDoubledNames
open QuantumLocalSpins NativeDfsLeaf NativePhysicalSlots NativeGraphTrial
open scoped Classical Polynomial BigOperators
def amplitudeEntries (gs:List (Gate n)) (x z:Basis n) (i:Fin ((list_ gs x z).length+(list_ gs x z).length)) (s:Internal gs):Fin 4→ℤ:=
  Sum.elim (fun j:Fin (list_ gs x z).length=>coords (halfValue true (list_ gs x z)[j.val] (extend s)))
    (fun j:Fin (list_ gs x z).length=>coords (halfValue false (list_ gs x z)[j.val] (extend s))) (finSumFinEquiv.symm i)
theorem identity_entry:NativeIntegerPolynomial.entry (coords one)=1:=by
  simp [NativeIntegerPolynomial.entry,coords,QuantumCyclotomic.one,Fin.sum_univ_four]
theorem separate (t:Tensor) (s:ℕ→Bool):
    NativeIntegerPolynomial.entry (coords (halfValue true t s))*NativeIntegerPolynomial.entry (coords (halfValue false t s))=
      NativeIntegerPolynomial.entry (coords (tensor t s)):=by
  cases t <;>simp only [halfValue,identity_entry,mul_one,one_mul,tensor]
theorem amplitude (gs:List (Gate n)) (x z:Basis n):
    NativeIntegerPolynomial.contraction (amplitudeEntries gs x z)=QuantumPolynomial.poly gs x z:=by
  rw [QuantumPolynomial.poly,NativeIntegerPolynomial.contraction,NativeIntegerPolynomial.contraction]
  apply Finset.sum_congr rfl;intro s _
  rw [←finSumFinEquiv.prod_comp];simp only [amplitudeEntries,Equiv.symm_apply_apply,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [←Finset.prod_mul_distrib];simp_rw [separate];rfl
def restore (keep:Fin E→Bool) (σ:Fin E→Bool) (i:Fin E):Bool:=if keep i then σ i else false
theorem amplitude_at (gs:List (Gate n)) (x z:Basis n) (a:Fin (list_ gs x z).length) (side:Bool) (σ:Internal gs):
    let X:=endpoint gs x z true;let Y:=endpoint gs x z false;let f:=filter_ side X Y a.val
    halfValue (!side) (list_ gs x z)[a.val] (extend (restore f σ))=halfValue (!side) (list_ gs x z)[a.val] (extend σ):=by
  dsimp only;apply local_half;intro e meet
  have h:=congrArg Fin.val ((located gs x z (!side) e a).mpr meet)
  have yes:filter_ side (endpoint gs x z true) (endpoint gs x z false) a.val e=true:=by
    cases side <;>simp only [filter_,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] <;>exact h.symm
  exact if_pos yes
theorem doubled_left (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (a:Vertex gs x z J) (σ:Fin (span gs J)→Bool):
    let L:=Lname gs x z J;let R:=Rname gs x z J;let f:=filter_ false L R (leftId gs x z J a).val
    leftWord gs x z J a ((restore f σ)∘edgeId gs J)=leftWord gs x z J a (σ∘edgeId gs J):=by
  dsimp only;apply value_injective;rw [leftWord_value,leftWord_value];apply local_left;intro e own
  have h:Lname gs x z J (edgeId gs J e)=leftId gs x z J a:=by simp only [Lname,Equiv.symm_apply_apply,own]
  change (if filter_ false _ _ _ _ then _ else false)=_;apply if_pos
  simpa only [filter_,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] using (congrArg Fin.val h).symm
theorem doubled_right (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (a:Segment gs x z) (σ:Fin (span gs J)→Bool):
    let L:=Lname gs x z J;let R:=Rname gs x z J;let f:=filter_ true L R (rightId gs x z a).val
    rightWord gs x z J a ((restore f σ)∘edgeId gs J)=rightWord gs x z J a (σ∘edgeId gs J):=by
  dsimp only;apply value_injective;rw [rightWord_value,rightWord_value];apply local_right;intro e own
  have h:Rname gs x z J (edgeId gs J e)=rightId gs x z a:=by simp only [Rname,Equiv.symm_apply_apply,own]
  change (if filter_ true _ _ _ _ then _ else false)=_;apply if_pos
  simpa only [filter_,↓reduceIte,decide_eq_true_eq] using (congrArg Fin.val h).symm
#print axioms amplitude
#print axioms doubled_left
#print axioms doubled_right
end Paper7.QuantumLocalEntries
end
