import Paper7.QuadraticVerifierPhysicalGateAnswer

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit TruthCNF Selected SelectedInterpolation

def point (n a b : ℕ):X n:=fun i=>SelectedIndex.bitEquiv (light a b i.val)
theorem primaryIndex (c : Fin g→Bool) (i : Fin w):(SelectedIndex.input c (.inl i)).val=i.val:=rfl
theorem cutIndex (c : Fin g→Bool) (i : Sel c):(SelectedIndex.input (w:=w) c (.inr i)).val=w+(SelectedIndex.index c i).val:=rfl
theorem firstIndex (c : Fin g→Bool) (i : Sel c):(SelectedIndex.output c (.inl i)).val=(SelectedIndex.index c i).val:=rfl
theorem lastIndex (c : Fin g→Bool):(SelectedIndex.output c (.inr ())).val=SelectedIndex.count c:=by
  change SelectedIndex.count c+0=_;omega

theorem split (s : Source w g) (a b : ℕ):
    (SelectedIndex.assignment s.cut).symm (point (w+SelectedIndex.count s.cut) a b)=
    (fun i : Fin w=>light a b i.val,fun q=>light a b (w+(SelectedIndex.index s.cut q).val)):=by
  apply Prod.ext <;>funext i
  · change SelectedIndex.bitEquiv.symm (SelectedIndex.bitEquiv _)=_;rw [Equiv.symm_apply_apply,primaryIndex]
  · change SelectedIndex.bitEquiv.symm (SelectedIndex.bitEquiv _)=_;rw [Equiv.symm_apply_apply,cutIndex]

theorem addressedValue (s : Source w g) (r : Fin (SelectedIndex.count s.cut+1)) (a b : ℕ):
    GateRows.bit (s.probeBit r.val a b)=SelectedIndex.equation s.program s.output s.cut r (point (w+SelectedIndex.count s.cut) a b):=by
  obtain ⟨j,rfl⟩:=(SelectedIndex.output s.cut).surjective r
  let x:=fun i : Fin w=>light a b i.val;let d:=fun h=>light a b (w+h);let z:=fun q:Sel s.cut=>d (SelectedIndex.index s.cut q).val
  rw [SelectedIndex.equation,split,Equiv.symm_apply_apply]
  change _=Selected.equation s.program s.output s.cut x z j
  rw [←result];cases j with
  | inl q=>
    have ne:=Nat.ne_of_lt (SelectedIndex.index s.cut q).isLt
    have target:s.target (SelectedIndex.index s.cut q).val=q.val:=by simp [Source.target,(SelectedIndex.index s.cut q).isLt]
    simp only [Source.probeBit,firstIndex,if_neg ne,Source.values,Source.patched,target]
    change GateRows.bit (Bool.xor (z q) ((table s.program (replacement s.cut d (SelectedIndex.index s.cut q).val)).run (CircuitEncoding.Op.value x) q.val))=_
    rw [probeMark];rfl
  | inr j=>
    cases j
    simp only [Source.probeBit,lastIndex,Source.target,lt_self_iff_false,Source.values,Source.patched]
    rw [originalMark];rfl

theorem point_zero (n : ℕ):point n n n=0:=by
  funext i;have ne:n≠i.val:=Nat.ne_of_gt i.isLt
  simp only [point,light,decide_eq_false ne,Bool.xor_self,SelectedIndex.bitEquiv];rfl

theorem point_single (i : Fin n):point n i.val n=unit i:=by
  funext j;have ne:n≠j.val:=Nat.ne_of_gt j.isLt
  simp only [point,light,decide_eq_false ne,Bool.xor_false,unit,Pi.single_apply]
  by_cases h:i=j
  · subst j;simp [SelectedIndex.bitEquiv,GateRows.bit]
  · have nval:i.val≠j.val:=fun t=>h (Fin.ext t)
    simp [Ne.symm h,nval,SelectedIndex.bitEquiv,GateRows.bit]

theorem point_pair (i j : Fin n):(point n i.val j.val)=unit i+unit j:=by
  funext h
  have one:=congrFun (point_single i) h;have two:=congrFun (point_single j) h
  change _=unit i h+unit j h
  rw [←one,←two]
  have ne:n≠h.val:=Nat.ne_of_gt h.isLt
  simp only [point,light,decide_eq_false ne,Bool.xor_false]
  cases decide (i.val=h.val) <;>cases decide (j.val=h.val) <;>decide

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.addressedValue
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.point_pair
