import Paper7.GlobalParityPowerScan

/-! The dual vector consists of actual public bits. The last coordinate
selection is a complete binary dot product of those bits and the
generated field power. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerPower GlobalParityTowerWords
open PermissionModulusPredicate PermissionModulusTest QuadraticVerifier.RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def dotP (M b a:Term k):Test k:=.sweep M Bool.xor false (.binary (·&&·)
  (digits b.up PermissionModulusTest.index) (digits a.up PermissionModulusTest.index))
def dualBits (u:Word i):List Bool:=List.ofFn (fun j=>bit (u j))
theorem dot_bit (i:ℕ) (M b a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (K:ℕ) (size:M.eval v=width i)
    (u:Word i) (z:(tower i).K) (original:view m (b.eval v) (width i)=dualBits u)
    (power:Holds i (a.eval v) m z) (bl:b.eval v+width i≤K) (al:a.eval v+width i≤K):
    PermissionModulusTest.Correct (dotP M b a) v K m (bit (dual i u z)):=by
  rw [GlobalParityTowerPower.sum_];let e:=finCongr size;let f:=fun j:Fin (width i)=>u j*(tower i).coords z j
  change PermissionModulusTest.Correct _ _ _ _ (bit (∑j,f j));rw [←e.sum_comp f]
  unfold dotP;apply GlobalParityFieldArithmetic.sum_;intro j;let t:=e j
  rw [show f t=u t*(tower i).coords z t from rfl,bit_mul]
  apply PermissionModulusTest.pair
  · have q:=view_field m _ _ _ original t
    simp only [PermissionModulusTest.Correct,digits,Test.safe,Test.value,Term.plus,Term.eval,Bin.eval,Term.lifted,idx]
    exact ⟨by have h:=t.isLt;change j.val<width i at h;omega,q⟩
  · have q:=view_field m _ _ _ power t
    simp only [PermissionModulusTest.Correct,digits,Test.safe,Test.value,Term.plus,Term.eval,Bin.eval,Term.lifted,idx]
    exact ⟨by have h:=t.isLt;change j.val<width i at h;omega,q⟩
#print axioms dot_bit
end Paper7.GlobalParityFieldArithmetic
end
