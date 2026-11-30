import Paper7.GlobalParityMomentBlock
import Paper7.GlobalParityFieldDot
import Paper7.GlobalParityBuiltProduct
import Paper7.NativeBinaryMemory

/-! The received moment coordinates are a single row-major bit file.
The coefficient of multiplication at one requested row and column
can be read as a binary dot product against the generated tower table. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerStructure GlobalParityFieldArithmetic
open PermissionExposedGrid4 PermissionModulusPredicate PermissionModulusTest QuadraticVerifier.RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators Classical
def transcript (i:ℕ) (v:Fin d→(tower i).K):List Bool:=
  List.ofFn (fun j:Fin (d*width i)=>let p:Fin d×Fin (width i):=finProdFinEquiv.symm j;bit ((tower i).coords (v p.1) p.2))
theorem at_coordinate (i:ℕ) (v:Fin d→(tower i).K) (r:Fin d) (a:Fin (width i)):
    memory (transcript i v) (r.val*width i+a.val:ℕ)=bit ((tower i).coords (v r) a):=by
  let j:=finProdFinEquiv (r,a)
  have address:j.val=r.val*width i+a.val:=by simp [j,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [←address]
  have len:(transcript i v).length=d*width i:=List.length_ofFn
  have read_:=memory_at (transcript i v) ⟨j.val,by rw [len];exact j.isLt⟩
  apply read_.trans;simp only [transcript,List.get_eq_getElem,List.getElem_ofFn]
  change bit ((tower i).coords (v (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2)=_
  rw [show finProdFinEquiv.symm j=(r,a) from finProdFinEquiv.symm_apply_apply _]
def coefficient (T:Stage m) (x:T.K) (a b:Fin m):F:=∑l,T.coords x l*triple T a l b
def cellTest (M B r a b:Term k):Test k:=
  let j:Term (k+1):=PermissionModulusTest.index
  .sweep M Bool.xor false (.binary (·&&·) (digits (r.times M).up j) (GlobalParityFieldMachine.seek B.up M.up M.up a.up j b.up))
theorem cell_checked (i:ℕ) (M B r a b:Term k) (v:Fin k→ℕ) (K:ℕ) (m:ℤ→Bool) (sz:M.eval v=width i)
    (x:(tower i).K) (u w:Fin (width i)) (eu:a.eval v=u.val) (ev:b.eval v=w.val)
    (data:∀j:Fin (width i),r.eval v*width i+j.val<K ∧ m (r.eval v*width i+j.val:ℕ)=bit ((tower i).coords x j))
    (tab:∀u p v':Fin (width i),index (B.eval v) (width i) (width i) (width i) (width i) u p v'<K ∧
      m (index (B.eval v) (width i) (width i) (width i) (width i) u p v':ℕ)=bit (triple (tower i) u p v')):
    Correct (cellTest M B r a b) v K m (bit (coefficient (tower i) x u w)):=by
  let eq:=finCongr sz;let f:=fun j:Fin (width i)=>(tower i).coords x j*triple (tower i) u j w
  change Correct _ _ _ _ (bit (∑j,f j))
  rw [←eq.sum_comp f];unfold cellTest;apply GlobalParityFieldArithmetic.sum_;intro j;let p:=eq j
  rw [show f p=((tower i).coords x p)*triple (tower i) u p w from rfl,bit_mul];apply PermissionModulusTest.pair
  · simpa only [Correct,digits,Test.safe,Test.value,Term.plus,Term.eval,Bin.eval,Term.lifted,Term.times_value,idx,sz] using data p
  · simpa only [Correct,GlobalParityFieldMachine.seek,Test.safe,Test.value,evaluate,Term.lifted,idx,sz,eu,ev] using tab u p w
#print axioms cell_checked
end Paper7.GlobalParityMoment
end
