import Paper7.GlobalParityFieldTableOriginal
import Paper7.AlgebraPermissionModulusFactor

/-! A Boolean program reads both actual binary operands and the
generated multiplication table and performs the two complete XORs.
It returns the chosen coordinate of their product in the same tower. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerStructure GlobalParityFieldMachine
open PermissionModulusPredicate PermissionModulusTest PermissionModulusFactor PermissionExposedGrid4
open QuadraticVerifier.RankReduction.Tape WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators Classical
theorem sum_ (N:Term k) {v:Fin k→ℕ} {K:ℕ} {m:ℤ→Bool} {body:Test (k+1)} (f:Fin (N.eval v)→F)
    (known:∀j:Fin (N.eval v),Correct body (extend v j) K m (bit (f j))):
    Correct (.sweep N Bool.xor false body) v K m (bit (∑j,f j)):=by
  let g:=fun i:ℕ=>if hi:i<N.eval v then f ⟨i,hi⟩ else 0
  have ok (j:Fin (N.eval v)):g j.val=f j:=dif_pos j.isLt
  have same:∑j:Fin (N.eval v),g j.val=∑j,f j:=Finset.sum_congr rfl (fun i _=>ok i)
  rw [←same,Fin.sum_univ_eq_sum_range g,←PermissionModulusFactor.parity]
  apply PermissionModulusTest.sweep;intro j hj;simpa only [g,dif_pos hj] using known ⟨j,hj⟩
def digits (A X:Term k):Test k:=.word (A.plus X)
def cell (B M A D Z:Term k):Test k:=
  let x:Term (k+1):=PermissionModulusTest.index
  let y:Term (k+2):=PermissionModulusTest.index
  .sweep M Bool.xor false (.binary (·&&·) (digits A.up x)
    (.sweep M.up Bool.xor false (.binary (·&&·) (digits D.up.up y)
      (GlobalParityFieldMachine.seek B.up.up M.up.up M.up.up x.up y Z.up.up))))
theorem true_cell (i:ℕ) (B M A D Z:Term k) (v:Fin k→ℕ) (K:ℕ) (m:ℤ→Bool)
    (size:M.eval v=width i) (z:Fin (width i)) (pos:Z.eval v=z.val) (x y:(tower i).K)
    (px:∀a:Fin (width i),A.eval v+a.val<K ∧ m (A.eval v+a.val:ℕ)=bit ((tower i).coords x a))
    (py:∀a:Fin (width i),D.eval v+a.val<K ∧ m (D.eval v+a.val:ℕ)=bit ((tower i).coords y a))
    (tab:∀a b c:Fin (width i),PermissionExposedGrid4.index (B.eval v) (width i) (width i) (width i) (width i) a b c<K ∧
      m (PermissionExposedGrid4.index (B.eval v) (width i) (width i) (width i) (width i) a b c:ℕ)=bit (triple (tower i) a b c)):
    Correct (cell B M A D Z) v K m (bit ((tower i).coords (x*y) z)):=by
  rw [product_];unfold cell
  let cast_:Fin (M.eval v)≃Fin (width i):=finCongr size
  let f:=fun a:Fin (width i)=>(tower i).coords x a*(∑b,(tower i).coords y b*triple (tower i) a b z)
  change Correct _ _ _ _ (bit (∑a,f a))
  rw [←cast_.sum_comp f]
  apply sum_;intro a;let a':=cast_ a
  rw [show f a'=((tower i).coords x a')*(∑b,(tower i).coords y b*triple (tower i) a' b z) from rfl,bit_mul]
  apply PermissionModulusTest.pair
  · simpa only [Correct,digits,Test.safe,Test.value,Term.plus,Term.eval,Bin.eval,Term.lifted,idx] using px a'
  · let w:=extend v a.val
    let L:=finCongr ((Term.lifted M v a.val).trans size)
    let g:=fun b:Fin (width i)=>(tower i).coords y b*triple (tower i) a' b z
    rw [←L.sum_comp g];apply sum_;intro b;let b':=L b
    rw [show g b'=(tower i).coords y b'*triple (tower i) a' b' z from rfl,bit_mul];apply PermissionModulusTest.pair
    · simpa only [Correct,digits,Test.safe,Test.value,Term.plus,Term.eval,Bin.eval,Term.lifted,idx] using py b'
    · have h:=tab a' b' z
      simpa only [Correct,GlobalParityFieldMachine.seek,Test.safe,Test.value,evaluate,Term.lifted,idx,size,pos] using h
#print axioms true_cell
end Paper7.GlobalParityFieldArithmetic
end
