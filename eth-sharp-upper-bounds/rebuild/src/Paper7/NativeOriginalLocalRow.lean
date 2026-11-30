import Paper7.NativeMatrixRowMachine
import Paper7.FinitePrecisionSelectedRows

/-! A printed packet contains no real column of the wrong owner.
Thus the same actual row program computes the original local value
from every real local column, with its original assignment bit. -/
namespace Paper7.NativeOriginalLocalRow
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine NativeOriginalMatrix NativeMatrixRow
  NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

theorem local_sum {R:Type} [CommRing R] {a B d groups:ℕ} {G:Layout a B}
    (L:TileMap G d groups) (s:Symbols B groups) (printed:Printed L s) (T:Word (a+1)) (z:R)
    (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g)) (bits:Cols L p g→Bool):
    localVal L s T z p g i bits=
      ∑j:Cols L p g,if bits j then weights G T z p (L.rowAt p ⟨g,i⟩) (L.colAt p ⟨g,j⟩) else 0:=by
  unfold localVal
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  by_cases own:src s p r=g
  · simp only [if_pos own,tileValue,bitR,mul_ite,mul_one,mul_zero]
  · rw [if_neg own]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact (own (printed.col p g r j).symm).elim

theorem source_output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (T:Word (a+1)) (p:Fin B) (g:Fin groups) (i:Fin (L.rows p g))
    (order:Fin N≃Cols L p g) (bits:Cols L p g→Bool) (z:AlgebraWord f w ell):
    let xs:=NativeMatrixRow.sourceFile a (G.rowSlot p (L.rowAt p ⟨g,i⟩)).val
      (fun j=>(G.colSlot p (L.colAt p ⟨g,order j⟩)).val) (fun j=>bits (order j))
      (PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    rep f hm degree (rows 0 (NativeBinary.memory xs)
      (NativeMatrixRow.machineFamily.rows ![w,ell,n,a,2^a,T.val,N])) (NativeMatrixRow.accumulator w ell n a N)
      (localVal L s T z p g i bits):=by
  have result_:=NativeMatrixRow.source_output f hm degree G T p (L.rowAt p ⟨g,i⟩)
    (fun j=>L.colAt p ⟨g,order j⟩) (fun j=>bits (order j)) z
  have summed:=order.sum_comp (fun j:Cols L p g=>
    if bits j then weights G T z p (L.rowAt p ⟨g,i⟩) (L.colAt p ⟨g,j⟩) else 0)
  dsimp only at result_ ⊢
  rw [summed,←local_sum L s printed T z p g i bits] at result_
  exact result_

#print axioms local_sum
#print axioms source_output
end Paper7.NativeOriginalLocalRow
