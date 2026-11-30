import Paper7.AlgebraPermissionGaussianStageStatus

/-! A surviving pivot is the same row as the source first-nonzero
search. The whole switched matrix and the next denominator are read
back from its physical addresses. -/
namespace Paper7.PermissionGaussianStagePivot
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat
  PermissionGaussianMinors PermissionGaussianRun PermissionGaussianOffsets PermissionGaussianStage
  PermissionGaussianTables PermissionGaussianStageStatus PermissionGaussianRectangle
  PermissionGaussianPivotPhase PermissionGaussianPivotTable

theorem picked (k N n s:ℕ) (dim:n+1≤N) (A:ZSquare (n+1)) (m:ℤ→Bool)
    (fit:∀i:Fin (n+1),(A i 0).natAbs<2^k) (src:Holds (k+1) (matrix (k+1) s) m A):
    let w:=k+1;let c:=scan_ w N s;let p:=pivots k N n s m
    p (prefix_ w c (n+1))=(pivotRow A).isSome ∧
      ∀i:Fin (n+1),p (flags w c (n+1)+i:ℕ)=decide (pivotRow A=some i):=by
  exact (PermissionGaussianPivotTable.value k (scan_ (k+1) N s) n (column (k+1) n s) A m
    (fun i=>col_fit _ _ _ _ dim i i.isLt) fit (fun i=>src i 0)).2

theorem switch_ (k N n s:ℕ) (dim:n+1≤N) (A:ZSquare (n+1)) (m:ℤ→Bool)
    (fit:∀i:Fin (n+1),(A i 0).natAbs<2^k) (src:Holds (k+1) (matrix (k+1) s) m A)
    (r:Fin (n+1)) (ok:pivotRow A=some r):
    Holds (k+1) (swap_ (k+1) N s) (switched k N n s m) (moved A r):=by
  let w:=k+1;let c:=scan_ w N s;let a:=swap_ w N s;let p:=pivots k N n s m
  have cap_:matrix w s+w*((n+1)*(n+1))≤c:=original_fit w s dim
  have old:=scanned k N n s dim m
  have orig:Holds w (matrix w s) p A:=fun i j=>(below_view m p c _ w old ((bounded i.isLt j.isLt w _).trans cap_)).trans (src i j)
  apply PermissionGaussianTypedSchur.swapped _ _ _ _ _ _ _ (cap_.trans (swap_low ..)) (flags_fit w s dim) orig
  intro i;have flag:=(picked k N n s dim A m fit src).2 i
  rw [ok] at flag;simpa only [Option.some.injEq,eq_comm] using flag

theorem pivot_word (w a:ℕ) (A:ZSquare (n+1)) (q:ℤ→Bool) (H:Holds w a q A):
    view q a w=encode w (A 0 0:Word w):=by simpa only [addr,Fin.val_zero,Nat.zero_mul,Nat.add_zero,Nat.mul_zero] using H 0 0

#print axioms picked
#print axioms switch_
end Paper7.PermissionGaussianStagePivot
