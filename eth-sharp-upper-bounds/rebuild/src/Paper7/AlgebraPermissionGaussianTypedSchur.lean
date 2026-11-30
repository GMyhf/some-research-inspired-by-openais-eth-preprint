import Paper7.AlgebraPermissionGaussianTables
import Paper7.AlgebraPermissionGaussianPhysicalCells

/-! Connect the finite integer matrix in the source Bareiss recurrence to
all physical rows of the transposition and the fraction-free update. -/
namespace Paper7.PermissionGaussianTypedSchur
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat
  PermissionGaussianRectangle PermissionGaussianTables PermissionGaussianMinors PermissionGaussianRun

 theorem swapped (w a flags d:ℕ) (r:Fin (n+1)) (A:ZSquare (n+1)) (m:ℤ→Bool)
    (fit:a+w*((n+1)*(n+1))≤d) (flagFit:flags+(n+1)≤d) (src:Holds w a m A)
    (one:∀i:Fin (n+1),m (flags+i:ℕ)=decide (i=r)):
    Holds w d (rows 0 m (PermissionGaussianSwapTable.code_ w n a flags d)) (moved A r):=by
  have out:=(PermissionGaussianSwapTable.result w n a flags d r _ m fit flagFit ((PermissionGaussianTables.read ..).mp src) (by
    intro i hi;rw [one ⟨i,hi⟩];by_cases h:i=r.val
    · simp [h]
    · simp [h,show (⟨i,hi⟩:Fin (n+1))≠r from fun e=>h (congrArg Fin.val e)])).2
  intro i j;exact (out i j i.isLt j.isLt).trans (congrArg (encode w) (move w A r i j))

theorem cross (A:ZSquare (n+1)) (i j:Fin n):PermissionGaussianSchurTable.numerator (ints A) i j=
    PermissionGaussianStep.numerator A i j:=by
  unfold PermissionGaussianSchurTable.numerator PermissionGaussianStep.numerator
  change ints A (0:Fin (n+1)) (0:Fin (n+1))*ints A i.succ j.succ-ints A i.succ (0:Fin (n+1))*ints A (0:Fin (n+1)) j.succ=_
  simp only [at_]

theorem stepped (k a previous d:ℕ) (A:ZSquare (n+1)) (den:ℤ) (m:ℤ→Bool)
    (fit:a+(k+1)*((n+1)*(n+1))≤d) (pf:previous+(k+1)≤d)
    (src:Holds (k+1) a m A) (prev:view m previous (k+1)=encode (k+1) (den:Word (k+1)))
    (nz:den≠0) (dw:den.natAbs<2^k)
    (valid:∀i j,den∣PermissionGaussianStep.numerator A i j ∧ (PermissionGaussianStep.numerator A i j).natAbs<2^k):
    Holds (k+1) d (rows 0 m (PermissionGaussianSchurTable.code_ k n a previous d)) (PermissionGaussianStep.step A den):=by
  have out:=(PermissionGaussianSchurTable.result k n a previous d (ints A) den m fit pf ((PermissionGaussianTables.read ..).mp src) prev nz dw (by
    intro i j hi hj;have eq:=cross A ⟨i,hi⟩ ⟨j,hj⟩;exact eq.symm ▸ valid ⟨i,hi⟩ ⟨j,hj⟩)).2
  intro i j;simpa only [cross,PermissionGaussianStep.step] using out i.val j.val i.isLt j.isLt

#print axioms swapped
#print axioms stepped
end Paper7.PermissionGaussianTypedSchur
