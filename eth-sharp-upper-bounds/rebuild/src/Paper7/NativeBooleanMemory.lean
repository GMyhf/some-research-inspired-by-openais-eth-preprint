import Paper7.NativeBooleanFold
import Paper7.NativeFrequencySemantics
import Paper7.NativeBinaryFieldNumber
import Paper7.NativeFamilySequencing

/-! Source-prefix agreement suffices for all actual numeric field
reads and bounded frequency scans; no agreement beyond that prefix is used. -/
namespace Paper7.NativeBooleanMemory
open NativeBinary PermissionExposedCompactRank CircuitLanguages.Preparation
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem all_congr_on (N:ℕ) (f g:ℕ→Bool) (same:∀i,i<N → f i=g i):
    (List.range N).all f=(List.range N).all g:=by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro h i hi
    rw [←same i (List.mem_range.mp hi)]
    exact h i hi
  · intro h i hi
    rw [same i (List.mem_range.mp hi)]
    exact h i hi

theorem all_fin (N:ℕ) (f:ℕ→Bool):
    (List.range N).all f=decide (∀i:Fin N,f i.val=true):=by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h i;exact h i.val (List.mem_range.mpr i.isLt)
  · intro h i hi;exact h ⟨i,List.mem_range.mp hi⟩

theorem number_same (m z:ℤ→Bool) (bound a h:ℕ) (saved:∀j:ℕ,j<bound → m j=z j) (fit:a+h≤bound):
    ResidueSlices.number m a h=ResidueSlices.number z a h:=by
  apply congrArg FiniteThreshold.number
  funext i
  exact saved _ (by have:=i.isLt;omega)

theorem three (F G H:Family k) (v:Fin k→ℕ) (m:ℤ→Bool):
    rows 0 m ((Family.seq F (.seq G H)).rows v)=rows 0 (rows 0 (rows 0 m (F.rows v)) (G.rows v)) (H.rows v):=
  NativeFamilySequencing.five .empty .empty F G H v m

#print axioms all_congr_on
#print axioms all_fin
#print axioms number_same
#print axioms three
end Paper7.NativeBooleanMemory
