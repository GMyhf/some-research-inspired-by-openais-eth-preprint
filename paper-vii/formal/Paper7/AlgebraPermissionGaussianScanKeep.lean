import Paper7.AlgebraPermissionGaussianOffsets

/-! Even after a singular column, all later physical pivot scans
preserve the incoming persistent state on arbitrary scratch data. -/
namespace Paper7.PermissionGaussianScanKeep
open NativeBinary WordSimulation.MultiTape Interpreter Flat
  PermissionGaussianPreserve PermissionGaussianPivotPhase PermissionGaussianPivotTable PermissionGaussianPivotScan

theorem phase (w a d i:ℕ) (ha:a+w≤d):Keeps d (PermissionGaussianPivotPhase.code_ w a d i):=by
  intro m j hj
  have dc:d+w≤PermissionGaussianPivotPhase.cmp w d i:=by unfold PermissionGaussianPivotPhase.cmp prefix_;omega
  have hm:d≤mark w d i:=by unfold mark prefix_;omega
  have hp:d≤prefix_ w d (i+1):=by unfold prefix_;omega
  simp (disch:=omega) only [PermissionGaussianPivotPhase.code_,rows_append,rows,gate_value,if_neg]
  exact PermissionDivisionBits.less_old w d a (PermissionGaussianPivotPhase.cmp w d i) m dc (ha.trans (by omega)) j (by omega)

theorem keep (w d n:ℕ) (address:ℕ→ℕ) (fit:∀ i < n, address i+w≤d):
    Keeps d (PermissionGaussianPivotTable.code_ w d n address):=by
  apply append
  · apply append
    · exact fun m=>(initial w d m).1
    · apply loop;intro i hi;exact phase w (address i) d i (fit _ (List.mem_range.mp hi))
  · intro m j hj;apply (collect w d n m).1;unfold flags prefix_;omega

#print axioms keep
end Paper7.PermissionGaussianScanKeep
