import Paper7.NativeDfsChildPhysical
import Paper7.NativeDfsOwnerDirectory

/-! Arbitrary source-plan reads of the same computed child bank. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.File
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphCounter NativeBinary NativeGraphQuery NativeDfsNetwork.Scan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages ReductionLanguages
attribute [local irreducible] NativeGraphProgram.whole Scan.kernel Scan.prefixTables
set_option maxHeartbeats 450000 in
theorem relocated (plan:Plan 10) (v:Fin 14→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool):
    let xs:=rawEdges x y Y X;let z:=observed v;let t:=coord (v 0) (v 1) (v 2) (v 3) (v 7) (v 10) (v 9)
    let out:=rows 0 (memory (pre v xs)) (build.rows z)
    text_ (smallLimit.eval z) out (finish.eval z) (NativeGraphEmbed.place plan args10 base smallLimit) z=
      text_ (Scan.limit.eval t) (rows 0 (memory xs) (kernel.rows t)) (room.eval t) plan t:=by
  let z:=observed v;let t:=coord (v 0) (v 1) (v 2) (v 3) (v 7) (v 10) (v 9)
  let xs:=rawEdges x y Y X;let n:=NativeGraphQuery.size_ v;let h:=room.eval t
  let m:=memory (pre v xs);let s:=rows 0 (memory xs) (kernel.rows t)
  have src:rawLen.eval z=xs.length:=(raw_len v).trans (raw_size ..).symm
  have base_:base.eval z=n:=measured_size v
  have size:xs.length≤n:=by
    change (rawEdges x y Y X).length≤NativeGraphQuery.size_ v;rw [raw_size]
    have vl:(v 1).size≤v 1:=Nat.size_le.mpr Nat.lt_two_pow_self
    have vr:(v 2).size≤v 2:=Nat.size_le.mpr Nat.lt_two_pow_self
    have w:=Nat.mul_le_mul_left (v 0) (by omega:(v 1).size+(v 2).size+2≤v 1+v 2+2)
    unfold NativeGraphQuery.size_ sum_;omega
  have bytes:view m 0 (rawLen.eval z)=xs:=by
    rw [src];apply (view_congr _ _ _ _ (fun i hi=>pre_bits v xs _ (by simpa only [Nat.zero_add] using hi.trans_le size))).trans (memory_view xs)
  have data:=NativeFamilySubcall.value kernel args10 rawLen (.constant 0) base bound z m xs src
    (by rw [src,base_];change 0+xs.length≤n;omega) bytes
  have end_:bound.eval z=h:=(Family.Window.term_value ..).trans (congrArg (room.eval ·) (arg_values v))
  have more:=NativeFamilySubcall.live_bound kernel args10 rawLen bound z
  have good (j:ℕ) (hj:j<h):rows 0 m (build.rows z) (base.eval z+j:ℕ)=s j:=by
    have h:=data.2 j (hj.trans ((end_ ▸ more):h<_))
    rw [show Family.Window.args args10 z=t from arg_values v] at h;exact h
  have final_:=NativeGraphEmbed.printed plan args10 base smallLimit z (rows 0 m (build.rows z)) s h (finish.eval z) (smallLimit.eval z)
    (by change base.eval z+bound.eval z=base.eval z+h;rw [end_]) good le_rfl
  have lim:smallLimit.eval z=Scan.limit.eval t:=(Family.Window.term_value ..).trans (congrArg (Scan.limit.eval ·) (arg_values v))
  rw [show Family.Window.args args10 z=t from arg_values v] at final_
  exact final_.trans (congrArg (fun q=>text_ q s h plan t) lim)

end Paper7.NativeDfsNetwork.Directory.File
#print axioms Paper7.NativeDfsNetwork.Directory.File.relocated
