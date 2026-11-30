import Paper7.NativeDfsScheduleRequest
import Paper7.NativeDfsPointFile

noncomputable section
namespace Paper7.NativeDfsSchedule.Point
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable NativeGraphFrame NativeGraphTrial NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat BooleanTree Interpreter PermissionBarePhysicalField PermissionBareRecordRelation
open CircuitLanguages ReductionLanguages

theorem incidence (v:Fin 8→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool)
    (pos:0<v 4) (live:v 4≤v 3):
    let xs:=rawEdges x y Y X
    text_ (sourceBudget.eval v) (rows 0 (memory xs) (computed.rows v)) (lastRow.eval v) sourceBits v=xs:=by
  let xs:=rawEdges x y Y X;let m:=rows 0 (memory xs) (computed.rows v);let U:=sourceBudget.eval v;let C:=lastRow.eval v
  obtain ⟨keep,grid,_⟩:=bank v (memory xs) pos live
  let h:=chooseWidth sourceBudget.up sourceBudget.up (Term.var (k:=8) 2).up (interval (.constant 0) sourceLength)
  let w:=extend (extend v (v 1).size) (v 2).size
  have one:=choose_width sourceBudget sourceBudget (.var 1) h v m C grid (enough v 1)
  have two:=choose_width sourceBudget.up sourceBudget.up (Term.var (k:=8) 2).up (interval (.constant 0) sourceLength)
    (extend v (v 1).size) m C
  simp only [Term.lifted] at two
  have len:sourceLength.eval w=xs.length:=by rw [sourceLength,Term.times_value,raw_size];simp only [w,Term.lifted,index_value,Term.plus,Term.eval,Bin.eval]
  have fit:xs.length≤U:=by
    change (rawEdges x y Y X).length≤sourceBudget.eval v;rw [raw_size,span]
    have vl : (v 1).size≤v 1:=Nat.size_le.mpr Nat.lt_two_pow_self
    have vr : (v 2).size≤v 2:=Nat.size_le.mpr Nat.lt_two_pow_self
    exact (Nat.mul_le_mul_left (v 0) (by omega:(v 1).size+(v 2).size+2≤v 1+v 2+2)).trans (Nat.le_add_left ..)
  have spare:U≤C:=by
    have at_:= (grid 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1
    simpa only [PermissionExposedPublicPowers.site,Cuboid.index,Nat.zero_mul,Nat.add_zero] using at_.le
  have data:view m 0 xs.length=xs:=
    (view_congr m (memory xs) 0 xs.length (fun j hj=>keep _ (by simpa only [Nat.zero_add] using hj.trans_le fit))).trans (memory_view xs)
  have cp:=interval_ (.constant (k:=10) 0) sourceLength U w m C (len ▸ fit) (by rw [len];change 0+xs.length≤C;omega)
  rw [len] at cp
  exact one.trans ((two grid (enough v 2)).trans (cp.trans data))

end Paper7.NativeDfsSchedule.Point
#print axioms Paper7.NativeDfsSchedule.Point.incidence
