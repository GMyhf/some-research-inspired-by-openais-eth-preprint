import Paper7.NativeDfsScheduleBank
import Paper7.NativeDfsNextGraph

/-! Supply the graph selector's current and successor scales from the
actual schedule rows. Both binary endpoint widths are measured before
the bare parent incidence prefix is copied. -/
noncomputable section
namespace Paper7.NativeDfsSchedule
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream
open NativeGraphLabels NativeGraphMeasure NativeGraphFrame NativeGraphTrial NativeGraphCounter NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat BooleanTree Interpreter PermissionBarePhysicalField PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsNetwork.Scan (unaryField unary_field parentDims)

def fields:Fin 14→PermissionBarePhysicalField.Field 8:=
  ![input (.var 0),input (.var 1),input (.var 2),exponentCell (.var 5),
    input (.constant 0),input (.constant 0),input (.constant 0),input (.var 6),input (.constant 0),
    exponentCell (plus1 (.var 5)),input (.var 7),input (.constant 0),input (.constant 0),input (.constant 0)]
def sourceLength:Term 10:=(Term.var (k:=8) 0).up.up.times ((index.up.plus index).plus (.constant 2))
def sourceBits:Plan 8:=chooseWidth sourceBudget sourceBudget (.var 1)
  (chooseWidth sourceBudget.up sourceBudget.up (Term.var (k:=8) 2).up (interval (.constant 0) sourceLength))
def request:Plan 8:=frame (by decide:14≤252) (fun i=>unaryField (by decide) i (fields i)) sourceBits

theorem bytes (v:Fin 8→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool)
    (pos:0<v 4) (live:v 4≤v 3):
    let t:=(v 3/v 4).log2;let xs:=rawEdges x y Y X
    let q:=parentDims (v 0) (v 1) (v 2) (NativePrinted.exponent t (v 5)) (v 6) (v 7) (NativePrinted.exponent t (v 5+1))
    let m:=rows 0 (memory xs) (computed.rows v)
    text_ (sourceBudget.eval v) m (lastRow.eval v) request v=Fields.bits (RawFamily.binarySource (by decide:14≤252) q xs):=by
  let t:=(v 3/v 4).log2;let xs:=rawEdges x y Y X;let m:=rows 0 (memory xs) (computed.rows v)
  let C:=lastRow.eval v;let U:=sourceBudget.eval v
  let q:=parentDims (v 0) (v 1) (v 2) (NativePrinted.exponent t (v 5)) (v 6) (v 7) (NativePrinted.exponent t (v 5+1))
  obtain ⟨keep,grid,display⟩:=bank v (memory xs) pos live
  have now:= (display (.var 5) (by change v 5≤v 5+1;omega)).2
  have later:= (display (plus1 (.var 5)) le_rfl).2
  have good (j:Fin 14):Exact (fields j) v m C (q j):=by
    fin_cases j <;>first | exact now | exact later | exact entered .. 
  have bound:t≤v 3:=(Nat.log2_le_self _).trans (Nat.div_le_self ..)
  have zero:0<U:=(Nat.zero_le _).trans_lt (enough v 3)
  have small (j:Fin 14):q j<U:=by
    fin_cases j
    · exact enough v 0
    · exact enough v 1
    · exact enough v 2
    · exact (NativePrinted.exponent_bound ..).trans_lt (bound.trans_lt (enough v 3))
    · exact zero
    · exact zero
    · exact zero
    · exact enough v 6
    · exact zero
    · exact (NativePrinted.exponent_bound ..).trans_lt (bound.trans_lt (enough v 3))
    · exact enough v 7
    all_goals exact zero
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
  have body:text_ U m C sourceBits v=xs:=one.trans ((two grid (enough v 2)).trans (cp.trans data))
  let hk:14≤252:=by decide
  let hs:Fin 14→Plan 8:=fun j=>unaryField hk j (fields j)
  have hh:=header_ hk hs q v m C U (fun j=>unary_field hk j (fields j) U v m C (q j) (good j) (small j)) 14 le_rfl
  change text_ U m C (header hs 14 le_rfl) v++(text_ U m C (expand _ sourceBits) v++text_ U m C (atom hk .end_) v)=_
  rw [hh,expanded,atom,literal_,body,RawFamily.binarySource,exact_bytes,RawFamily.file]
  simp only [List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.append_assoc];rfl

end Paper7.NativeDfsSchedule
#print axioms Paper7.NativeDfsSchedule.bytes
