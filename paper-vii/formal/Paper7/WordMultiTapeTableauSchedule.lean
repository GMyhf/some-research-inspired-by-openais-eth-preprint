import Paper7.WordMultiTapeTableauBinary

/-! At each clock the address sequence contains first every action
bit in the current slice and then every cell in the next. Juxtaposing
these intervals yields one contiguous, forward-only tableau. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open BooleanTree CounterCode.Stmt.Emitter

def window (n T : Term d):=((Term.constant 2).times T).plus (n.plus (.constant 1))
theorem window_value (n T : Term d) (v : Fin d→ℕ) : (window n T).eval v=windowSize (n.eval v) (T.eval v):=by
  simp only [window,Term.plus,Term.eval,Bin.eval,Term.times_value,windowSize,Nat.add_assoc]

def clockRows (M : Machine q k 2) (n t W : Term d) : Schema d:=
  let b:=baseTerm q k 2 n t W
  let next:=baseTerm q k 2 n (t.plus (.constant 1)) W
  .seq (commands M b W) (nextCols q k 2 b next W)

def source (M : Machine q k 2) (ctrl : Fin q→Bool) (n T : Term d) : Schema d:=
  let W:=window n T
  .seq (initialColumns ctrl k n T W) (.each T (clockRows M n.up (.var (Fin.last d)) W.up))

def scratch (q k : ℕ) (n T : Term d) : Term d:=
  let W:=window n T
  (baseTerm q k 2 n T W).plus (cellCount q k 2 W)

theorem one_range (M : Machine q k 2) (n t W : Term d) (v : Fin d→ℕ) :
    ((clockRows M n t W).tasks v).map Assignment.dst=List.range'
      (rowBase (n.eval v) (t.eval v) q k 2 (W.eval v)+count q k 2 (W.eval v)) (stride q k 2 (W.eval v)):=by
  let w:=W.eval v
  let z:=t.eval v
  let nn:=n.eval v
  let c:=count q k 2 w
  let a:=q+k*2+k*3
  have next : rowBase nn (z+1) q k 2 w=rowBase nn z q k 2 w+c+a:=by simp [rowBase,stride,Nat.succ_mul,c,a,Nat.add_assoc]
  change (((commands M _ _).tasks v)++((nextCols q k 2 _ _ _).tasks v)).map Assignment.dst=_
  rw [List.map_append,command_destinations,nextCols,column_destinations]
  simp only [base_value,Term.plus,Term.eval,Bin.eval]
  change List.range' (rowBase nn z q k 2 w+c) a++List.range' (rowBase nn (z+1) q k 2 w) c=_
  rw [next,List.range'_append_1,Nat.add_comm a c];rfl

theorem all_ranges (M : Machine q k 2) (ctrl : Fin q→Bool) (n T : Term d) (v : Fin d→ℕ) :
    ((source M ctrl n T).tasks v).map Assignment.dst=List.range' (n.eval v)
      (count q k 2 ((window n T).eval v)+T.eval v*stride q k 2 ((window n T).eval v)):=by
  let W:=window n T
  let c:=count q k 2 (W.eval v)
  let D:=stride q k 2 (W.eval v)
  let nn:=n.eval v
  change (((initialColumns ctrl k n T W).tasks v)++((Schema.each T (clockRows M n.up (.var (Fin.last d)) W.up)).tasks v)).map Assignment.dst=_
  rw [List.map_append,initialColumns,column_destinations]
  change List.range' nn c++((List.range (T.eval v)).flatMap _).map Assignment.dst=_
  rw [List.map_flatMap]
  have each (j : ℕ) :
      ((clockRows M n.up (.var (Fin.last d)) W.up).tasks (extend v j)).map Assignment.dst=List.range' (nn+c+j*D) D:=by
    rw [one_range];simp only [Term.lifted,Term.eval,extend,Fin.lastCases_last,rowBase]
    change List.range' (nn+j*D+c) D=List.range' (nn+c+j*D) D
    congr 1;omega
  rw [funext each,tiled_range,List.range'_append_1]

theorem all_length (M : Machine q k 2) (ctrl : Fin q→Bool) (n T : Term d) (v : Fin d→ℕ) :
    ((source M ctrl n T).tasks v).length=count q k 2 ((window n T).eval v)+T.eval v*stride q k 2 ((window n T).eval v):=by
  simpa only [List.length_map,List.length_range'] using congrArg List.length (all_ranges M ctrl n T v)

theorem ends_at (M : Machine q k 2) (ctrl : Fin q→Bool) (n T : Term d) (v : Fin d→ℕ) :
    n.eval v+((source M ctrl n T).tasks v).length=(scratch q k n T).eval v:=by
  rw [all_length];simp only [scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count,rowBase];omega

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.all_ranges
