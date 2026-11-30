import Paper7.WordMultiTapeTableauProgram

/-! The complete tableau schedule for arbitrary fixed numbers of tracks
and an explicit finite input-state schema. Public support and the number
of actual free input bits are independent. -/
namespace Paper7.WordSimulation.MultiTape.GeneralTableau
open BooleanTree CounterCode.Stmt.Emitter UniformTableau

def clockRows (M : Machine q k B) (n t W : Term d) : Schema d:=
  let b:=baseTerm q k B n t W
  let next:=baseTerm q k B n (t.plus (.constant 1)) W
  .seq (commands M b W) (nextCols q k B b next W)

def source (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) : Schema d:=
  let W:=window L T
  .seq (columns q k B n W regs cells) (.each T (clockRows M n.up (.var (Fin.last d)) W.up))

def scratch (q k B : ℕ) (n L T : Term d) : Term d:=
  let W:=window L T
  (baseTerm q k B n T W).plus (cellCount q k B W)

theorem one_range (M : Machine q k B) (n t W : Term d) (v : Fin d→ℕ) :
    ((clockRows M n t W).tasks v).map Assignment.dst=List.range'
      (rowBase (n.eval v) (t.eval v) q k B (W.eval v)+count q k B (W.eval v)) (UniformTableau.stride q k B (W.eval v)):=by
  let w:=W.eval v
  let z:=t.eval v
  let nn:=n.eval v
  let c:=count q k B w
  let a:=q+k*B+k*3
  have next : rowBase nn (z+1) q k B w=rowBase nn z q k B w+c+a:=by simp [rowBase,UniformTableau.stride,Nat.succ_mul,c,a,Nat.add_assoc]
  change (((commands M _ _).tasks v)++((nextCols q k B _ _ _).tasks v)).map Assignment.dst=_
  rw [List.map_append,command_destinations,nextCols,column_destinations]
  simp only [base_value,Term.plus,Term.eval,Bin.eval]
  change List.range' (rowBase nn z q k B w+c) a++List.range' (rowBase nn (z+1) q k B w) c=_
  rw [next,List.range'_append_1,Nat.add_comm a c];rfl

theorem all_ranges (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ) :
    ((source M n L T regs cells).tasks v).map Assignment.dst=List.range' (n.eval v)
      (count q k B ((window L T).eval v)+T.eval v*UniformTableau.stride q k B ((window L T).eval v)):=by
  let W:=window L T
  let c:=count q k B (W.eval v)
  let D:=UniformTableau.stride q k B (W.eval v)
  let nn:=n.eval v
  change (((columns q k B n W regs cells).tasks v)++((Schema.each T (clockRows M n.up (.var (Fin.last d)) W.up)).tasks v)).map Assignment.dst=_
  rw [List.map_append,column_destinations]
  change List.range' nn c++((List.range (T.eval v)).flatMap _).map Assignment.dst=_
  rw [List.map_flatMap]
  have each (j : ℕ) :
      ((clockRows M n.up (.var (Fin.last d)) W.up).tasks (extend v j)).map Assignment.dst=List.range' (nn+c+j*D) D:=by
    rw [one_range];simp only [Term.lifted,Term.eval,extend,Fin.lastCases_last,rowBase]
    change List.range' (nn+j*D+c) D=List.range' (nn+c+j*D) D
    congr 1;omega
  rw [funext each,tiled_range,List.range'_append_1]

theorem all_length (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ) :
    ((source M n L T regs cells).tasks v).length=count q k B ((window L T).eval v)+T.eval v*UniformTableau.stride q k B ((window L T).eval v):=by
  simpa only [List.length_map,List.length_range'] using congrArg List.length (all_ranges M n L T regs cells v)

theorem ends_at (M : Machine q k B) (n L T : Term d)
    (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ) :
    n.eval v+((source M n L T regs cells).tasks v).length=(scratch q k B n L T).eval v:=by
  rw [all_length];simp only [scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count,rowBase];omega

#print axioms all_ranges
end Paper7.WordSimulation.MultiTape.GeneralTableau
