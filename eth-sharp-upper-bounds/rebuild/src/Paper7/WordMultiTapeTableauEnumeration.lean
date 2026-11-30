import Paper7.WordMultiTapeTableauUpdate

/-! Row coordinates are emitted in increasing order, including all
cells in each lane. Only the finite source-machine type is unrolled
statically. Window lengths are genuine counter-machine loop bounds. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open CounterCode.Stmt.Emitter BooleanTree

def group (xs : List α) (f : α→Schema d) : Schema d:=xs.foldr (fun x ys=>.seq (f x) ys) .empty
theorem group_tasks (xs : List α) (f : α→Schema d) (v : Fin d→ℕ) :
    (group xs f).tasks v=xs.flatMap (fun x=>(f x).tasks v):=by
  induction xs with | nil=>rfl | cons x xs ih=>change (f x).tasks v++(group xs f).tasks v=_;rw [ih];rfl

def columns (q k B : ℕ) (base W : Term d) (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) : Schema d:=
  .seq (group (List.finRange q) (fun r=>.set (regTerm base r) (regs r)))
    (group (List.finRange (k+k*B)) (fun code=>
      let l:=(laneCode k B).symm code
      .each W (.set (laneTerm q base.up W.up l (.var (Fin.last d))) (cells l))))

def commands (M : Machine q k B) (base W : Term d) : Schema d:=
  group (List.finRange (q+k*B+k*3)) (fun j=>
    let a:=(answerCode q k B).symm j
    .set (actionTerm base W a) (command M base W a))

theorem index_range (n : ℕ) : (List.finRange n).map Fin.val=List.range n:=by
  apply List.ext_getElem <;> simp

theorem fin_list (n : ℕ) (f : ℕ→List α): (List.finRange n).flatMap (fun j=>f j.val)=(List.range n).flatMap f:=by
  rw [←index_range,List.flatMap_map]

theorem single_map (xs : List α) (f : α→β) : xs.flatMap (fun x=>[f x])=xs.map f:=by
  induction xs with | nil=>rfl | cons x xs ih=>simp [ih]

theorem tiled_range (start n w : ℕ) :
    (List.range n).flatMap (fun j=>List.range' (start+j*w) w)=List.range' start (n*w):=by
  induction n with
  | zero=>simp
  | succ n ih=>simp only [List.range_succ,List.flatMap_append,ih,List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.succ_mul,List.range'_append_1]

theorem field_range (base q W : ℕ) (l : Lane k B) :
    (List.range W).map (laneLoc q base W l)=List.range' (base+q+(laneCode k B l).val*W) W:=by
  rw [List.range'_eq_map_range]
  congr 1;funext i;unfold laneLoc;ac_rfl

theorem column_destinations (q k B : ℕ) (base W : Term d) (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ):
    ((columns q k B base W regs cells).tasks v).map Assignment.dst=List.range' (base.eval v) (count q k B (W.eval v)):=by
  let b:=base.eval v
  let w:=W.eval v
  have first_ : ((List.finRange q).flatMap (fun r=>(Schema.set (regTerm base r) (regs r)).tasks v)).map Assignment.dst=List.range' b q:=by
    simp only [List.map_flatMap,Schema.tasks,List.map_cons,List.map_nil,reg_value]
    change (List.finRange q).flatMap (fun j=>[b+j.val])=_
    rw [fin_list q (fun j=>[b+j]),List.range'_eq_map_range,single_map]
  have second_ (i : Fin (k+k*B)) :
      let l:=(laneCode k B).symm i
      ((Schema.each W (Schema.set (laneTerm q base.up W.up l (.var (Fin.last d))) (cells l))).tasks v).map Assignment.dst=
          List.range' (b+q+i.val*w) w:=by
    dsimp only
    simp only [Schema.tasks,lane_value,Term.lifted,Term.eval,extend,Fin.lastCases_last,single_map,List.map_map,Function.comp_def]
    simpa only [Equiv.apply_symm_apply] using field_range b q w ((laneCode k B).symm i)
  change (((group (List.finRange q) _).tasks v)++((group (List.finRange (k+k*B)) _).tasks v)).map Assignment.dst=_
  rw [List.map_append,group_tasks,first_,group_tasks,List.map_flatMap]
  have eq :=funext second_
  rw [eq,fin_list (k+k*B) (fun j=>List.range' (b+q+j*w) w),tiled_range,List.range'_append_1];rfl

theorem command_destinations (M : Machine q k B) (base W : Term d) (v : Fin d→ℕ) :
    ((commands M base W).tasks v).map Assignment.dst=List.range' (base.eval v+count q k B (W.eval v)) (q+k*B+k*3):=by
  simp only [commands,group_tasks,List.map_flatMap,Schema.tasks,List.map_cons,List.map_nil,act_value,actionLoc,Equiv.apply_symm_apply]
  let b:=base.eval v+count q k B (W.eval v)
  simp only [←Nat.add_assoc]
  change (List.finRange (q+k*B+k*3)).flatMap (fun j=>[b+j.val])=_
  rw [fin_list _ (fun j=>[b+j]),single_map,List.range'_eq_map_range]

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.column_destinations
