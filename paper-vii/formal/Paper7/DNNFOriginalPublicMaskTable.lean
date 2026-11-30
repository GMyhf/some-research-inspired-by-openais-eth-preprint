import Paper7.DNNFOriginalPublicMaskRows

/-! One finite template prints all w columns of the bitmap, each with
2R cells in row-ordinal order. The fresh-range proof accounts also for
the all-zero input row and the entire first bit column. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable
open WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter UniformTableau

def line (b R j : Term d) : Schema d:=.each R (let r:=Term.var (Fin.last d)
  .seq (entry b.up R.up j.up r false) (entry b.up R.up j.up r true))
def table (b R w : Term d):Schema d:=.each w (line b.up R.up (.var (Fin.last d)))

theorem one_ok (m : ℤ→Bool) (b R j r : Term d) (v : Fin d→ℕ) (odd : Bool) (small : r.eval v<R.eval v) :
    ∀a∈(entry b R j r odd).tasks v,correctAt (refMem m (b.eval v) (R.eval v)) a:=by
  intro a h;obtain rfl:=List.mem_singleton.mp h
  simpa only [operand_value,target_value] using entry_correct m b R j r v odd small

theorem line_ok (m : ℤ→Bool) (b R j : Term d) (v : Fin d→ℕ) :
    ∀a∈(line b R j).tasks v,correctAt (refMem m (b.eval v) (R.eval v)) a:=by
  intro z hz;obtain ⟨i,small,body⟩:=List.mem_flatMap.mp hz
  let ix:=Term.var (Fin.last d)
  let ev:=extend v i
  have inside : ix.eval ev<R.up.eval ev:=by rw [Term.lifted];simpa only [ix,ev,Term.eval,extend,Fin.lastCases_last] using List.mem_range.mp small
  rcases List.mem_append.mp body with a|b'
  · simpa only [ev,Term.lifted] using one_ok m b.up R.up j.up ix ev false inside z a
  · simpa only [ev,Term.lifted] using one_ok m b.up R.up j.up ix ev true inside z b'

theorem table_ok (m : ℤ→Bool) (b R w : Term d) (v : Fin d→ℕ) :
    ∀a∈(table b R w).tasks v,correctAt (refMem m (b.eval v) (R.eval v)) a:=by
  intro z hz;obtain ⟨i,_,entry_⟩:=List.mem_flatMap.mp hz
  simpa only [Term.lifted] using line_ok m b.up R.up (.var (Fin.last d)) (extend v i) z entry_

theorem pair_range (a R : ℕ) : (List.range R).flatMap (fun i=>[a+(i+i+0),a+(i+i+1)])=List.range' a (R+R):=by
  induction R with
  | zero=>simp
  | succ r ih=>
    rw [List.range_succ,List.flatMap_append,ih]
    have last : List.range' (a+(r+r)) 2=[a+(r+r+0),a+(r+r+1)]:=by simp [List.range',Nat.add_assoc]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,←last,List.range'_append_1]
    congr 1;omega

theorem line_range (b R j : Term d) (v : Fin d→ℕ) :
    ((line b R j).tasks v).map Assignment.dst=List.range' (b.eval v+j.eval v*(R.eval v+R.eval v)) (R.eval v+R.eval v):=by
  simp only [line,Schema.tasks,List.map_flatMap,entry,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    operand_value,target_value,Term.lifted,Term.eval,extend,Fin.lastCases_last,address]
  exact pair_range _ _

theorem table_range (b R w : Term d) (v : Fin d→ℕ) :
    ((table b R w).tasks v).map Assignment.dst=List.range' (b.eval v) (w.eval v*(R.eval v+R.eval v)):=by
  change ((List.range (w.eval v)).flatMap _).map Assignment.dst=_
  rw [List.map_flatMap]
  simp only [line_range,Term.lifted,Term.eval,extend,Fin.lastCases_last,tiled_range]

theorem real (b R w : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) :
    let c:=table b R w
    let t:=b.plus (w.times (R.plus R))
    let W:=t.eval v+c.height
    let rs:=(c.compile t).rows v
    (∀i : Fin W,i.val<t.eval v→(RelativeSSA.circuit W (RelativeSSA.layers W rs)).run (fun j=>m j.val) i=refMem m (b.eval v) (R.eval v) i.val) ∧
      (RelativeSSA.circuit W (RelativeSSA.layers W rs)).gates=1+W*rs.length:=by
  let c:=table b R w
  let t:=b.plus (w.times (R.plus R))
  have map_:=table_range b R w v
  have len : (c.tasks v).length=w.eval v*(R.eval v+R.eval v):=by simpa only [List.length_map,List.length_range'] using congrArg List.length map_
  have end_ : b.eval v+(c.tasks v).length=t.eval v:=by rw [len];simp only [t,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have seed : agree (b.eval v) m (refMem m (b.eval v) (R.eval v)):=by
    intro i hi;simp only [refMem,Int.ofNat_le,if_neg (Nat.not_le_of_lt hi)]
  have proofs:=table_ok m b R w v
  have full:=original_program c v t m (refMem m (b.eval v) (R.eval v)) (b.eval v) (len.symm ▸ map_)
    (fun a h=>(proofs a h).1) (fun a h=>(proofs a h).2) seed end_.le
  rwa [end_] at full

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.MaskTable.real
