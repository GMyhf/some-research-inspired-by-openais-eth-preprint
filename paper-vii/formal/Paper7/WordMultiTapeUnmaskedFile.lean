import Paper7.WordMultiTapeCompiledExecution
import Paper7.WordMultiTapeRecordMemory

/-! A fixed five-tape ordinary machine reads the unmasked instruction
records of an arbitrary shared Boolean block and actually emits each
designated output, in order, before a genuine halting transition. -/
namespace Paper7.WordSimulation.MultiTape.Flat.OutputFile
open Interpreter RecordSource

def printAt (j : ℕ) : Fetch:=⟨j,.plain .emit⟩
def records (rs : List Row) (ids : List ℕ):=rs.flatMap gate++ids.map printAt

theorem expansion (rs : List Row) (ids : List ℕ) :
    StreamCode.ops (records rs ids)=(booleanProgram rs ids).map Guarded.Cmd.plain:=by
  simp only [records,StreamCode.ops,List.flatMap_append,accesses,booleanProgram,List.map_append,List.flatMap_map,emits,List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i _
  exact plain_visit i .emit

theorem live (rs : List Row) (ids : List ℕ) : ∀x∈records rs ids,x.instr≠.plain .halt:=by
  intro x hx;rcases List.mem_append.mp hx with l|r
  · exact StreamCode.live_records rs [] x (by simpa only [RecordSource.records,List.flatMap_nil,List.append_nil] using l)
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp r;exact (by decide : Guarded.Cmd.plain .emit≠.plain .halt)

def jobs {I O : Type} (c : Block I O) (p : I→Sig) (base : ℕ) (order : Fin o→O):=
  records (materialize c p base order) (emitted (base+c.gates) o)

theorem actual {I O : Type} (c : Block I O) (p : I→Sig) (base : ℕ) (fit : ∀i,(p i).cell<base)
    (order : Fin o→O) (m : ℤ→Bool) :
    let A:=base+c.gates+o
    let f:=jobs c p base order
    ∃t,t≤6*((c.gates+o)*(6*A+3)+o*(2*A+1))+9 ∧ let R:=run RecordSource.Physical.machine (RecordSource.Physical.start f m) t
      R.head 4=o ∧ (∀j : Fin o,R.tape 4 j.val 0=c.run (fun i=>sample m (p i)) (order j)) ∧
      RecordSource.Physical.machine.table.get (code (read R))=none := by
  let rs:=materialize c p base order
  let ids:=emitted (base+c.gates) o
  let xs:=records rs ids
  let ops:=bytecode c p base order
  have plain : StreamCode.ops xs=ops.map Guarded.Cmd.plain:=expansion rs ids
  obtain ⟨t,ht,_,head,wrote,stop⟩:=RecordSource.Physical.execute xs m (live rs ids)
  rw [plain,Guarded.ordinary] at head wrote
  have work:=(Printer.relative_cost xs).1
  have fee:=StreamCode.price_bound xs
  change (file xs).length≤2*(StreamCode.ops xs).length at work
  rw [plain,List.length_map] at work ht
  have limit:=Flat.bound c p base fit order
  change ops.length≤_ at limit
  have paid : t≤6*ops.length+9:=by omega
  have source:=real_outputs c p base fit order m
  have noHalt : ∀op∈ops,op≠.halt:=by
    intro op h;rcases List.mem_append.mp h with l|r;exact lines_live rs op l;exact emits_live ids op r
  have eq:=segment (programTape ops) (fresh m) ops rfl noHalt (loaded_start ops)
  change (run Interpreter.machine (embed (programTape ops) (fresh m)) ops.length).head 0=ops.length ∧ _ at source
  rw [eq] at source
  refine ⟨t,paid.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 limit) 9),head.trans source.2.2.1,?_,stop⟩
  intro j
  exact (wrote j.val).trans (source.2.2.2 j)

end Paper7.WordSimulation.MultiTape.Flat.OutputFile
#print axioms Paper7.WordSimulation.MultiTape.Flat.OutputFile.actual
