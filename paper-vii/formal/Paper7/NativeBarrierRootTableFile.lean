import Paper7.NativeBarrierRootPointMenu

/-! All point replies are collected in increasing original grid
order and passed to the actual complete-table postprocessor. The
root input contains no derivative values or precomputed row table. -/
noncomputable section
namespace Paper7.NativeBarrierRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsOrigin.Table
open NativeMesh NativeBudget NativeDfsSchedule.Point.Menu
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

attribute [local irreducible] Root.M Root.C NativeDfsLagrange.Original.n0

def Problem.entries (r:Problem):List (Entry r.root.parent):=
  (List.ofFn (fun j:Fin r.slots=>Query.entries ⟨r,j⟩)).flatten

def Problem.reply (r:Problem) (j:ℕ):List Bool:=
  if h:j<r.slots then Query.reply ⟨r,⟨j,h⟩⟩ else []

theorem Problem.recorded (r:Problem):NativeDfsBatch.collected r.reply r.slots=recordFile r.entries:=by
  unfold NativeDfsBatch.collected Problem.entries
  rw [PointRecords.flatten_records,List.ofFn_eq_map,List.flatMap_map,←List.map_coe_finRange r.slots,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  simp only [Problem.reply,dif_pos j.isLt,Query.reply]

theorem Problem.parent_file:Prints Problem.source (fun r=>r.root.parent.source):=
  fst_ (fun r:Problem=>r.root.parent.source)
    (fun r=>pair (tuple r.root.params) (NativeBarrierSource.switches r.root.switch))

theorem Problem.parent_field (j:Fin 7):Prints Problem.source (fun r=>tally (r.root.parent.params j)):=
  Problem.parent_file.then_ (rawTerm (by decide:7≤252) (fun r:Problem=>r.root.parent.params) (fun _=>[]) (.var j))

theorem Problem.slot_count:Prints Problem.source (fun r=>tally r.slots):=by
  have count_:=term Problem.source (by decide:7≤252) (fun r:Problem=>r.root.parent.params)
    Problem.parent_field ((Term.var 1).plus (.var 1))
  apply count_.congr
  intro r
  congr 1
  change 2^(r.root.k+1)+2^(r.root.k+1)=2^((r.root.k+1)+1)
  rw [pow_succ]
  omega

theorem Problem.records_file:Computes Problem.source (fun r=>recordFile r.entries):=by
  have query:Computes (fun q:Σr:Problem,Fin r.slots=>pair q.1.source (tally q.2.val))
      (fun q=>q.1.reply q.2.val):=by
    apply Query.ordinary.congr
    intro q
    simp only [Problem.reply,dif_pos q.2.isLt]
  have collected:=Computes.batch Problem.source Problem.slots Problem.reply
    (fun r=>Nat.two_pow_pos _) query
  have start:Prints Problem.source (fun r=>pair r.source (tally r.slots)):=
    (copy Problem.source).both Problem.slot_count
  exact (start.computes.then_ collected).congr Problem.recorded

def Problem.table (r:Problem):NativeDfsOrigin.Table.Problem:=⟨r.root.parent,r.entries⟩

theorem Problem.table_file:Computes Problem.source (fun r=>r.table.source):=
  Problem.parent_file.computes.both Problem.records_file

theorem Problem.postprocessed:Computes (fun r:Problem=>r.table.source) (fun r=>r.table.output):=by
  obtain ⟨D,o,A,e,run_⟩:=NativeDfsOrigin.Table.Problem.ordinary
  exact ⟨D,o,A,e,fun r=>run_ r.table⟩

theorem Problem.original_file:Computes Problem.source (fun r=>r.table.output):=
  Problem.table_file.then_ Problem.postprocessed

end Paper7.NativeBarrierRecovery
#print axioms Paper7.NativeBarrierRecovery.Problem.original_file
