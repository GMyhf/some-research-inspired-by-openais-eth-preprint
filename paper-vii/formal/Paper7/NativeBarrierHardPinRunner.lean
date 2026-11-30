import Paper7.NativeBarrierHardPinGateList
import Paper7.NativeBarrierHardPinRead
import Paper7.NativeBarrierHardPinRAMTables
import Paper7.NativeBarrierHardPinAddressesRAM
namespace Paper7.NativeHardPins.Physical
open CircuitEncoding DefinitionalCNF

def rows (F:CNF (Wire (Fin w) g)):List (Tables.Record Sparse.IndexWord):=
  let P:=Sparse.indexed F
  (Tables.file P (Tables.wires w g)).map fun row=>row.name (Sparse.name P)

theorem bounded (c:Circuit (Fin w)) (ps:Pins w):
    (rows (formula c ps)).length≤40*records c ∧ ∀r∈rows (formula c ps),r.ports.length≤3:=by
  constructor
  · simpa only [rows,List.length_map] using Tables.file_size c ps
  · intro r mem;obtain ⟨old_,h,rfl⟩:=List.mem_map.mp mem
    simpa only [Tables.Record.name,List.length_map] using Tables.row_lengths _ _ (formula_bound c ps).2 old_ h

def prepare (w g:ℕ) (ps:Pins w) (gs:List RAM.Gate) (out:ℕ):List (Tables.Stored Sparse.IndexWord)×ℕ:=
  let F:=RAM.parseFormula w g ps gs out;let N:=Sparse.size F
  let idx:=Sparse.Index.scan N (Sparse.addressOwner F)
  let packed:=Sparse.offsets idx.degree (Tables.wires w g)
  let stored:=Tables.writeFile (rows F)
  (stored.1,stored.2+idx.ops+packed.ops+12*(w+g)+100*gs.length+12*F.length+20*N+10)

theorem read_names (P:Sparse.Ports (F:CNF (Wire (Fin w) g))) (e:Sparse.Edge P×Bool) (m:RAM.Bank):
    m (Sparse.name P e).wire=Tables.spin P (m∘RAM.address) e:=by obtain ⟨⟨v,i⟩,s⟩:=e;cases i <;>rfl

def leaf (w:ℕ) (gs:List RAM.Gate) (tables:List (Tables.Stored Sparse.IndexWord)) (m:RAM.Bank):Bool×ℕ:=
  let z:=RAM.execute w m gs
  let res:=Tables.readFile (fun addr=>z.1 addr.wire) tables
  (res.1,z.2+res.2+3)

theorem uses_rows (F:CNF (Wire (Fin w) g)) (m:RAM.Bank):
    (Tables.readFile (fun addr=>m addr.wire) (Tables.writeFile (rows F)).1).1=
      (Tables.file (Sparse.indexed F) (Tables.wires w g)).all (fun r=>r.lookup (Tables.spin (Sparse.indexed F) (m∘RAM.address))):=by
  rw [Tables.writeFile,Tables.file_read,rows,List.all_map]
  apply List.all_congr rfl;intro row
  change (row.name (Sparse.name _)).lookup _=_;rw [Tables.named]
  apply congrArg row.lookup;funext e;exact read_names _ _ _

def compiled (c:Circuit (Fin w)) (ps:Pins w):=prepare w c.gates ps (RAM.code c.table) (RAM.address c.output)

theorem leaf_value (c:Circuit (Fin w)) (ps:Pins w) (m:RAM.Bank) (valid:Agrees ps (fun i=>m i.val)):
    (leaf w (RAM.code c.table) (compiled c ps).1 m).1=c.eval (fun i=>m i.val):=by
  simp only [compiled,prepare,RAM.parsed,leaf,uses_rows]
  exact Tables.source_read c ps (fun i=>m i.val) valid m (fun _=>rfl)

theorem preparation (c:Circuit (Fin w)) (ps:Pins w):(compiled c ps).2≤19000*records c:=by
  let F:=formula c ps;have h:=bounded c ps;have H:=linear c ps;have write_:=Tables.file_writes (rows F) h.2
  change (rows F).length≤40*records c∧_ at h
  have read_:Sparse.size F≤12*records c:=H.2.1
  have n_:F.length≤4*records c:=H.1
  simp only [compiled,prepare,RAM.parsed,Sparse.Index.operations,Sparse.offset_sum,RAM.code_length,Tables.wires,List.length_append,List.length_ofFn]
  change (Tables.writeFile (rows F)).2+8*Sparse.size F+(5*(w+c.gates)+1)+12*(w+c.gates)+100*c.gates+12*F.length+20*Sparse.size F+10≤_
  have ratio:w+c.gates+1=records c:=rfl;omega

theorem leaf_cost (c:Circuit (Fin w)) (ps:Pins w) (m:RAM.Bank):
    (leaf w (RAM.code c.table) (compiled c ps).1 m).2≤7000*records c:=by
  let F:=formula c ps;have h:=bounded c ps;have gate:=RAM.execution_ops (RAM.code c.table) w m
  rw [RAM.code_length] at gate
  have read_:=Tables.file_reads (rows F) (fun addr=>(RAM.execute w m (RAM.code c.table)).1 addr.wire) h.2
  change (rows F).length≤40*records c ∧ _ at h
  simp only [leaf,compiled,prepare,RAM.parsed,Tables.writeFile]
  have ratio:w+c.gates+1=records c:=rfl
  change (RAM.execute w m (RAM.code c.table)).2+
    (Tables.readFile (fun addr=>(RAM.execute w m (RAM.code c.table)).1 addr.wire) ((rows F).map Tables.emit)).2+3≤_;omega

end Paper7.NativeHardPins.Physical
#print axioms Paper7.NativeHardPins.Physical.leaf_value
#print axioms Paper7.NativeHardPins.Physical.preparation
#print axioms Paper7.NativeHardPins.Physical.leaf_cost

