import Paper7.DNNFExplicitCompactFields
import Paper7.DNNFExplicitCompactTraversal

/-! The same four-map traversal prints either all four coordinates of each
edge or the complete central NAND program with its original gate order. -/
namespace Paper7.DNNF.Explicit.CompactFile
open BitStream WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
abbrev Token:=Option Bool

def field (x : Term k):Printer Token k:=headerWord (some false) (some true) x
theorem field_text (x:Term k) (v:Fin k→ℕ):(field x).text v=(header.bits (x.eval v)).map some:=by
  rw [field,header_text];apply List.map_congr_left;intro b _;cases b <;>rfl

def writeEdge:EdgeWriter Token:=⟨fun x y a b=>append (field x) (append (field y) (append (field a) (field b)))⟩
theorem wrote_edge:Writes writeEdge (fun e=>(edge.bits e).map some):=by
  intro k x y a b v
  change (field x).text v++((field y).text v++((field a).text v++(field b).text v))=_
  simp only [field_text,edge_bits,List.map_append]

def sendRow (tag x y:Term k):Printer Token k:=append (field tag) (append (field x) (field y))
theorem sent (tag x y:Term k) (v:Fin k→ℕ):
    (sendRow tag x y).text v=(row.bits ⟨tag.eval v,x.eval v,y.eval v⟩).map some:=by
  change (field tag).text v++((field x).text v++(field y).text v)=_
  simp only [field_text,row_bits,List.map_append]

def fixedRows (rs:List CircuitFile.Record):Printer Token k:=text ((rs.flatMap row.bits).map some)
def writeGates:EdgeWriter Token:=⟨fun x y a b=>append (sendRow (.constant 0) x y)
    (append (sendRow (.constant 0) a b) (fixedRows CircuitFile.tail))⟩
theorem wrote_gates:Writes writeGates (fun e=>((CircuitFile.edgeRecords e).flatMap row.bits).map some):=by
  intro k x y a b v
  change (sendRow (.constant 0) x y).text v++((sendRow (.constant 0) a b).text v++(fixedRows CircuitFile.tail).text v)=_
  rw [sent,sent]
  simp only [CircuitFile.edgeRecords,List.cons_append,List.nil_append,List.flatMap_cons,List.map_append]
  rw [fixedRows,text_value];rfl

def one:EdgeWriter Unit:=⟨fun _ _ _ _=>letter ()⟩
theorem counted:Writes one (fun _=>[()]):=fun _ _ _ _ _=>rfl
theorem count_value (n:Term k) (v:Fin k→ℕ):
    ((traverse one n).text v).length=(Printed.entries (n.eval v)).length:=by
  rw [traversed (f:=fun _=>[()]) @counted];simp [List.length_flatMap]

def edges (n:Term k):Printer Token k:=
  Counted.withLength (traverse one n) (append (field index) (traverse writeEdge n.up))
def circuit (n:Term k):Printer Token k:=
  Counted.withLength (traverse one n)
    (append (field ((index.times (.constant 7)).plus (.constant 1)))
      (append (fixedRows [⟨2,1,0⟩]) (traverse writeGates n.up)))

theorem edge_file (n:Term k) (v:Fin k→ℕ):
    (edges n).text v=(encode edge (Printed.entries (n.eval v))).map some:=by
  rw [edges,File.measured_text,count_value,File.seq_text,field_text,index_value,traversed (f:=fun e=>(edge.bits e).map some) @wrote_edge,Term.lifted]
  simp only [encode,List.map_append,List.map_flatMap]

theorem circuit_file (n:Term k) (v:Fin k→ℕ):
    (circuit n).text v=(encode row (CircuitFile.rows (Printed.entries (n.eval v)))).map some:=by
  rw [circuit,File.measured_text,count_value,File.seq_text,field_text,File.seq_text,traversed (f:=fun e=>((CircuitFile.edgeRecords e).flatMap row.bits).map some) @wrote_gates,Term.lifted]
  simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,index_value,encode,CircuitFile.rows_length]
  rw [Nat.mul_comm _ 7]
  simp only [CircuitFile.rows,List.flatMap_cons,List.flatMap_assoc,List.map_append,List.map_flatMap]
  rw [fixedRows,text_value];simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

end Paper7.DNNF.Explicit.CompactFile
#print axioms Paper7.DNNF.Explicit.CompactFile.edge_file
#print axioms Paper7.DNNF.Explicit.CompactFile.circuit_file
