import Paper7.DNNFExplicitCircuitEmitter
import Paper7.DNNFExplicitTemplateProgram

namespace Paper7.DNNF.Explicit.CircuitFile
open CounterBank WordSimulation.MultiTape.CounterCode Stmt

def statement : Stmt Token 12 := .seq (writeWords (record ⟨2,1,0⟩)) (Template.graphProgram printer)

theorem program_run (N : ℕ) :
    ∃t,t≤2048*(N+1)^4+7 ∧ Does statement (startStore N []) t
      (bank ⟨N,N,0,0,0⟩ 0 0 0 (file (Printed.entries N))) := by
  let header:=record ⟨2,1,0⟩
  have first:Does (writeWords header) (startStore N []) 7 (startStore N header):=by
    simpa [header,record,unary,startStore] using words_run (startStore N []) header
  obtain ⟨t,bound,last⟩:=Template.graph_run printer N header
  refine ⟨7+t,by omega,?_⟩
  have output:header++Template.graphCode printer N=file (Printed.entries N):=by
    rw [Template.code_edges]
    simp only [file,rows,header,printer,List.flatMap_cons,List.flatMap_assoc]
    rfl
  simpa only [statement,output] using Does.seq first last

def Valid (n : ℕ) : List Record→Prop
  | []=>True
  | r::rs=>(r.tag ≤ 2 ∧ (r.tag = 1 → r.first < n ∧ r.second < n)) ∧ Valid (n+1) rs

theorem valid_append (n : ℕ) (rs ss : List Record) :
    Valid n (rs++ss)↔Valid n rs ∧ Valid (n+rs.length) ss := by
  induction rs generalizing n with
  | nil=>simp [Valid]
  | cons r rs ih=>
    simp only [List.cons_append,Valid,ih,List.length_cons]
    have eq:n+1+rs.length=n+(rs.length+1):=by omega
    rw [eq]
    tauto

theorem edge_valid (n : ℕ) (e : Printed.Edge) (pos : 0<n) : Valid n (edgeRecords e) := by
  simp [edgeRecords,tail,Valid]
  omega

theorem all_valid (n : ℕ) (es : List Printed.Edge) (pos : 0<n) :
    Valid n (es.flatMap edgeRecords) := by
  induction es generalizing n with
  | nil=>trivial
  | cons e es ih=>
    rw [List.flatMap_cons,valid_append]
    exact ⟨edge_valid n e pos,ih _ (by omega)⟩

theorem rows_valid (es : List Printed.Edge) : Valid 0 (rows es) := by
  refine ⟨⟨by decide,by decide⟩,?_⟩
  exact all_valid 1 es (by decide)

#print axioms program_run
#print axioms rows_valid
end Paper7.DNNF.Explicit.CircuitFile
