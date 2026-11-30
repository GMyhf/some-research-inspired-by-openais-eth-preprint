import Paper7.CircuitLanguageExactWidthCNFShapes
import Paper7.CircuitLanguageExactWidthEnumeratePrinter
import Paper7.CircuitLanguageExactWidthListings
import Paper7.CircuitLanguageExactWidthNormalize

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open CircuitEncoding SharedCircuit Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactWords CompactMemory CompactOutput QuerySegments Cuboid ReductionLanguages

def rowsBound (N : Term k):=N.plus (.constant 4)
def columnsBound (N : Term k):=(N.plus (.constant 5)).times (.constant 12)
def scanning (N : Term k):=cell N.up.up (last k).up (last (k+1))
def blueprint (N : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (scanning N).mask) (FormulaFootprint.lifted (scanning N).data)
def program (N : Term k):Family k:=.seq (CompactMemory.program N) (PairGrid.paint (rowsBound N) (columnsBound N) (blueprint N))
def outputs (N : Term k):=PairGrid.selection (rowsBound N) (columnsBound N) (blueprint N)

theorem stencil (c : Circuit (Fin w)) (N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) {b : ℕ} (sz:N.eval v=(source c).length)
    (H:Ready (NativeBinary.memory (source c)) m (N.eval v) b) (r j : ℕ):
    (if (blueprint N).value (env v r j 0) m then some ((blueprint N).value (env v r j 1) m) else none)=
      ((rows_ c)[r]?).bind (fun row=>row[j]?):=by
  let V:=extend (extend v r) j
  have tag (h : ℕ):(column k).eval (env v r j h)=h:=(selections v r j h).2.2
  rw [blueprint,UniformTableau.branch_value,UniformTableau.branch_value,tag,tag]
  simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
  change (if (FormulaFootprint.lifted (scanning N).mask).value (extend V 0) m then some ((FormulaFootprint.lifted (scanning N).data).value (extend V 1) m) else none)=_
  rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
  have h:=actual_cell c N.up.up (last k).up (last (k+1)) V m (by simpa only [V,Term.lifted] using H) (by simpa only [V,Term.lifted] using sz)
  change (scanning N).see V m=_
  simpa only [V,Term.lifted,last_at] using h

theorem packet_room (p : Program (CircuitEncoding.Op (Fin w)) n) (g r : ℕ) (row : Word) (member:row∈packets w g p r):
    row.length≤12*(w+g+5):=by
  induction p generalizing r with
  | empty=>simp [packets] at member
  | push p op ih=>
    rcases List.mem_append.mp member with h|h
    · exact ih _ h
    · rw [List.mem_singleton] at h;rw [h];exact group_size .. 

theorem rows_room (c : Circuit (Fin w)) (row : Word) (member:row∈rows_ c):row.length≤12*((source c).length+5):=by
  have h:=source_size c
  rcases List.mem_append.mp member with h'|h'
  · rcases List.mem_append.mp h' with h'|h'
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h'
      rcases h' with rfl|rfl
      · have z:=head_size w;omega
      · have z:=head_size c.gates;omega
    · have z:=packet_room c.table c.gates 0 row h';omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h'
    rcases h' with rfl|rfl
    · have z:=clause_size w c.gates [(route w 0 (Code.address c.output),true)] (by change 1≤3;decide);omega
    · change 1≤_;omega

def written (c : Circuit (Fin w)):=IndexedCNF.file.bits ⟨w,c.gates,CircuitEncoding.formula c⟩

theorem collected (c : Circuit (Fin w)) (N : Term k) (v : Fin k→ℕ) (sz:N.eval v=(source c).length):
    FamilyFile.result (program N) (outputs N) v (NativeBinary.memory (source c))=written c:=by
  let m:=Interpreter.rows 0 (NativeBinary.memory (source c)) ((CompactMemory.program N).rows v)
  let R:=(rowsBound N).eval v;let C:=(columnsBound N).eval v
  obtain ⟨b,H⟩:=Exhaust.source_ready (source c) N v sz
  change FamilyFile.result (.seq (CompactMemory.program N) _) _ v (NativeBinary.memory (source c))=_
  rw [outputs,PairGrid.file]
  change (List.range R).flatMap (fun r=>(List.range C).filterMap (fun j=>if (blueprint N).value (env v r j 0) m then some ((blueprint N).value (env v r j 1) m) else none))=_
  have same (r : ℕ):(List.range C).filterMap (fun j=>if (blueprint N).value (env v r j 0) m then some ((blueprint N).value (env v r j 1) m) else none)=
      (List.range C).filterMap (fun j=>((rows_ c)[r]?).bind (fun row=>row[j]?)):=congrArg ((List.range C).filterMap ·) (funext (stencil c N v m sz H r))
  simp only [same]
  rw [written,←rows_bytes]
  apply WitnessRows.collect
  · have cap:=source_size c;change _≤N.eval v+4;rw [rows_count,sz];omega
  · intro row member
    have cap:=rows_room c row member
    simpa only [C,columnsBound,Term.times_value,Term.plus,Term.eval,Bin.eval,sz,Nat.mul_comm 12] using cap

def parameter:Term 1:=.var 0

theorem listed_printer:∃M : Decider,∃o : Fin M.k,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),
    Decoder.At M o (Fields.word (source c)) (Fields.word (written c)) (K*((source c).length+1)^d):=by
  let src:=fun a : Code.Packed=>Fields.word (source a.2)
  let dst:=fun a : Code.Packed=>written a.2
  have correct (a : Code.Packed) (_:True):FamilyFile.original (program parameter) (outputs parameter) (src a)=dst a:=by
    change FamilyFile.result (program parameter) (outputs parameter) (fun _=>(src a).1) (Streaming.sym false (Fields.bits (Fields.word _)))=_
    rw [Fields.bits_word]
    exact collected a.2 parameter (fun _=>(src a).1) rfl
  obtain ⟨M,o,K,d,run_⟩:=ExactWidth.Named.whole_file (program parameter) (outputs parameter) src dst (fun _=>True) correct
  refine ⟨M,o,K,d,?_⟩;intro w c;exact run_ ⟨w,c⟩ trivial

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.listed_printer

