import Paper7.WordMultiTapeCounterBounds

/-! A fixed row template addresses its operands via physical unary
registers. It writes the same public records consumed by the gate
interpreter, including each possibly repeated read and write address. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt

abbrev RefOp (k : ℕ) := Fin k × Guarded.Cmd

def requests (d q : Fin k) : List (RefOp k)→Stmt RecordSource.Sym k
  | []=>.skip
  | (i,op)::ls=>.seq (writeRecord i d q op) (requests d q ls)

def effective (regs : Fin k→ℕ) (ls : List (RefOp k)) := ls.map (fun (i,op)=>(⟨regs i,op⟩:RecordSource.Fetch))
def billing (regs : Fin k→ℕ) (ls : List (RefOp k)) := (ls.map (fun r=>10*regs r.1+5)).sum+1

theorem requested (s : Store RecordSource.Sym k) (d q : Fin k) (ls : List (RefOp k))
    (dq : d≠q) (ed : s.reg d=0) (eq : s.reg q=0)
    (clean : ∀op∈ls,op.1≠d ∧ op.1≠q) :
    Does (requests d q ls) s (billing s.reg ls) {s with out:=s.out++RecordSource.file (effective s.reg ls)} := by
  induction ls generalizing s with
  | nil=>simpa [requests,billing,effective,RecordSource.file] using Does.skip s
  | cons head ls ih=>
    obtain ⟨i,op⟩:=head
    let S:Store RecordSource.Sym k:={s with out:=s.out++RecordSource.record ⟨s.reg i,op⟩}
    obtain ⟨id_,iq⟩:=clean (i,op) List.mem_cons_self
    have A : Does (writeRecord i d q op) s (10*s.reg i+5) S:=written_record s i d q op id_ iq dq ed eq 
    have B:=ih S ed eq (fun b h=>clean b (List.mem_cons_of_mem _ h))
    have billed : 10*s.reg i+5+billing S.reg ls=billing s.reg ((i,op)::ls):=by simp [billing,S];omega
    simpa only [requests,billed,S,effective,RecordSource.file,List.map_cons,List.flatMap_cons,List.append_assoc] using Does.seq A B

def gateRefs (i j dst : Fin k) (lut : Fin 16) : List (RefOp k) :=
  [(i,.plain .loadA),(j,.plain .loadB),(dst,.plain (.write lut))]

def gateValue (regs : Fin k→ℕ) (i j dst : Fin k) (lut : Fin 16) : Interpreter.Row := ⟨regs i,regs j,regs dst,lut⟩

theorem gate_fetches (regs : Fin k→ℕ) (i j dst : Fin k) (lut : Fin 16) :
    effective regs (gateRefs i j dst lut)=RecordSource.gate (gateValue regs i j dst lut) := rfl

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.requested
