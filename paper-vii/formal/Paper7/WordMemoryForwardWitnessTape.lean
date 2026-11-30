import Paper7.WordMemoryForwardWitness
import Paper7.WordMultiTapeUnmaskedFile

/-! Run the full forward witness on one fixed ordinary five-tape
record interpreter. The input consists of the original registers and
a data-independent finite file determined by the processor and clock. -/
namespace Paper7.WordSimulation.PackedLog.Reply
open GateClauses DefinitionalCNF MultiTape

def width (c : Processor s b B) (n : ℕ):=s+n*B+(witnessCircuit c n).gates+s
def numbering (c : Processor s b B) (n : ℕ) : Var c n≃Fin (width c n):=
  (((((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr (numbered _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)
    |>.trans finSumFinEquiv

def rawWire (i : Fin s) : Flat.Sig:=⟨i.val,false⟩
def commands (c : Processor s b B) (n : ℕ):=Flat.OutputFile.jobs (full c n) rawWire s (numbering c n).symm
def price (c : Processor s b B) (n : ℕ):=
  let G:=n*coefficient c n+(witnessCircuit c n).gates
  let O:=width c n
  let A:=s+G+O
  6*((G+O)*(6*A+3)+O*(2*A+1))+9

theorem witness_tape (c : Processor s b B) (n : ℕ) (v : State s) :
    ∃t,t≤price c n ∧ let R:=MultiTape.run RecordSource.Physical.machine (RecordSource.Physical.start (commands c n) (Flat.external v)) t
      R.head 4=width c n ∧
      (∀x : Var c n,R.tape 4 (numbering c n x).val 0=(full c n).run v x) ∧
      Holds (relation c n) (fun x=>R.tape 4 (numbering c n x).val 0) ∧
      RecordSource.Physical.machine.table.get (MultiTape.code (MultiTape.read R))=none:=by
  let P:=numbering c n
  have small:=full_cost c n
  have correct (i : Fin s) : Flat.sample (Flat.external v) (rawWire i)=v i:=by simp [rawWire,Flat.sample,Flat.external_at]
  obtain ⟨t,ht,head,bits_,halt⟩:=Flat.OutputFile.actual (full c n) rawWire s (fun i=>i.isLt) P.symm (Flat.external v)
  let R:=MultiTape.run RecordSource.Physical.machine (RecordSource.Physical.start (commands c n) (Flat.external v)) t
  have fields (x : Var c n) : R.tape 4 (P x).val 0=(full c n).run v x:=by
    have h:=bits_ (P x);simpa only [P,Equiv.symm_apply_apply,correct] using h
  have holds_ : Holds (relation c n) (fun x=>R.tape 4 (P x).val 0):=by rw [funext fields];exact full_holds c n v
  refine ⟨t,ht.trans ?_,head,fields,holds_,halt⟩
  have mono (g G o : ℕ) (bound : g≤G) :
      6*((g+o)*(6*(s+g+o)+3)+o*(2*(s+g+o)+1))+9≤6*((G+o)*(6*(s+G+o)+3)+o*(2*(s+G+o)+1))+9:=by gcongr
  exact mono _ _ _ small

end Paper7.WordSimulation.PackedLog.Reply
#print axioms Paper7.WordSimulation.PackedLog.Reply.witness_tape
