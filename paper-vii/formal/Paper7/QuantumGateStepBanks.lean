import Paper7.QuantumMatrixBlocks

/-! A single fixed physical step handles every original gate at a
named wire: it emits the literal arrays, multiplies exactly at a
single-wire hit, resets at a two-wire hit, and copies the previous
matrix on every other wire. -/
namespace Paper7.QuantumGateStepBanks
open QuantumGates QuantumCyclotomic QuantumSegments QuantumPolynomial QuantumMatrixProgram QuantumGateLiterals QuantumMatrixBlocks
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def idNumbers (j:ℕ):ℤ:=coords (ident (yAt j) (xAt j)) (cAt j)
def idBank (w d:Term k):=d.plus w
def gateSeed (w d:Term k):=off d w 17
def gateBank (w d:Term k):=(gateSeed w d).plus w
def output (w d:Term k):=off d w 82
def choose (op j l r:Term k) (single_ prior reset_:Family k):Family k:=
  .branch (op.minus (.constant 6)) (.constant 0) (.branch j l single_ prior) (.branch j l reset_ (.branch j r reset_ prior))
def program (w base old op j l r:Term k) (first_:Bool):Family k:=
  let id:=idBank w base;let seed:=gateSeed w base;let A:=gateBank w base;let B:=if first_ then id else old;let dst:=output w base
  .seq (generate idNumbers w base 16) (.seq (select_ op (catalog w seed))
    (choose op j l r (prod w A B dst) (move w B dst) (move w id dst)))
theorem id_phase (w D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let q:=rows 0 m ((generate idNumbers w D 16).rows v);agree (D.eval v) q m ∧ Holds (w.eval v) ((idBank w D).eval v) q ident:=by
  obtain ⟨keep,read⟩:=generated idNumbers w D v m 16;refine ⟨keep,?_⟩;intro y x i
  have p:yAt (position y x i)=y ∧ xAt (position y x i)=x ∧ cAt (position y x i)=i ∧ position y x i<16:=by
    cases y <;>cases x <;>fin_cases i <;>decide
  simpa only [off,Term.plus,Term.times_value,Term.eval,Bin.eval,idNumbers,idBank,p.1,p.2.1,p.2.2.1] using read _ p.2.2.2
theorem gate_phase (w D op:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (g:Single) (h:op.eval v=QuantumCircuitFile.singleTag g):
    let q:=rows 0 m ((select_ op (catalog w D)).rows v);agree (D.eval v) q m ∧ Holds (w.eval v) ((D.plus w).eval v) q (single g):=by
  obtain ⟨save,at_⟩:=literal₁ op w D g v m h;refine ⟨save,?_⟩;intro y x i
  simpa only [off,Term.plus,Term.times_value,Term.eval,Bin.eval] using at_ y x i
theorem offsets (w d:Term k) (v:Fin k→ℕ):
    (idBank w d).eval v=d.eval v+w.eval v ∧ (gateSeed w d).eval v=d.eval v+17*w.eval v ∧
    (gateBank w d).eval v=d.eval v+18*w.eval v ∧ (output w d).eval v=d.eval v+82*w.eval v:=by
  simp only [idBank,gateSeed,gateBank,output,off,Term.plus,Term.times_value,Term.eval,Bin.eval];exact ⟨trivial,trivial,by omega,trivial⟩
#print axioms id_phase
end Paper7.QuantumGateStepBanks
