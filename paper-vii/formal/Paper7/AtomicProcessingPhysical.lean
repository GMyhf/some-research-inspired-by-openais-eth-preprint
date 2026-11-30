import Paper7.AtomicProcessingProgram
import Paper7.WordMultiTapeFlatExecution

/-! The chronological finite circuit is flattened on the actual original
tape cells. Each printed instruction is a head step, including the distances
to all operands and the requested output digits in their supplied order. -/
namespace Paper7.AtomicProcessing
open WordSimulation WordSimulation.MultiTape SharedCircuit BinaryPanel
open WordSimulation.MultiTape.Flat
variable {r w n o : ℕ}

def sourcePort (a : Address r w) : Sig := ⟨(finProdFinEquiv a).val,false⟩

def rawTape (x : Fin r→ℕ) : ℤ→Bool :=
  external (fun j : Fin (r*w) =>
    let a := finProdFinEquiv.symm j
    enc w (x a.1) a.2)

theorem original_pin (x : Fin r→ℕ) (a : Address r w) :
    sample (rawTape (w:=w) x) (sourcePort a)=enc w (x a.1) a.2 := by
  simp only [sample,sourcePort,rawTape,external_at,Equiv.symm_apply_apply,Bool.xor_false]

def outputPorts (ports : Fin o→Fin n×Fin p) (i : Fin o) :
    Register (Address r w) n p := (.inr (ports i).1,(ports i).2)

def programTape (p : ℕ) (P : Program (BoolGate (Address r w)) n)
    (ports : Fin o→Fin n×Fin p) :=
  bytecode (simulate p P) sourcePort (r*w) (outputPorts ports)

theorem program_result (p : ℕ) (P : Program (BoolGate (Address r w)) n)
    (ports : Fin o→Fin n×Fin p) (x : Fin r→ℕ) (fit : ∀i,x i<2^w) :
    let code := programTape p P ports
    let fin := run Interpreter.machine (Interpreter.embed (Interpreter.programTape code)
      (Interpreter.fresh (rawTape (w:=w) x))) code.length
    ∀i : Fin o,fin.tape 2 i.val 0=
      enc p ((P.run (BoolGate.interpret (fun a => (x a.1).testBit a.2.val)) (ports i).1).toNat : ℤ)
        (ports i).2 := by
  intro code fin i
  have outcome := real_outputs (simulate p P) sourcePort (r*w)
    (fun a => (finProdFinEquiv a).isLt) (outputPorts ports) (rawTape (w:=w) x)
  exact (outcome.2.2.2 i).trans (by
    simp only [original_pin,outputPorts]
    exact simulate_values p P x fit _ _)

theorem tape_work (p : ℕ) (P : Program (BoolGate (Address r w)) n)
    (ports : Fin o→Fin n×Fin p) :
    let q := inputWidth p (layout w)
    let G := r*(1+(w/chunk w+1)*priceEnvelope w q)+n*(p+2*gateBudget p)
    let A := r*w+G+o
    (programTape p P ports).length≤(G+o)*(6*A+3)+o*(2*A+1) := by
  dsimp only
  apply (bound (simulate p P) sourcePort (r*w) (fun a => (finProdFinEquiv a).isLt)
    (outputPorts ports)).trans
  have gate := polynomial_work p P
  dsimp only at gate
  gcongr

end Paper7.AtomicProcessing
