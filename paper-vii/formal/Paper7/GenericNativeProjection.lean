import Paper7.GenericNativeAtomicFiles

/-! Uniform necessity in U3's atomic-input criterion. The projection
program is a real one-gate source file, printed from the public index.
Precomposing any uniform compiler for all given Boolean DAGs produces
the required uniform public-index family of native bit decoders. -/
noncomputable section
namespace Paper7.GenericNative.Projection
open SharedCircuit NativeDfsControl NativeDfsControl.Files
open NormalBarrier.QuotientRecovery FileCompiler
attribute [local irreducible] Prints Computes

structure OutputCircuit where
  circuit : Given.Circuit
  result : Fin circuit.size
def OutputCircuit.source (c : OutputCircuit) := pair (Given.source c.circuit) (tally c.result.val)

def one (p : (w : ℕ) × Fin w) : OutputCircuit :=
  ⟨⟨p.1,1,GenericNative.projection p.1 p.2⟩,0⟩
def source (p : (w : ℕ) × Fin w) := pair (tally p.1) (tally p.2.val)

theorem printed : Prints source (OutputCircuit.source ∘ one) := by
  have label : Prints source (fun p=>Given.inputName p.2.val) := (copy source).second.tag false
  have gate : Prints source (fun p=>Site.file (Given.site
      (BoolGate.input (n:=0) p.2))) :=
    (constant source (Given.gateName 0)).both ((constant source [false]).both
      ((constant source [false]).both (label.both label)))
  exact (gate.both (constant source [])).both (constant source [])

structure Compiler (S : Signature) (T : Truth S)
    (atom : (w : ℕ) → (Fin w → Bool) → S.Value) (opcode : S.Op → Word) where
  translate : OutputCircuit → Macro S Unit
  printer : Prints OutputCircuit.source (fun c=>
    (Syntax.template opcode ((translate c).rename (fun _=>0))).file)
  correct : ∀c x,(translate c).value (fun _=>atom c.circuit.width x)=
    T.bit (c.circuit.body.run (BoolGate.interpret x) c.result)
  legal : ∀c x,Legal (fun _=>atom c.circuit.width x) (translate c).body

def Compiler.decoders {S : Signature} {T : Truth S}
    {atom : (w : ℕ) → (Fin w → Bool) → S.Value} {opcode : S.Op → Word}
    (C : Compiler S T atom opcode) (w : ℕ) : Decoder S T w where
  atom:=atom w
  code:=fun j=>C.translate (one ⟨w,j⟩)
  value:=fun x j=>C.correct (one ⟨w,j⟩) x
  legal:=fun x j=>C.legal (one ⟨w,j⟩) x

theorem necessary {S : Signature} {T : Truth S}
    {atom : (w : ℕ) → (Fin w → Bool) → S.Value} {opcode : S.Op → Word}
    (C : Compiler S T atom opcode) :
    Prints (WordClass.Physical.indexed tally id)
      (FileCompiler.Template.file ∘ AtomicFiles.template id C.decoders opcode) :=
  printed.then_ (C.printer.reindex one)

theorem simultaneous {S : Signature} {T : Truth S}
    {atom : (w : ℕ) → (Fin w → Bool) → S.Value} {opcode : S.Op → Word}
    (C : Compiler S T atom opcode) :
    Prints tally (fun w=>FoldFiles.frames ((List.finRange w).map
      (fun j=>AtomicFiles.output id C.decoders opcode ⟨w,j⟩))) :=
  AtomicFiles.build id C.decoders opcode tally (copy tally) (necessary C)

#print axioms necessary
#print axioms simultaneous
end Paper7.GenericNative.Projection
