import Paper7.GenericNativeEncoding
import Paper7.GenericNativeProjection
import Paper7.GenericNativeNormalForms

/-! U3: original arbitrary-primitive simulations and the atomic-input
criterion. The complete printed atomic target is the graph of all
single-input decoder sub-DAGs followed by the actual shared native
Boolean translation. The same object carries its value, legality,
primitive-size and physical public-generation proofs. -/
noncomputable section
namespace Paper7.GenericNative.Original
open SharedCircuit NativeDfsControl NativeDfsControl.Files
open NormalBarrier.QuotientRecovery FileCompiler
attribute [local irreducible] Prints Computes

def decoded {S : Signature} {T : Truth S} {w : ℕ} (D : Decoder S T w)
    (x : Fin w → Bool) : Fin w → S.Value :=
  fun j=>(D.code j).value (fun _=>D.atom x)

def values {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) : Fin n → S.Value :=
  (Blocks.translate T p).run (Blocks.Block.value (decoded D x))

theorem decoded_exact {S : Signature} {T : Truth S} {w : ℕ} (D : Decoder S T w)
    (x : Fin w → Bool) : decoded D x=T.bit ∘ x := funext (D.value x)

theorem native_value {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) :
    values D p x=T.bit ∘ p.run (BoolGate.interpret x) := by
  rw [values,decoded_exact]
  exact Blocks.values T p x

theorem native_legal {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) :
    (∀j,Legal (fun _=>D.atom x) (D.code j).body) ∧
      Blocks.Valid (decoded D x) (Blocks.translate T p) := by
  refine ⟨D.legal x,?_⟩
  rw [decoded_exact];exact Blocks.translated_legal T p x

theorem flat_value {S : Signature} {T : Truth S} {w n : ℕ} (D : Decoder S T w)
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) (j : Fin n) :
    (atomicOutputs D p j).value (fun _=>D.atom x)
      ((atomicCompile D p).state.body.run (Gate.value (fun _=>D.atom x)))=values D p x j := by
  rw [native_value]
  exact atomic_value D p x j

variable {α : Type} {S : Signature} {T : Truth S}
variable (width : α → ℕ) (D : (a : α) → Decoder S T (width a)) (opcode : S.Op → Word)
variable (count : α → ℕ) (program : (a : α) → Program (BoolGate (Fin (width a))) (count a))

def file (a : α) := pair
  (FoldFiles.frames ((List.finRange (width a)).map
    (fun j=>AtomicFiles.output width D opcode ⟨a,j⟩)))
  (FoldFiles.frames (Blocks.files opcode (Blocks.translate T (program a))))

theorem generated (header : α → Word) (sized : WordClass.Physical.Num header width)
    (decoder_code : Prints (WordClass.Physical.indexed header width)
      (Template.file ∘ AtomicFiles.template width D opcode))
    (given : Prints header (fun a=>Given.source ⟨width a,count a,program a⟩)) :
    Prints header (file width D opcode count program) := by
  have physical:=AtomicFiles.continuation width D opcode header sized decoder_code
    (fun a=>Given.sites (program a)) given
  apply physical.congr
  intro a
  apply congrArg (pair _)
  exact (Blocks.same_file opcode T ⟨width a,count a,program a⟩).symm

theorem sufficient (header : α → Word) (sized : WordClass.Physical.Num header width)
    (decoder_code : Prints (WordClass.Physical.indexed header width)
      (Template.file ∘ AtomicFiles.template width D opcode))
    (given : Prints header (fun a=>Given.source ⟨width a,count a,program a⟩))
    (K : α → ℕ) (size_bound : ∀a j,((D a).code j).size≤K a) :
    Prints header (file width D opcode count program) ∧
    (∀a,(atomicCompile (D a) (program a)).state.size≤width a*K a+count a*T.limit) ∧
    (∀a x,Legal (fun _=>(D a).atom x) (atomicCompile (D a) (program a)).state.body ∧
      values (D a) (program a) x=T.bit ∘ (program a).run (BoolGate.interpret x)) ∧
    ∃C e : ℕ,∀a,(file width D opcode count program a).length≤C*((header a).length+1)^e := by
  have written:=generated width D opcode count program header sized decoder_code given
  exact ⟨written,fun a=>atomic_size (D a) (program a) (K a) (size_bound a),
    fun a x=>⟨atomic_legal (D a) (program a) x,native_value (D a) (program a) x⟩,written.size_bound⟩

/-- Public-index decoders are necessary with the same real uniform
compiler, by precomposing only a physically printed one-gate program. -/
theorem necessary {atom : (w : ℕ) → (Fin w → Bool) → S.Value}
    (C : Projection.Compiler S T atom opcode) :
    Prints (WordClass.Physical.indexed tally id)
      (Template.file ∘ AtomicFiles.template id C.decoders opcode) ∧
      ∀w x j,((C.decoders w).code j).value (fun _=>atom w x)=T.bit (x j) :=
  ⟨Projection.necessary C,fun w x j=>(C.decoders w).value x j⟩

#print axioms generated
#print axioms sufficient
#print axioms necessary
end Paper7.GenericNative.Original
