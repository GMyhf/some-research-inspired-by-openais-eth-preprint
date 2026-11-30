import Paper7.NormalBarrierSparseWalshCIBitField
import Paper7.NormalBarrierSparseWalshCIBitTransform
import Paper7.NormalBarrierSparseWalshCIBitDecoder
import Paper7.NormalBarrierSparseWalshCIOutput
import Paper7.NormalBarrierSparseWalshCIAddress

/-! The input is the gate list of the original Boolean circuit.
Exponent construction, transform, updates, comparisons, candidate
selection and the signed division for the final count execute their
binary register programs on this same run. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitWork
open QuadraticVerifier TraceSlices Condenser Parameters Decoder Trie Storage CircuitEncoding Work

def execute_ (t s : ℕ) (C : X w→Job Bool) : Job (Trie.Tree w) :=
  let k:=min s (2^w)
  let n:=3^outer w
  let lib:=compiler w n (b t 128 w) (m t 128 w k) (d t 128 w)
  let raw:=acquire C lib.1
  let done_:=close raw
  let A:=storedBank done_
  let h:=fun j i=>hashJob (lib.1[j.val]'j.isLt) i
  let B:=m t 128 w k*d t 128 w
  let y:=iterate_ h A k (readCap B) ⟨0,Nat.two_pow_pos _⟩ (w+w+1)
  (y.1,lib.2+total raw+total done_+y.2+1)

theorem execute_eq (t s : ℕ) (C : X w→Job Bool) : execute_ t s C=Work.execute t s C := by
  simp only [execute_,Work.execute,compiler_eq,close_eq,stored_eq,iterate_eq]

def original (t s : ℕ) (c : Circuit (Fin w)) := execute_ t s (originalJob c)
theorem original_eq (t s : ℕ) (c : Circuit (Fin w)) : original t s c=circuitExecution t s c := execute_eq .. 

def emit (w : ℕ) (m : Trie.Tree (prepare w).width) :=
  (active m).map fun j=>((prepare w).project j,Register.quotient (read _ m j) (2^((prepare w).width-w)))

def count (w : ℕ) (m : Trie.Tree (prepare w).width) :=
  Register.quotient (read _ m 0) (2^((prepare w).width-w))

theorem emit_eq (w : ℕ) (m : Trie.Tree (prepare w).width) : emit w m=unpack w m := by
  simp (disch:=positivity) [emit,unpack,Register.quotient_value]

theorem answers (t s : ℕ) (tp : 0<t) (sp : 0<s) (c : Circuit (Fin w))
    (promise : (TraceSlices.spectrum (predicate c)).card≤s) :
    let y:=original t s c
    let xs:=emit w y.1
    ∀u z,(u,z)∈xs ↔ walsh (predicate c) u≠0 ∧ z=walsh (predicate c) u := by
  dsimp only
  rw [original_eq,emit_eq]
  exact (output_exact c t s tp sp promise).2.2

theorem count_eq (t s : ℕ) (tp : 0<t) (sp : 0<s) (c : Circuit (Fin w))
    (promise : (TraceSlices.spectrum (predicate c)).card≤s) :
    count w (original t s c).1=(accepted c.eval:ℤ) := by
  obtain ⟨eq,_⟩:=run_exact t s tp sp (extended (predicate c)) ((prepared_card _).le.trans promise)
  simp only [original_eq,from_original,count,circuitProgram,eq,Register.quotient_value _ _ (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat]
  exact zero_readout c

end Paper7.NormalBarrier.SparseWalshCI.BitWork
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.answers
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.count_eq
