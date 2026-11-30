import Paper7.NormalBarrierSparseWalshCISetup
import Paper7.NormalBarrierSparseWalshCIWorkSense
import Paper7.NormalBarrierSparseWalshCILinearWork

/-! One invocation constructs the hash family, evaluates real source
points, transforms the shared query files, and executes the charged
sparse decoder. Each cost contribution refers to that invocation. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Condenser Parameters Decoder Trie Storage CircuitEncoding

def hashCap (w b : ℕ) := 1+b*(1+4*w+2)
def readCap (b : ℕ) := 2*b+4

def execute (t s : ℕ) (C : X w→Job Bool) : Job (Trie.Tree w) :=
  let k:=min s (2^w)
  let n:=3^outer w
  let lib:=setup w n (b t 128 w) (m t 128 w k) (d t 128 w)
  let raw:=acquire C lib.1
  let done_:=finish raw
  let A:=sourceBank done_
  let h:=fun j i=>hashJob (lib.1[j.val]'j.isLt) i
  let B:=m t 128 w k*d t 128 w
  let y:=iterations h A k (readCap B) ⟨0,Nat.two_pow_pos _⟩ (w+w+1)
  (y.1,lib.2+total raw+total done_+y.2+1)

theorem execute_value (t s : ℕ) (C : X w→Job Bool) : (execute t s C).1=run t s (fun i=>(C i).1) := by
  simp only [execute,iterations_value,hash_exact,setup_value,source_value,run,parameterMatrices,maps]

def executeCap (q d_ w n b_ m_ k V : ℕ) :=
  let B:=m_*d_
  setupCap q d_ w n b_ m_ + q*((w+1)*(2^B*(queryCap w B V+2))) + q*((w+1)*fftCap w B) +
    (1+(w+w+1)*(roundCap q w B k (hashCap w B) (readCap B)+1))+1

theorem execute_price (t s : ℕ) (C : X w→Job Bool) (V : ℕ) (cc : ∀i,(C i).2≤V) :
    let k:=min s (2^w)
    (execute t s C).2≤executeCap (q t 128 w) (d t 128 w) w (3^outer w) (b t 128 w) (m t 128 w k) k V := by
  let k:=min s (2^w)
  let lib:=setup w (3^outer w) (b t 128 w) (m t 128 w k) (d t 128 w)
  let raw:=acquire C lib.1
  let done_:=finish raw
  let B:=m t 128 w k*d t 128 w
  let h:=fun (j:Fin (q t 128 w)) (i:X w)=>hashJob (lib.1[j.val]'j.isLt) i
  let A:=sourceBank done_
  let base:Fin (q t 128 w):=⟨0,Nat.two_pow_pos _⟩
  have ac:=acquire_price C lib.1 V cc
  have pc:=finish_price raw
  have it:=iterations_price h A k (readCap B) (hashCap w B) base (fun j i=>hash_price _ i) (source_price done_) (w+w+1)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (setup_price ..) ac) pc) it) 1

def originalJob (c : Circuit (Fin w)) (v : X (prepare w).width) := evaluate c (originalBits w v)
def circuitExecution (t s : ℕ) (c : Circuit (Fin w)) := execute t s (originalJob c)

theorem from_original (t s : ℕ) (c : Circuit (Fin w)) : (circuitExecution t s c).1=circuitProgram t s c := by
  rw [circuitExecution,execute_value]
  change run t s (fun i=>(evaluate c (originalBits w i)).1)=_
  simp only [(evaluated ..).1];rfl

theorem original_price (t s : ℕ) (c : Circuit (Fin w)) :
    let v:=(prepare w).width
    let k:=min s (2^v)
    (circuitExecution t s c).2≤
      executeCap (q t 128 v) (d t 128 v) v (3^outer v) (b t 128 v) (m t 128 v k) k ((c.gates+2)^2*4+w+2) :=
  execute_price t s _ _ (fun i=>(evaluated c (originalBits w i)).2)

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.from_original
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.original_price
