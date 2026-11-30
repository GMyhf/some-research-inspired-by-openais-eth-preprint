import Paper7.NormalBarrierSparseWalshCIWordJobs
import Paper7.NormalBarrierSparseWalshCIWorkTables
import Paper7.NormalBarrierSparseWalshCIWorkCandidate

/-! Counted acquisition and processing with the same shared tables
as the circuit program. The original evaluator's work is charged at
each leaf, and every later lookup reads a materialized file. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier QuotientRecovery FastWalsh Storage Condenser Decoding Finset
open scoped BigOperators

def sampleJob (C : X w→Job Bool) (M : Blocks w m d) (f : Option (Fin w)) (a : X (m*d)) : Job ℤ :=
  let t:=transposeJob M a
  let v:=match f with | none=>t.1 | some i=>fun j=>t.1 j+unit i j
  let q:=C v
  (if q.1 then 1 else 0,t.2+q.2+w+2)

theorem sample_value (C : X w→Job Bool) (M : Blocks w m d) (f : Option (Fin w)) (a : X (m*d)) :
    (sampleJob C M f a).1=indicator (fun i=>(C i).1) (matrixAddress M f a) := by
  cases f <;> simp [sampleJob,transpose_value,matrixAddress,indicator];rfl

def queryCap (w b V : ℕ) := 1+w*(1+4*b+2)+V+w+2

theorem sample_price (C : X w→Job Bool) (V : ℕ) (original : ∀i,(C i).2≤V)
    (M : Blocks w m d) (f : Option (Fin w)) (a : X (m*d)) : (sampleJob C M f a).2≤queryCap w (m*d) V := by
  unfold sampleJob queryCap
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (transpose_price M a) (original _)) _) _

def acquire (C : X w→Job Bool) (bank : Vector (Blocks w m d) q) :=
  fill fun t f=>build (m*d) (sampleJob C (bank[t.val]'t.isLt) f)

theorem acquired_table (C : X w→Job Bool) (bank : Vector (Blocks w m d) q) (t : Fin q) (f : Option (Fin w)) :
    (access (acquire C bank) t f).1=(access (rawStore (fun i=>(C i).1) bank) t f).1 := by
  simp only [acquire,rawStore,stored,build_returns,sample_value]

theorem acquire_price (C : X w→Job Bool) (bank : Vector (Blocks w m d) q) (V : ℕ) (original : ∀i,(C i).2≤V) :
    total (acquire C bank)≤q*((w+1)*(2^(m*d)*(queryCap w (m*d) V+2))) := by
  calc
    _≤∑_t:Fin q,∑_f:Option (Fin w),2^(m*d)*(queryCap w (m*d) V+2) := by
      apply sum_le_sum;intro t _;apply sum_le_sum;intro f _
      rw [acquire,stored];exact (build_exact _ _ (sample_price C V original _ f)).2
    _=_ := by simp

def weighted (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) (a : X b) : Job ℤ :=
  let base:=lookup (access S t none).1 a
  let part_:=lookup (access S t f).1 a
  let delta:=match f with | none=>base.1 | some _=>base.1-part_.1
  ((2:ℤ)^w*delta,base.2+part_.2+w+4)

theorem weighted_value (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) (a : X b) :
    (weighted S t f a).1=(2:ℤ)^w*difference (fun j=>(access S t j).1) f a := by
  cases f <;> simp [weighted,lookup_exact,difference]

theorem weighted_cost (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) (a : X b) :
    (weighted S t f a).2≤2*(b+1)+w+4 := by simp [weighted,lookup_exact];omega

def transformed (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) :=
  let original:=build b (weighted S t f)
  let r:=fftJob original.1
  (r.1,r.2+original.2+1)

def finish (S : Store q w (Job (Table ℤ b))) := fill (transformed S)

theorem transformed_value (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) :
    (access (finish S) t f).1=(processed (fun j=>(access S t j).1) f).1 := by
  simp only [finish,stored,transformed,fft_value,build_returns,weighted_value,processed]

def fftCap (w b : ℕ) := (4*b+1)*2^b+2^b*(2*(b+1)+w+4+2)+1

theorem finish_price (S : Store q w (Job (Table ℤ b))) : total (finish S)≤q*((w+1)*fftCap w b) := by
  calc
    _ ≤∑_t:Fin q,∑_f:Option (Fin w),fftCap w b := by
      apply sum_le_sum;intro t _;apply sum_le_sum;intro f _
      rw [finish,stored];simp only [transformed,fft_value,fft_cost,fftCap]
      have u:=(build_exact _ _ (weighted_cost S t f)).2
      omega
    _=_ := by simp

def sourceBank (S : Store q w (Job (Table ℤ b))) : Bank q w b :=
  fun t f i=>
    let a:=lookup (access S t f).1 i
    (match f with | none=>a.1/2^b | some _=>a.1/(2*2^b),a.2+b+3)

theorem source_price (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) (i : X b) :
    (sourceBank S t f i).2≤2*b+4 := by simp [sourceBank,lookup_exact];omega

theorem source_value (C : X w→Job Bool) (bank : Vector (Blocks w m d) q) :
    content (sourceBank (finish (acquire C bank)))=
      ingest (processStore (rawStore (fun i=>(C i).1) bank)) := by
  funext t f i;cases f <;> simp [content,sourceBank,lookup_exact,transformed_value,acquired_table,ingest,processStore,stored]

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.source_value
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.finish_price
