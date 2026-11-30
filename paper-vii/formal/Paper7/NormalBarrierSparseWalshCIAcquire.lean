import Paper7.NormalBarrierSparseWalshCIPublicFamily
import Paper7.NormalBarrierSparseWalshCIStorage

/-! The real acquisition job caches all signed original point reads
before processing any short transform. Both taps of a bit difference
read the same stored table family, including the common unmasked table. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Storage
open QuadraticVerifier QuotientRecovery FastWalsh Condenser Finset
open scoped BigOperators

def matrixAddress (M : Blocks w m d) (f : Option (Fin w)) (a : X (m*d)) :=
  match f with | none=>backward M a | some i=>backward M a+unit i

theorem address_exact (M : Blocks w m d) (f : Option (Fin w)) (a : X (m*d)) :
    matrixAddress M f a=address (matrix M) f a := by cases f <;> simp [matrixAddress,address,backward_exact]

def rawStore (C : X w→Bool) (bank : Vector (Blocks w m d) q) :
    Store q w (Table ℤ (m*d)×ℕ) :=
  fill (fun t f=>tabulate (m*d) (fun a=>indicator C (matrixAddress (bank[t.val]'t.isLt) f a)))

def processStore (data : Store q w (Table ℤ b×ℕ)) : Store q w (Table ℤ b×ℕ) :=
  fill fun t f=>processed (fun j=>(access data t j).1) f

def rawPrice (raw : Store q w (Table ℤ b×ℕ)) : ℕ := ∑t:Fin q,∑f:Option (Fin w),(access raw t f).2

def ingest (cache : Store q w (Table ℤ b×ℕ)) : Decoding.Data (Fin q) (X b) w :=
  fun t f i=>
    let z:=get (access cache t f).1 i
    match f with | none=>z/2^b | some _=>z/(2*2^b)

theorem acquisition_count (C : X w→Bool) (bank : Vector (Blocks w m d) q) :
    rawPrice (rawStore C bank)=q*((w+1)*2^(m*d)) := by
  unfold rawPrice rawStore
  simp only [stored,(reads ..).2,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul]

theorem process_count (data : Store q w (Table ℤ b×ℕ)) :
    rawPrice (processStore data)=q*((w+1)*(b*2^b)) := by
  unfold rawPrice processStore processed
  simp only [stored,(transform_exact _).2,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul]

theorem raw_exact (C : X w→Bool) (bank : Vector (Blocks w m d) q) (t : Fin q) (f : Option (Fin w)) :
    access (rawStore C bank) t f=sampleTable C (matrix (bank[t.val]'t.isLt)) f := by
  rw [rawStore,stored];unfold sampleTable
  simp only [address_exact]

theorem acquired (C : X w→Bool) (bank : Vector (Blocks w m d) q) :
    ingest (processStore (rawStore C bank))=Decoding.observed (fun t i=>matrix (bank[t.val]'t.isLt) i) (walsh C) := by
  rw [←Decoding.sensed]
  funext t f i
  have a (f : Option (Fin w)) : access (processStore (rawStore C bank)) t f=row C (matrix (bank[t.val]'t.isLt)) f := by
    rw [processStore,stored];simp only [raw_exact,row]
  cases f <;> simp [ingest,a,Decoding.sense]

end Paper7.NormalBarrier.SparseWalshCI.Storage
#print axioms Paper7.NormalBarrier.SparseWalshCI.Storage.acquired
#print axioms Paper7.NormalBarrier.SparseWalshCI.Storage.acquisition_count
