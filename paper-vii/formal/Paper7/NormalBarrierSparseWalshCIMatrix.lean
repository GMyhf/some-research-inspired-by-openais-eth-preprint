import Paper7.NormalBarrierSparseWalshCIMonomial
import Paper7.NormalBarrierSparseWalshCIBinaryPower
import Paper7.NormalBarrierSparseWalshCIBuckets

/-! Materialize every seed matrix by binary exponentiation of two
encoded seed-field elements. Both the hash and its transpose then
use the same stored bits. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open QuadraticVerifier QuotientRecovery BinaryBasis BinaryModulus Polynomial TraceSlices
open scoped BigOperators Polynomial

abbrev Blocks (w m d : ℕ) := Vector (Vector (Row d×ℕ) m) w

def blocks (g a v : Row (d+1)) (n b w m : ℕ) : Blocks w m (d+1) :=
  Vector.ofFn fun i=>Vector.ofFn fun j=>columnWord g a v n b m i j

def cell (B : Blocks w m d) (i : Fin w) (j : Fin m) := (B[i.val]'i.isLt)[j.val]'j.isLt

def bitColumn (B : Blocks w m d) (i : Fin w) (j : Fin (m*d)) :=
  let p:=finProdFinEquiv.symm j
  entry (cell B i p.1).1 p.2

def matrix (B : Blocks w m d) : X w→ₗ[F]X (m*d) :=
  LinearMap.pi (fun j=>form (packed (fun i=>bitColumn B i j)))

theorem matrix_unit (B : Blocks w m d) (i : Fin w) (j : Fin (m*d)) :
    matrix B (unit i) j=bitColumn B i j := by
  change form (packed (fun i=>bitColumn B i j)) (unit i)=_
  rw [unit_eq,unit_value,entry_packed]

theorem actual_seed (g a v : Row (d+1)) [Fact (Irreducible (divisor g))]
    (n : ℕ) (np : 0<n) [CharP (AdjoinRoot (binomial n (decode g a))) 2] (b w m : ℕ) :
    matrix (blocks g a v n b w m)=seed (g:=binomial n (decode g a)) (monic_X_pow_sub_C _ np.ne')
      (chart g).symm w b m (decode g v) := by
  apply (Pi.basisFun F (Fin w)).ext
  intro i
  rw [←unit_eq]
  funext j
  rw [matrix_unit,seed_apply]
  let p:=finProdFinEquiv.symm j
  let e:=i.val*(2^b)^p.1.val
  change entry (cell (blocks g a v n b w m) i p.1).1 p.2=
    (chart g).symm (output _ _ m _ (decode g v) p.1) p.2
  rw [column_evaluation n np]
  let result_:=(columnWord g a v n b m i p.1).1
  have represented : chart g (entry result_)=(decode g a)^(e/n)*(decode g v)^(e%n) := (columnWord_exact ..).1
  rw [←represented,LinearEquiv.symm_apply_apply]
  simp [cell,blocks,result_]

def blockCost (B : Blocks w m d) := ∑i:Fin w,∑j:Fin m,(cell B i j).2

theorem block_cost (g a v : Row (d+1)) (n b w m : ℕ) :
    blockCost (blocks g a v n b w m)≤w*(m*(4*(w+b*m+1)+1)) := by
  calc
    _≤∑_i:Fin w,∑_j:Fin m,(4*(w+b*m+1)+1) := by
      apply Finset.sum_le_sum;intro i _;apply Finset.sum_le_sum;intro j _
      simpa only [cell,blocks,Vector.getElem_ofFn] using (columnWord_exact g a v n b m i j).2
    _=_ := by simp

def backward (B : Blocks w m d) (x : X (m*d)) : X w := fun i=>dot x (bitColumn B i)

theorem backward_exact (B : Blocks w m d) (x : X (m*d)) : backward B x=transpose (matrix B) x := by
  funext i
  have col : matrix B (unit i)=bitColumn B i:=funext (matrix_unit B i)
  have h:=transpose_dot (matrix B) x (unit i)
  rw [col] at h
  have ident (v : X w) : dot v (unit i)=v i := by simp [dot,unit,mul_ite]
  exact (ident _).symm.trans h |>.symm

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.actual_seed
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.block_cost
