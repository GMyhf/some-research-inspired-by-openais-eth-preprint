import Paper7.NormalBarrierSparseWalshCIWorkModulus
import Paper7.NormalBarrierSparseWalshCIWordJobs

/-! The matrix compiler runs the public binary search and noncube
scan once. Its block meter charges each binary field product, index
and exponent operation, and the construction of its output arrays. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Condenser BinaryModulus QuotientRecovery.BinaryBasis Finset
open scoped BigOperators

def indexCost (d w n b m : ℕ) := (w+b*m+n+d+m+8)^3

def matrixPrice (B : Blocks w m d) (n b : ℕ) :=
  blockCost B*fieldCap d+w*m*indexCost d w n b m+1

def matrixCap (d w n b m : ℕ) :=
  w*(m*(4*(w+b*m+1)+1))*fieldCap d+w*m*indexCost d w n b m+1

theorem one_matrix (g a v : Row (d+1)) (n b w m : ℕ) :
    matrixPrice (blocks g a v n b w m) n b≤matrixCap (d+1) w n b m :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (block_cost ..)) _) _

def modulusCap (q d : ℕ) := (q^2*(d+1)^2+q+1)*(d+3)^3

def setupCap (q d w n b m : ℕ) :=
  let C:=fieldCap d
  let one:=1+q*(2*C+d+1+1)+(d+1)*q+1
  let cubes:=1+q*(one+1)+(d+1)*q+1
  modulusCap q d+cubes+q*(matrixCap d w n b m+(d+1)^2+1)+1

def setup (w n b m : ℕ) : (d : ℕ)→Job (Vector (Blocks w m d) (2^d))
  | 0=>(seedMatrices w n b m 0,1)
  | d+1=>
    let scan_:=find (d+1)
    let g:=selected (d+1)
    let a:=noncubeJob g
    let lib:=Vector.ofFn (fun t=>blocks g a.1 (word (d+1) t) n b w m)
    let built:=∑t:Fin (2^(d+1)),(matrixPrice (lib[t.val]'t.isLt) n b+(d+2)^2+1)
    (lib,(scan_.work+scan_.calls+1)*(d+1+3)^3+a.2+built+1)

theorem setup_value (w n b m d : ℕ) : (setup w n b m d).1=seedMatrices w n b m d := by
  cases d with
  | zero=>rfl
  | succ d=>
    apply Vector.ext;intro i hi
    simp only [setup,noncube_value,seedMatrices,Vector.getElem_ofFn]

set_option maxHeartbeats 1200000 in
theorem setup_price (w n b m d : ℕ) : (setup w n b m d).2≤setupCap (2^d) d w n b m := by
  cases d with
  | zero=>simp [setup,setupCap,modulusCap]
  | succ d=>
    let g:=selected (d+1)
    let a:=noncubeJob g
    let lib:=Vector.ofFn (fun t:Fin (2^(d+1))=>blocks g a.1 (word (d+1) t) n b w m)
    let P:=matrixCap (d+1) w n b m+(d+2)^2+1
    have row (t : Fin (2^(d+1))) : matrixPrice lib[t.val] n b+(d+2)^2+1≤P := by
      simp only [lib,Vector.getElem_ofFn]
      exact Nat.add_le_add_right (Nat.add_le_add_right (one_matrix ..) _) 1
    have grid:=sum_le_sum (s:=univ) (fun i _=>row i)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at grid
    have mod_:=Nat.mul_le_mul_right ((d+1+3)^3) (Nat.add_le_add_right (modulus_price (d+1)) 1)
    have cubed:=noncube_price g
    change ((find (d+1)).work+(find (d+1)).calls+1)*(d+1+3)^3+a.2+
      (∑t:Fin (2^(d+1)),(matrixPrice (lib[t.val]'t.isLt) n b+(d+2)^2+1))+1≤_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add mod_ cubed) grid) 1

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.setup_value
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.setup_price
