import Paper7.NormalBarrierSparseWalshCISigned
import Paper7.NormalBarrierSparseWalshCISetup

/-! Lower the integer index part of constructing the two-field GUV
matrix. The large exponent is produced by binary doubling at most
b*j times, and every subsequent split reads actual quotient/remainder
registers. The seed-field multiplier itself works on binary rows. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitWork
open QuadraticVerifier Condenser BinaryModulus QuotientRecovery.BinaryBasis Work
open scoped BigOperators

def divmod (x y : ℕ) := if y=0 then (0,x) else Register.divrem (Register.width x y) x y
theorem divmod_eq (x y : ℕ) : divmod x y=(x/y,x%y) := by
  by_cases z:y=0
  · simp [divmod,z]
  · rw [divmod,if_neg z,Register.divrem_read _ _ _ (Register.fits ..).2.2.1 (Register.fits ..).2.2.2 (Nat.pos_of_ne_zero z)]

def doubling : ℕ→ℕ→ℕ
  | 0,x=>x
  | j+1,x=>let a:=doubling j x; Register.add (Register.width a a) a a
theorem doubling_eq (j x : ℕ) : doubling j x=x*2^j := by
  induction j with
  | zero=>simp [doubling]
  | succ j ih=>simp only [doubling,Register.add_read _ _ _ (Register.fits ..).1,ih,pow_succ];ring

def binaryPower (g v : Row (d+1)) : ℕ→ℕ→Row (d+1)×ℕ
  | 0,_=>(oneWord _,0)
  | l+1,e=>
    let bits:=divmod e 2
    let r:=binaryPower g v l bits.1
    let sq:=multiply g r.1 r.1
    if bits.2=0 then (sq.1,r.2+1) else ((multiply g sq.1 v).1,r.2+2)

theorem power_eq (g v : Row (d+1)) (l e : ℕ) : binaryPower g v l e=powerBits g v l e := by
  induction l generalizing e with | zero=>rfl | succ l ih=>simp only [binaryPower,powerBits,divmod_eq,ih]

def entry_ (g a v : Row (d+1)) (n b m : ℕ) (i : Fin w) (j : Fin m) :=
  let e:=doubling (Register.mul (Register.width b j.val) b j.val) i.val
  let quo:=divmod e n
  let sz:=w+b*m+1
  let A:=binaryPower g a sz quo.1
  let V:=binaryPower g v sz quo.2
  ((multiply g A.1 V.1).1,A.2+V.2+1)

theorem entry_eq (g a v : Row (d+1)) (n b m : ℕ) (i : Fin w) (j : Fin m) : entry_ g a v n b m i j=columnWord g a v n b m i j := by
  simp only [entry_,columnWord,Register.mul_read _ _ _ (Register.fits ..).2.1,doubling_eq,pow_mul,power_eq,divmod_eq]

def matrix_ (g a v : Row (d+1)) (n b w m : ℕ) : Blocks w m (d+1) :=
  Vector.ofFn fun i=>Vector.ofFn fun j=>entry_ g a v n b m i j

theorem matrix_eq (g a v : Row (d+1)) (n b w m : ℕ) : matrix_ g a v n b w m=blocks g a v n b w m := by
  simp only [matrix_,blocks,entry_eq]

def compiler (w n b m : ℕ) : (d : ℕ)→Job (Vector (Blocks w m d) (2^d))
  | 0=>(seedMatrices w n b m 0,1)
  | d+1=>
    let scan_:=find (d+1)
    let g:=match scan_.hit with | none=>zeroWord (d+1) | some i=>word (d+1) i
    let a:=noncubeJob g
    let lib:=Vector.ofFn fun t=>matrix_ g a.1 (word (d+1) t) n b w m
    let built:=∑t:Fin (2^(d+1)),(matrixPrice (lib[t.val]'t.isLt) n b+(d+2)^2+1)
    (lib,(scan_.work+scan_.calls+1)*(d+1+3)^3+a.2+built+1)

theorem compiler_eq (w n b m d : ℕ) : compiler w n b m d=setup w n b m d := by
  cases d with
  | zero=>rfl
  | succ d=>cases eq:(find (d+1)).hit <;> simp only [compiler,setup,selected,matrix_eq,eq]

end Paper7.NormalBarrier.SparseWalshCI.BitWork
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.compiler_eq
