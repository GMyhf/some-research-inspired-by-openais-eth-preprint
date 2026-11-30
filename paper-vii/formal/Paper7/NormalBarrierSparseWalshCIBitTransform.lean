import Paper7.NormalBarrierSparseWalshCISigned
import Paper7.NormalBarrierSparseWalshCIButterflyWidth

/-! The acquisition bank uses physical signed add/subtract/multiply
and restoring division on both input taps and every butterfly. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitWork
open QuadraticVerifier QuotientRecovery FastWalsh Work Storage Condenser

def fork_ : Table ℤ n→Table ℤ n→(Table ℤ n×Table ℤ n)×ℕ
  | .leaf a,.leaf b=>((.leaf (Register.plus a b),.leaf (Register.difference_ a b)),5)
  | .node a b,.node c d=>
    let l:=fork_ a c
    let r:=fork_ b d
    ((.node l.1.1 r.1.1,.node l.1.2 r.1.2),l.2+r.2+3)

theorem fork_eq (a b : Table ℤ n) : fork_ a b=forkJob a b := by
  induction a with
  | leaf a=>cases b;simp only [fork_,forkJob,Register.plus_value,Register.diff_value]
  | node a b l r=>cases b_ : ‹Table ℤ _›;simp only [fork_,forkJob,l,r]

def fft_ : Table ℤ n→Job (Table ℤ n)
  | .leaf a=>(.leaf a,1)
  | .node lo hi=>
    let l:=fft_ lo
    let r:=fft_ hi
    let p:=fork_ l.1 r.1
    (.node p.1.1 p.1.2,l.2+r.2+p.2+3)

theorem fft_eq (a : Table ℤ n) : fft_ a=fftJob a := by
  induction a with | leaf _=>rfl | node a b l r=>simp only [fft_,fftJob,l,r,fork_eq]

def weight (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) (a : X b) : Job ℤ :=
  let x:=lookup (access S t none).1 a
  let y:=lookup (access S t f).1 a
  let delta:=match f with | none=>x.1 | some _=>Register.difference_ x.1 y.1
  (Register.product ((2:ℤ)^w) delta,x.2+y.2+w+4)

theorem weight_eq (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) (a : X b) :
    weight S t f a=weighted S t f a := by cases f <;> simp only [weight,Work.weighted,Register.diff_value,Register.prod_value]

def xform (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) :=
  let input:=build b (weight S t f)
  let r:=fft_ input.1
  (r.1,r.2+input.2+1)

theorem xform_eq (S : Store q w (Job (Table ℤ b))) (t : Fin q) (f : Option (Fin w)) :
    xform S t f=transformed S t f := by simp only [xform,transformed,fft_eq,funext (weight_eq S t f)]

def close (S : Store q w (Job (Table ℤ b))) := fill (xform S)
theorem close_eq (S : Store q w (Job (Table ℤ b))) : close S=finish S :=
  congrArg fill (funext (fun t=>funext (xform_eq S t)))

def storedBank (S : Store q w (Job (Table ℤ b))) : Bank q w b :=
  fun t f i=>
    let a:=lookup (access S t f).1 i
    (match f with | none=>Register.quotient a.1 (2^b) | some _=>Register.quotient a.1 (2*2^b),a.2+b+3)
theorem stored_eq (S : Store q w (Job (Table ℤ b))) : storedBank S=sourceBank S := by
  funext t f i;cases f <;> simp (disch:=positivity) [storedBank,sourceBank,Register.quotient_value]

end Paper7.NormalBarrier.SparseWalshCI.BitWork
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.stored_eq
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.fft_eq
