import Paper7.NormalBarrierBinaryPathDigits
import Paper7.NormalBarrierBinaryModulusTapeTrace
import Paper7.NormalBarrierTracePhysicalTrialFile

/-! On valid columns this is ordinary polynomial multiplication modulo
the monic polynomial. An input beyond the last power starts with a
zero vector. Reading beyond the last output coordinate returns zero. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Rows
open QuadraticVerifier RankReduction.Tape QuotientRecovery.BinaryBasis BinaryModulus
open NativeDfsControl.Files
open scoped BigOperators Classical

def oneAt (d i:ℕ):Row (d+1):=packed (fun j=>if j.val=i then 1 else 0)
def next (g r:Row (d+1)) (a:Bool×Row (d+1)):Row (d+1):=if a.1 then (multiply g r a.2).1 else r
def factor (g:Row (d+1)) (a:Bool×Row (d+1)):AdjoinRoot (divisor g):=if a.1 then decode g a.2 else 1
def advance (g:Row (d+1)) (ls:List (Bool×Row (d+1))) (i:ℕ):Row (d+1):=
  ls.foldl (next g) (oneAt d i)

theorem decode_next (g r:Row (d+1)) (a:Bool×Row (d+1)):
    decode g (next g r a)=decode g r*factor g a:=by
  rcases a with ⟨b,a⟩;cases b <;>simp [next,factor,(multiply_exact ..).1]

theorem decode_fold (g r:Row (d+1)) (ls:List (Bool×Row (d+1))):
    decode g (ls.foldl (next g) r)=decode g r*(ls.map (factor g)).prod:=by
  induction ls generalizing r with
  | nil=>simp
  | cons h t ih=>rw [List.foldl_cons,List.map_cons,List.prod_cons,ih,decode_next,mul_assoc]

theorem decode_basis (g:Row (d+1)) (j:Fin (d+1)):decode g (oneAt d j.val)=AdjoinRoot.root (divisor g)^j.val:=by
  change AdjoinRoot.mk _ (∑i:Fin (d+1),Polynomial.monomial i.val (entry (oneAt d j.val) i))=_
  rw [Finset.sum_eq_single j]
  · simp [oneAt,entry_packed,Polynomial.monomial_one_right_eq_X_pow]
  · intro i _ ne
    have h:i.val≠j.val:=fun eq=>ne (Fin.ext eq)
    simp [oneAt,entry_packed,h]
  · simp

theorem decode_miss (g:Row (d+1)) (i:ℕ) (bound : d + 1 ≤ i):decode g (oneAt d i)=0:=by
  have z:oneAt d i=zeroWord (d+1):=by
    apply congrArg packed;funext j
    have h:j.val≠i:=by have:=j.isLt;omega
    simp [h]
  rw [z];simp [decode,zero_word]

def column (r:Row (d+1)) (i:ℕ):Bool:=(RawTape.bits r)[i]?.getD false
theorem read_real (r:Row (d+1)) (j:Fin (d+1)):column r j.val=bit (entry r j):=by
  simp only [column,RawTape.bits,List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some]
theorem read_miss (r:Row (d+1)) (j:ℕ) (out:d+1≤j):column r j=false:=by
  rw [column,List.getElem?_eq_none (by rw [RawTape.bits_length];exact out)];rfl

structure Query where
  d:ℕ
  g:Row (d+1)
  factors:List (Bool×Row (d+1))
  i:ℕ
  j:ℕ
def Query.value (q:Query):=column (advance q.g q.factors q.i) q.j
def Query.atom {d:ℕ} (x:Bool×Row (d+1)):Word:=pair [x.1] (RawTape.bits x.2)
def Query.entries (q:Query):=q.factors.map Query.atom
end Paper7.NormalBarrier.BinaryPath.Rows
#print axioms Paper7.NormalBarrier.BinaryPath.Rows.decode_fold
#print axioms Paper7.NormalBarrier.BinaryPath.Rows.decode_basis
