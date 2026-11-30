import Paper7.DNNFOriginalPublicClauseDispatch

/-! The physical source position advances by all variable digits and,
for literals, the polarity bit. The literal count grows once per word,
including repetitions. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def stride (a : ℕ) (literal : Bool):=a+(if literal then 2 else 1)
def scanned (q : Scalars) (literal : Bool) (n : ℕ):={q with
  pos:=q.pos+n*stride q.digits literal, length:=q.length+(if literal then n else 0)}

theorem scanned_zero (q : Scalars) (b : Bool) : scanned q b 0=q:=by cases b <;> simp [scanned]
theorem scanned_one (q : Scalars) (b : Bool) : applyOps q (plain (.word b))=scanned q b 1:=by
  cases b <;> simp [applyOps,plain,Op.next,Key.read,Key.put,scanned,stride,Nat.add_assoc]
theorem scanned_succ (q : Scalars) (b : Bool) (n : ℕ) : scanned (scanned q b 1) b n=scanned q b (n+1):=by
  cases b <;> simp [scanned,Nat.succ_mul] <;> omega

theorem words (q : Scalars) (b : Bool) (n : ℕ) (os : List RecordSource.Sym) (N : ℕ)
    (fits : (scanned q b n).pos≤N) (digits : q.digits≤N) :
    Fold.Bounded generate (allowance N) (bank q os) (List.replicate n (.token (.word b))) (bank (scanned q b n) os):=by
  induction n generalizing q with
  | zero=>rw [scanned_zero];exact Fold.empty_pass ..
  | succ n ih=>
    have bound : q.pos≤N:=(Nat.le_add_right ..).trans fits
    have first_:=regular_one q (.word b) (by intro h;cases h) os N bound digits
    rw [scanned_one] at first_
    have rest:=ih (scanned q b 1) (by rw [scanned_succ];exact fits) digits
    rw [←scanned_succ]
    exact first_.append rest

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.words
