import Paper7.NormalBarrierQuotientFoldFiles

/-! Reversal of an actual self-delimiting list uses a fold that prepends
one whole record at each step. No pointer to a late record is supplied. -/
namespace Paper7.NormalBarrier.QuotientRecovery.FoldFiles
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem append_ (xs ys : List Word) : frames (xs++ys)=frames xs++frames ys := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.cons_append,frames,ih,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]
theorem reverse_length (xs : List Word) : (frames xs.reverse).length=(frames xs).length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.reverse_cons,append_,List.length_append,frames,NativeDfsLeaf.Product.pair_size,ih,List.length_nil];omega

def flipped (xs : List Word) (j : ℕ) := frames (xs.take j).reverse
theorem reverse_file : Computes frames (fun xs=>frames xs.reverse) := by
  have perform : Computes (ask id flipped) (got id flipped) := (copy (ask id flipped)).computes.congr (by
    intro p;change Files.pair (p.1[p.2.val]) (frames (p.1.take p.2.val).reverse)=frames (p.1.take (p.2.val+1)).reverse
    rw [List.take_succ_eq_append_getElem (show p.2.val<p.1.length from p.2.isLt),List.reverse_append];rfl)
  have folded := polynomial id flipped perform 1 1 (by
    intro xs j _
    change (frames (xs.take j).reverse).length≤1*((Files.pair (frames xs) _).length+1)^1
    rw [reverse_length,NativeDfsLeaf.Product.pair_size,pow_one,one_mul]
    have equality := congrArg List.length (append_ (xs.take j) (xs.drop j))
    simp only [List.take_append_drop,List.length_append] at equality;omega)
  have begin : Computes frames (base id flipped) := ((copy frames).both (constant frames [])).computes.congr (by
    intro xs;simp [base,flipped,frames])
  exact (begin.then_ folded).congr (by intro xs;simp [flipped])

end Paper7.NormalBarrier.QuotientRecovery.FoldFiles
#print axioms Paper7.NormalBarrier.QuotientRecovery.FoldFiles.reverse_file

