import Paper7.DNNFOriginalPublicClauseTreeCount
import Paper7.DNNFOriginalPublicRawBagFile

/-! The second permanent bank obtains the raw length and both declared
widths in the same measuring scan. It appends nothing and starts with
all heads at zero. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def measureKey : Raw.Input→Key | .digit=>.digits | .slot=>.width | .bit _=>.raw
def measure (x : Raw.Input):=outer (batch [.add (measureKey x) 1])
def countOne (q : Scalars) (x : Raw.Input):=(measureKey x).put q ((measureKey x).read q+1)
def tally : Scalars→List Raw.Input→Scalars | q,[]=>q | q,x::xs=>tally (countOne q x) xs

theorem tally_join (xs ys : List Raw.Input) (q : Scalars) : tally q (xs++ys)=tally (tally q xs) ys:=by
  induction xs generalizing q with | nil=>rfl | cons x xs ih=>exact ih _

theorem measure_pass (xs : List Raw.Input) (q : Scalars) (os : List RecordSource.Sym) :
    Fold.Pass measure (bank q os) xs (4*xs.length) (bank (tally q xs) os):=by
  induction xs generalizing q with
  | nil=>exact .nil _
  | cons x xs ih=>
    have first_ : Does (measure x) (bank q os) 3 (bank (countOne q x) os):=outer_exec (batch_run [.add (measureKey x) 1] q os)
    simpa only [List.length_cons,Nat.mul_succ,show 3+1+4*xs.length=4*xs.length+4 from by omega] using Fold.Pass.cons first_ (ih (countOne q x))

theorem count_digits (L a w n : ℕ) : tally (treePoint L a w 0 0) (List.replicate n .digit)=treePoint L (a+n) w 0 0:=by
  induction n generalizing a with
  | zero=>simp [tally]
  | succ n ih=>
    rw [List.replicate_succ]
    change tally (treePoint L (a+1) w 0 0) _=_
    simpa only [show a+1+n=a+(n+1) from by omega] using ih (a+1)

theorem count_slots (L a w n : ℕ) : tally (treePoint L a w 0 0) (List.replicate n .slot)=treePoint L a (w+n) 0 0:=by
  induction n generalizing w with
  | zero=>simp [tally]
  | succ n ih=>
    rw [List.replicate_succ]
    change tally (treePoint L a (w+1) 0 0) _=_
    simpa only [show w+1+n=w+(n+1) from by omega] using ih (w+1)

theorem count_bits (L a w : ℕ) (xs : List Bool) : tally (treePoint L a w 0 0) (xs.map .bit)=treePoint (L+xs.length) a w 0 0:=by
  induction xs generalizing L with
  | nil=>simp [tally]
  | cons x xs ih=>
    change tally (treePoint (L+1) a w 0 0) _=_
    simpa only [List.length_cons,show L+1+xs.length=L+(xs.length+1) from by omega] using ih (L+1)

theorem zero_state : bank (treePoint 0 0 0 0 0) []=Fold.Replay.zero RecordSource.Sym bankSize:=by
  have zero : vals (treePoint 0 0 0 0 0)=fun _=>0:=by funext i;fin_cases i <;> rfl
  unfold bank;rw [zero];exact all_zero 12 scratchSize []

theorem capture_local (a w : ℕ) (xs : List Bool) :
    Fold.Pass measure (Fold.Replay.zero RecordSource.Sym bankSize) (Raw.file a w xs) (4*(a+w+xs.length))
      (bank (treePoint xs.length a w 0 0) []):=by
  have main:=measure_pass (Raw.file a w xs) (treePoint 0 0 0 0 0) []
  rw [zero_state] at main
  simpa only [Raw.file,List.length_append,List.length_replicate,List.length_map,tally_join,count_digits,count_slots,count_bits,Nat.zero_add] using main

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.capture_local
