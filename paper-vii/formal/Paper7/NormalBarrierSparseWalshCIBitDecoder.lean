import Paper7.NormalBarrierSparseWalshCIBitSparse
import Paper7.NormalBarrierSparseWalshCIWorkIterate

/-! Actual signed accumulation and comparison of candidate scores.
A seed is evaluated once before its score is compared with the
cached winner of the suffix. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitWork
open QuadraticVerifier Trie Storage Decoding Work

def sum_ {I : Type*} (f : I→Job ℤ) : List I→Job ℤ
  | []=>(0,1)
  | i::xs=>let a:=f i;let b:=sum_ f xs;(Register.plus a.1 b.1,a.2+b.2+2)

theorem sum_eq {I : Type*} (f : I→Job ℤ) (xs : List I) : sum_ f xs=sumJobs f xs := by
  induction xs with | nil=>rfl | cons i xs ih=>simp only [sum_,sumJobs,ih,Register.plus_value]

def score_ (A : Bank q w b) : Job ℤ :=
  let row:=fun t=>sum_ (fun j=>let v:=A t none j;(Register.abs_ v.1,v.2+1)) (addresses b)
  let x:=sum_ row (seeds q)
  (x.1,x.2+(b+2)*2^b+q+1)
theorem score_eq (A : Bank q w b) : score_ A=scoreJob A := by simp only [score_,scoreJob,sum_eq,Register.abs_value]

def best_ {I : Type*} (ev : I→Job ℤ) (z : I) : List I→Job (I×ℤ)
  | []=>let a:=ev z;((z,a.1),a.2+1)
  | t::xs=>
    let tail_:=best_ ev z xs
    let a:=ev t
    (if Register.atMost a.1 tail_.1.2 then (t,a.1) else tail_.1,tail_.2+a.2+1)
theorem best_eq {I : Type*} (ev : I→Job ℤ) (z : I) (xs : List I) : best_ ev z xs=best ev z xs := by
  induction xs with | nil=>rfl | cons i xs ih=>simp only [best_,best,ih,Register.at_most,decide_eq_true_eq]

def trial_ (h : Fin q→X w→Job (X b)) (A R : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w) :=
  let c:=candidate_ h R t k J m
  let p:=tables h c.1
  let s:=score_ (residual_ A p)
  (s.1,c.2+total p+s.2+1)
theorem trial_eq (h : Fin q→X w→Job (X b)) (A R : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w) :
    trial_ h A R t k J m=trial h A R t k J m := by simp only [trial_,trial,candidate_eq,tables_eq,score_eq,residual_eq]

def round_ (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) (m : Trie.Tree w) :=
  let prev:=tables h m
  let R:=residual_ A prev
  let win:=best_ (fun t=>trial_ h A R t k (J+b+3) m) base (seeds q)
  let chosen:=candidate_ h R win.1.1 k (J+b+3) m
  let trim:=prune_ chosen.1 k
  (trim.1,total prev+win.2+chosen.2+trim.2+q+1)
theorem round_eq (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) (m : Trie.Tree w) :
    round_ h A k J base m=roundJob h A k J base m := by
  simp only [round_,roundJob,tables_eq,residual_eq,best_eq,trial_eq,candidate_eq,prune_eq]

def iterate_ (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) : ℕ→Job (Trie.Tree w)
  | 0=>(.empty,1)
  | j+1=>
    let c:=iterate_ h A k J base j
    let next:=round_ h A k J base c.1
    (next.1,c.2+next.2+1)
theorem iterate_eq (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) (n : ℕ) :
    iterate_ h A k J base n=iterations h A k J base n := by
  induction n with | zero=>rfl | succ n ih=>simp only [iterate_,iterations,ih,round_eq]

end Paper7.NormalBarrier.SparseWalshCI.BitWork
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.iterate_eq
