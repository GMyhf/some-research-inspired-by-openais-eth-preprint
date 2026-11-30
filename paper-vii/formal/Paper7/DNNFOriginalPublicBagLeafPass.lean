import Paper7.DNNFOriginalPublicBagCharges

/-! The scanner's repeated word transitions and true terminating
delimiter run the full sorter for one raw leaf in the actual grammar. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call BagScan OrdinarySource

theorem names (pos base a w q x B : ℕ) (out : List RecordSource.Sym) (n : ℕ) (fit : a≤B) :
    Fold.Bounded generate (budget B) (bank pos base a w q x 1 out) (List.replicate n (.token (.word false)))
      (bank (pos+n*(a+1)) base a w (q+n) x 1 out) := by
  induction n generalizing pos q with
  | zero=>simpa using Fold.empty_pass generate (budget B) (bank pos base a w q x 1 out)
  | succ n ih=>
    have combined:=(name_bound pos base a w q x B out fit).append (ih (pos+(a+1)) (q+1))
    have pointer : pos+(a+1)+n*(a+1)=pos+(n+1)*(a+1):=by rw [Nat.succ_mul n];omega
    have count_ : q+1+n=q+(n+1):=by omega
    simpa only [List.singleton_append,List.replicate_succ,pointer,count_] using combined

theorem leaf (xs : List V) (pos base a w L B : ℕ) (out : List RecordSource.Sym)
    (limit : pos+extent a (.bag xs)≤L) (dataBefore : L≤base) (fits : next base a w≤B) (ha : a≤B) (hw : w≤B) :
    let es:=entries a pos (.bag xs)
    Fold.Bounded generate (budget B) (bank pos base a w 0 0 0 out) ((Geometry.tree (.bag xs)).map .token)
      (bank (pos+extent a (.bag xs)) (next base a w) a w 0 0 0 (out++Compare.file (allRows base a w es))) := by
  let n:=xs.length
  let x:=pos+3
  let last:=pos+2+n*(a+1)
  have bfit : base≤B:=(Nat.le_add_right _ _).trans fits
  have source : x+n*(a+1)≤L:=by dsimp [x,n];simp only [extent] at limit;omega
  have nq : n≤B:=by
    have h:=Nat.mul_le_mul_left n (show 1≤a+1 from by omega)
    simp only [Nat.mul_one] at h;omega
  have posfit : pos≤B:=by dsimp [x] at source;omega
  have endfit : last≤B:=by dsimp [last,x] at *;omega
  have openStep:=opened_bound pos base a w B out posfit
  have body:=names (pos+2) base a w 0 x B out n ha
  simp only [Nat.zero_add] at body
  have endStep:=closing last base a w n x B out (source.trans dataBefore) endfit ha hw nq fits
  have result:=(openStep.append body).append endStep
  have finalPos : last+1=pos+extent a (.bag xs):=by dsimp [last,n,extent];omega
  simp only [finalPos] at result
  simpa only [Geometry.tree,entries,allRows,List.append_nil,List.map_cons,List.map_append,List.map_replicate,List.map_nil,List.cons_append,List.nil_append] using result

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.leaf
