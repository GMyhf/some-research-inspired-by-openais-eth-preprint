import Paper7.DNNFOriginalPublicClauseDelimiters
import Paper7.DNNFOriginalPublicClauseWords

/-! Every clause header stores its measured first digit position.
The closing delimiter uses the number of literal records actually
read. Row printing follows the original clause order. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open OrdinarySource DefinitionalCNF WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call LocalTables

def rowSize (a n : ℕ):=n*(a+2)+2
def bodyBytes (a : ℕ) (ns : List ℕ):=(ns.map (rowSize a)).sum
def outputRows (L a w B R : ℕ) : ℕ→List ℕ→List Interpreter.Row
  | _,[]=>[]
  | p,n::ns=>checkRow.rows (regs (p+2) n L a w B R)++outputRows L a w B R (p+rowSize a n) ns

def idle (L a w B R p : ℕ):=point 0 0 L a w B R p 0

theorem one_clause (n L a w B R p N : ℕ) (os : List RecordSource.Sym)
    (extent_ : p+rowSize a n≤N) (hl : L≤N) (ha : a≤N) (hw : w≤N) (hb : B≤N) (hr : R≤N) (live : R≠0) :
    Fold.Bounded generate (allowance N) (bank (idle L a w B R p) os) ((Geometry.row n).map .token)
      (bank (idle L a w B R (p+rowSize a n)) (os++Compare.file (checkRow.rows (regs (p+2) n L a w B R)))):=by
  let mid:=point (p+2) 0 L a w B R (p+1) 0
  let last:=p+1+n*(a+2)
  let done_:=point (p+2) n L a w B R last 0
  have cost : p+(n*(a+2)+2)≤N:=extent_
  have start_ : p+2≤N:=by omega
  have count : n≤N:=by
    have small:=Nat.mul_le_mul_left n (show 1≤a+2 from by omega)
    rw [Nat.mul_one] at small;omega
  have header:=regular_one (idle L a w B R p) (.single true) (by decide) os N (by change p≤N;omega) ha
  have headState : applyOps (idle L a w B R p) (plain (.single true))=mid:=by simp [applyOps,idle,point,plain,Op.next,Key.read,Key.put,mid]
  rw [headState] at header
  have bodyState : scanned mid true n=done_:=by simp [scanned,mid,done_,last,point,stride]
  have body:=words mid true n os N (by rw [bodyState];change last≤N;dsimp [last];omega) ha
  rw [bodyState] at body
  have params:=bounded_parameters (pos:=last) (leaf:=0) start_ count hl ha hw hb hr
  have close:=clause_end done_ os N live (by change p+2≠0;omega) start_ count params
  change Fold.Bounded generate (allowance N) _ _ (bank (idle L a w B R (last+1))
    (os++Compare.file (checkRow.rows (regs (p+2) n L a w B R)))) at close
  have end_ : last+1=p+rowSize a n:=by dsimp [last,rowSize];omega
  rw [end_] at close
  simpa only [Geometry.row,List.map_cons,List.map_append,List.map_replicate,List.map_nil,List.singleton_append,List.append_assoc] using (header.append body).append close

theorem clause_list (ns : List ℕ) (L a w B R p N : ℕ) (os : List RecordSource.Sym)
    (capacity : p+bodyBytes a ns≤N) (hl : L≤N) (ha : a≤N) (hw : w≤N) (hb : B≤N) (hr : R≤N) (live : R≠0) :
    Fold.Bounded generate (allowance N) (bank (idle L a w B R p) os) ((ns.flatMap Geometry.row).map .token)
      (bank (idle L a w B R (p+bodyBytes a ns)) (os++Compare.file (outputRows L a w B R p ns))):=by
  induction ns generalizing p os with
  | nil=>simpa only [bodyBytes,List.map_nil,List.sum_nil,Nat.add_zero,outputRows,Compare.file,RecordSource.file,List.flatMap_nil,List.append_nil] using Fold.empty_pass generate (allowance N) (bank (idle L a w B R p) os)
  | cons n ns ih=>
    have size_ : bodyBytes a (n::ns)=rowSize a n+bodyBytes a ns:=rfl
    rw [size_] at capacity
    have head_:=one_clause n L a w B R p N os (by omega) hl ha hw hb hr live
    have tail:=ih (p+rowSize a n) (os++Compare.file (checkRow.rows (regs (p+2) n L a w B R))) (by omega)
    have joined:=head_.append tail
    simpa only [List.flatMap_cons,List.map_append,outputRows,Compare.add_file,List.append_assoc,size_,Nat.add_assoc] using joined

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.clause_list
