import Paper7.DNNFOriginalPublicClauseDelimiters
import Paper7.DNNFOriginalPublicClauseWords

/-! The tree part of one original scan counts its actual bag occurrences
and advances precisely to the bit offset following the last node. No
tree-size, bag-count or vector-of-lengths inputs are required. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open OrdinarySource DefinitionalCNF WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def treePoint (L a w B pos : ℕ):=point 0 0 L a w B 0 pos 0

theorem leaf_pass (n L a w B pos N : ℕ) (os : List RecordSource.Sym) (capacity : pos+(3+n*(a+1))≤N) (digits : a≤N) :
    Fold.Bounded generate (allowance N) (bank (treePoint L a w B pos) os)
      ((Geometry.Token.pair true::(List.replicate n (.word false)++[.single false])).map .token)
      (bank (treePoint L a w (B+1) (pos+(3+n*(a+1)))) os):=by
  let live:=point 0 0 L a w (B+1) 0 (pos+2) 1
  let last:=pos+2+n*(a+1)
  let ready:=point 0 0 L a w (B+1) 0 last 1
  have first_:=regular_one (treePoint L a w B pos) (.pair true) (by decide) os N (by change pos≤N;omega) digits
  change Fold.Bounded generate (allowance N) _ [.token (.pair true)] (bank live os) at first_
  have target : scanned live false n=ready:=by simp [scanned,live,ready,last,point,stride]
  have read_:=words live false n os N (by rw [target];change last≤N;dsimp [last];omega) digits
  rw [target] at read_
  have bound:=room N
  have end_:=Fold.single_pass (closed_bag ready os rfl (by change (1:ℕ)≠0;decide)) (K:=allowance N) (by change 1+(1+(3+(2+1)))+1≤_;omega)
  change Fold.Bounded generate (allowance N) _ _ (bank (treePoint L a w (B+1) (last+1)) os) at end_
  have eq : last+1=pos+(3+n*(a+1)):=by dsimp [last];omega
  rw [eq] at end_
  simpa only [List.map_cons,List.map_append,List.map_replicate,List.map_nil,List.singleton_append,List.append_assoc] using (first_.append read_).append end_

theorem count_tree (s : Shape V) (L a w B pos N : ℕ) (os : List RecordSource.Sym)
    (capacity : pos+extent a s≤N) (digits : a≤N) :
    Fold.Bounded generate (allowance N) (bank (treePoint L a w B pos) os) ((Geometry.tree s).map .token)
      (bank (treePoint L a w (B+(paths s).length) (pos+extent a s)) os):=by
  induction s generalizing B pos with
  | bag names=>exact leaf_pass names.length L a w B pos N os capacity digits
  | attach l r hl hr=>
    have first_:=regular_one (treePoint L a w B pos) (.pair false) (by decide) os N (by change pos≤N;exact (Nat.le_add_right ..).trans capacity) digits
    change Fold.Bounded generate (allowance N) _ [.token (.pair false)] (bank (treePoint L a w B (pos+2)) os) at first_
    have bound : pos+(2+extent a l+extent a r)≤N:=capacity
    have left_:=hl B (pos+2) (by omega)
    have right_:=hr (B+(paths l).length) (pos+2+extent a l) (by omega)
    have all_:=(first_.append left_).append right_
    have p : pos+2+extent a l+extent a r=pos+extent a (.attach l r):=by change _=pos+(2+extent a l+extent a r);omega
    have b : B+(paths l).length+(paths r).length=B+(paths (.attach l r)).length:=by simp [paths,Nat.add_assoc]
    rw [p,b] at all_
    simpa only [Geometry.tree,List.map_cons,List.map_append,List.singleton_append,List.cons_append] using all_

theorem erased_tree (s : Shape V):Geometry.tree (erased s)=Geometry.tree s:=by
  induction s with
  | bag b=>simp [erased,renameShape,Geometry.tree]
  | attach l r hl hr=>change .pair false::(Geometry.tree (erased l)++Geometry.tree (erased r))=_;rw [hl,hr];rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.count_tree
