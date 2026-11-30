import Paper7.DNNFOriginalPublicBagLeafPass

/-! On the complete erased tree, the source head actually encounters
each leaf and emits exactly its full numerical address file. Source
and bank offsets advance independently. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call BagScan OrdinarySource

theorem after_plus (slot a w u v : ℕ) : after (after slot a w u) a w v=after slot a w (u+v):=by
  simp [after,Nat.add_mul,Nat.add_assoc]

theorem tree (s : Shape V) (pos base a w L B : ℕ) (out : List RecordSource.Sym)
    (orig : pos+extent a s≤L) (away : L≤base) (capacity : after base a w (entries a pos s).length≤B) (ha : a≤B) (hw : w≤B) :
    let es:=entries a pos s
    Fold.Bounded generate (budget B) (bank pos base a w 0 0 0 out) ((Geometry.tree s).map .token)
      (bank (pos+extent a s) (after base a w es.length) a w 0 0 0 (out++Compare.file (allRows base a w es))) := by
  induction s generalizing pos base out with
  | bag xs=>
    have last : after base a w (entries a pos (.bag xs)).length=next base a w:=by simp [entries,after,next]
    rw [last] at capacity
    simpa only [last] using leaf xs pos base a w L B out orig away capacity ha hw
  | attach l r lh rh=>
    let leftPos:=pos+2
    let rightPos:=leftPos+extent a l
    let ls:=entries a leftPos l
    let rs:=entries a rightPos r
    let nextBase:=after base a w ls.length
    let bytes:=out++Compare.file (allRows base a w ls)
    have es : entries a pos (.attach l r)=ls++rs:=rfl
    have maxCap : after nextBase a w rs.length≤B:=by
      change after (after base a w ls.length) a w rs.length≤B
      rw [after_plus]
      rw [es,List.length_append] at capacity;exact capacity
    have middle : nextBase≤B:=(Nat.le_add_right _ _).trans maxCap
    have raw1 : leftPos+extent a l≤L:=by dsimp [leftPos];simp only [extent] at orig;omega
    have raw2 : rightPos+extent a r≤L:=by dsimp [rightPos,leftPos];simp only [extent] at orig;omega
    have target1 : L≤nextBase:=away.trans (Nat.le_add_right _ _)
    have header:=plain (.pair false) .branch pos base a w B out ha
    have left_:=lh leftPos base out raw1 away middle
    have right_:=rh rightPos nextBase bytes raw2 target1 maxCap
    have composed:=(header.append left_).append right_
    have finalArea : after base a w (ls++rs).length=after nextBase a w rs.length:=by rw [List.length_append,←after_plus]
    have lastPos : rightPos+extent a r=pos+extent a (.attach l r):=by simp [rightPos,leftPos,extent,Nat.add_assoc]
    have outFile : bytes++Compare.file (allRows nextBase a w rs)=out++Compare.file (allRows base a w (ls++rs)):=by
      simp only [bytes,series_rows,Compare.add_file,List.append_assoc,nextBase]
    change Fold.Bounded _ _ _ _ (bank (rightPos+extent a r) (after nextBase a w rs.length) a w 0 0 0 (bytes++Compare.file (allRows nextBase a w rs))) at composed
    rw [lastPos,outFile,←finalArea] at composed
    simpa only [Geometry.tree,List.map_cons,List.map_append,List.singleton_append,List.cons_append,es] using composed

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.tree
