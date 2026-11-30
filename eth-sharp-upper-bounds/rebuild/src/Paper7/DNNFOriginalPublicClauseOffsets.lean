import Paper7.DNNFOriginalPublicClauseList
import Paper7.DNNFOriginalPublicClauseTreeCount

/-! Sequential cursor arithmetic gives exactly the seven coordinates
used by the original local-table semantic theorem. The original total
bit length bounds every visited syntax position and bag count. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call LocalTables ClauseScan OrdinaryFile.Writer

theorem indexed_output (F : CNF V) (L a w B R p : ℕ) :
    outputRows L a w B R p (F.map List.length)=(List.finRange F.length).flatMap (fun i=>
      checkRow.rows (regs (p+((clauseWidths a F).take i.val).sum+2) (F.get i).length L a w B R)):=by
  induction F generalizing p with
  | nil=>rfl
  | cons c cs ih=>
    simp only [List.map_cons,outputRows,List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    simp only [clauseWidths,List.map_cons,Fin.val_zero,List.take_zero,List.sum_nil,Nat.add_zero,List.get_eq_getElem,List.getElem_cons_zero,
      Fin.val_succ,List.take_succ_cons,List.sum_cons,List.getElem_cons_succ]
    have rest:=ih (p+rowSize a c.length)
    simpa only [rowSize,clauseWidths,List.get_eq_getElem,Nat.add_assoc] using congrArg (fun xs=>checkRow.rows (regs (p+2) c.length L a w B R)++xs) rest

theorem original_rows (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    outputRows (inputLength s F) a w (paths s).length (2^w) (extent a s+1) (F.map List.length)=
      clauseRows s F w (List.finRange F.length):=by
  dsimp only
  rw [indexed_output]
  apply List.flatMap_congr
  intro i _
  simp only [current,originalRegs,originalRow,literalBase,Nat.zero_mul,Nat.add_zero]

theorem row_length (a n : ℕ) : ((Geometry.row n).map (Scan.part a)).sum=rowSize a n:=by
  simp [Geometry.row,Scan.part,rowSize];omega

theorem sequence_length (ns : List ℕ) (a : ℕ) : ((ns.flatMap Geometry.row).map (Scan.part a)).sum=bodyBytes a ns:=by
  induction ns with
  | nil=>rfl
  | cons n ns ih=>simp only [List.flatMap_cons,List.map_append,List.sum_append,row_length,ih];rfl

theorem original_length (s : Shape (Fin m)) (F : CNF (Fin m)) :
    inputLength s F=extent (addressWidth m) s+1+bodyBytes (addressWidth m) (F.map List.length)+1:=by
  let a:=addressWidth m
  have sized:=Raw.size_tags s F
  rw [Geometry.grammar,erased_tree,List.map_append,List.sum_append,Scan.tree_fee] at sized
  simp only [List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_append,List.sum_nil,Scan.part,sequence_length] at sized
  change ((sourceCodec (address m)).bits (s,F)).length=_
  omega

theorem bag_bound (s : Shape V) (a : ℕ) : (paths s).length≤extent a s:=by
  have e:=Scan.bags_fit s 0 a
  rw [entries_eq,List.length_map] at e
  exact e

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.original_rows
