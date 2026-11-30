import Paper7.DNNFOriginalPublicLocalPass

/-! All source clauses are visited in their physical order. After
the whole row stream each table cell records the conjunction precisely
over the clauses routed to its original bag, with no chosen owners. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
open OrdinarySource DefinitionalCNF WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter ClauseScan BagScan

def clauseRows (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (rs : List (Fin F.length)):=
  rs.flatMap (fun r=>checkRow.rows (current s F w r))
def tableRows (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=
  warmup.rows (originalRegs s F w 0 0)++clauseRows s F w (List.finRange F.length)
def complete (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=rows 0 (prepared s F w) (tableRows s F w)

theorem fold_pass (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (rs : List (Fin F.length))
    (conn : s.asTree.connected) (primal : s.asTree.primal F) (fits : ∀i,(s.asTree.atBag i).card≤w)
    (old : ℤ→Bool) (initial : readyLocal s F w old) :
    let new_:=rows 0 old (clauseRows s F w rs)
    readyLocal s F w new_ ∧ ∀k : Fin (paths s).length,∀row : Fin (2^w),∀bag,bagAt s ((paths s).get k)=some bag →
      new_ (outAddr s F w k.val row.val)=(old (outAddr s F w k.val row.val) &&
        rs.all (fun r=>requirement s k (valuation (nameList bag) w row.val) (F.get r))):=by
  induction rs generalizing old with
  | nil=>exact ⟨initial,by intros;simp [clauseRows,rows]⟩
  | cons r rs ih=>
    have first_:=clause_pass s F w r conn primal fits old initial
    have tail:=ih _ first_.1
    simp only [clauseRows,List.flatMap_cons,Flat.rows_append,List.all_cons]
    refine ⟨tail.1,?_⟩
    intro k row bag hit
    apply (tail.2 k row bag hit).trans
    rw [first_.2 k row bag hit,Bool.and_assoc]

theorem local_values (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (conn : s.asTree.connected) (primal : s.asTree.primal F) (fits : ∀i,(s.asTree.atBag i).card≤w) :
    readyLocal s F w (complete s F w) ∧ ∀k : Fin (paths s).length,∀row : Fin (2^w),∀bag,bagAt s ((paths s).get k)=some bag →
      complete s F w (outAddr s F w k.val row.val)=F.all (requirement s k (valuation (nameList bag) w row.val)):=by
  have init:=prepared_values s F w
  have total:=fold_pass s F w (List.finRange F.length) conn primal fits (preparedLocal s F w) init.1
  have actual : complete s F w=rows 0 (preparedLocal s F w) (clauseRows s F w (List.finRange F.length)):=by
    unfold complete tableRows;rw [Flat.rows_append];rfl
  rw [actual]
  refine ⟨total.1,?_⟩
  intro k row bag hit
  rw [total.2 k row bag hit,init.2,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro every c hc;obtain ⟨i,rfl⟩:=List.mem_iff_get.mp hc;exact every i
  · intro every i;exact every _ (List.get_mem ..)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables.local_values
