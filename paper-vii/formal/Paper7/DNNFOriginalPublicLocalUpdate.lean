import Paper7.DNNFOriginalPublicLocalBounds
import Paper7.DNNFOriginalPublicLocalGrid

/-! One local update retains the old accumulator for an unowned
clause, and conjoins the original signed clause value at its owner. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter ClauseScan BagScan
open scoped Classical

def accept (p : Params d) (k row : Term d):=Formula.binary (fun owner ok=>!owner || ok) (p.first k) (p.clause k row)
def update (p : Params d) (k row : Term d):=Formula.binary (· && ·) (.bit (p.output k row)) (accept p k row)
def condition (p : Params d):=update p.up.up (bagId d) (rowId d)

theorem accept_safe {s : Shape (Fin m)} {F : CNF (Fin m)} {r : Fin F.length}
    {p : Params d} {v : Fin d→ℕ} (h : Loaded p v s F w r) (k : Fin (paths s).length) (row : Fin (2^w))
    (ix rw_ : Term d) (kv : ix.eval v=k.val) (rv : rw_.eval v=row.val) :
    (accept p ix rw_).safe v (tableStart s F w):=by
  exact ⟨safe_flag h k ix kv,original_clause_safe h k row ix rw_ kv rv⟩

theorem step_checks {s : Shape (Fin m)} {F : CNF (Fin m)} {r : Fin F.length}
    {p : Params d} {v : Fin d→ℕ} (h : Loaded p v s F w r) (k row : ℕ)
    (hk : k < p.bags.eval v) (hr : row < p.masks.eval v) :
    LocalAt (cell p (condition p) v k row) (p.tables.eval v) ∧
      (condition p).safe (pair v k row) (p.scratch.eval v):=by
  let bag : Fin (paths s).length:=⟨k,h.bags ▸ hk⟩
  let ix : Fin (2^w):=⟨row,h.masks ▸ hr⟩
  let Q:=accept p.up.up (bagId d) (rowId d)
  have stable : Q.safe (pair v k row) (p.tables.eval v):=by
    rw [tables_value h]
    exact accept_safe ((h.nested k).nested row) bag ix _ _ (bag_coord ..) (row_coord ..)
  have place:=cell_address p (condition p) v k row hk hr
  constructor
  · intro m n same own
    change (condition p).value (pair v k row) m=(condition p).value (pair v k row) n
    have eq_:=Expr.congr_mem _ m n (p.tables.eval v) stable same
    change Q.value (pair v k row) m=Q.value (pair v k row) n at eq_
    simp only [condition,update,Formula.binary_value,UniformTableau.bit_value,eval_output]
    exact congrArg₂ (· && ·) own eq_
  · rw [condition,update,UniformTableau.bin_safe,UniformTableau.bit_safe,eval_output]
    exact ⟨place.2,Expr.increase _ (Nat.le_add_right ..) stable⟩

theorem accept_value {s : Shape (Fin m)} {F : CNF (Fin m)} {r : Fin F.length}
    {p : Params d} {v : Fin d→ℕ} (h : Loaded p v s F w r) (conn : s.asTree.connected) (primal : s.asTree.primal F)
    (fits : ∀i,(s.asTree.atBag i).card≤w) (k : Fin (paths s).length) (row : Fin (2^w))
    (bag : List (Fin m)) (hit : bagAt s ((paths s).get k)=some bag) (old : ℤ→Bool)
    (ready : MaskTable.Ready (prepared s F w) old (basis s F w) (2^w) w) :
    (condition p).value (pair v k.val row.val) old=(old (outAddr s F w k.val row.val) &&
      (!decide (vertex s k=s.asTree.locate (clauseVars (F.get r))) || clauseValue (valuation (nameList bag) w row.val) (F.get r))):=by
  have nest : Loaded p.up.up (pair v k.val row.val) s F w r:=(h.nested k.val).nested row.val
  rw [condition,update,Formula.binary_value,UniformTableau.bit_value,accept,Formula.binary_value,
    output_value nest,bag_coord,row_coord,
    owner_read nest conn primal fits k _ (bag_coord ..) old ready.1,
    clause_read nest k bag hit row _ _ (bag_coord ..) (row_coord ..) old ready]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables.accept_value
