import Paper7.DNNFOriginalPublicClauseSafety
import Paper7.DNNFOriginalPublicOwnerIds

/-! Seven public scalar fields describe one original clause pass.
Every nested bag or assignment coordinate is obtained by an actual
counter loop. The original widths and row start determine all operand
addresses of the owner, signed truth, and local-table accumulator. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter ClauseScan BagScan

structure Params (d : ℕ) where
  start : Term d
  length : Term d
  raw : Term d
  digits : Term d
  width : Term d
  bags : Term d
  masks : Term d

def Params.up (p : Params d) : Params (d+1):=
  ⟨p.start.up,p.length.up,p.raw.up,p.digits.up,p.width.up,p.bags.up,p.masks.up⟩
def Params.bitmap (p : Params d):=bankAt p.raw p.digits p.width p.bags
def Params.bank (p : Params d) (ix : Term d):=bankAt p.raw p.digits p.width ix
def Params.first (p : Params d) (ix : Term d):=firstBag p.start p.length p.raw p.digits p.width ix
def Params.clause (p : Params d) (ix row : Term d):=clauseAt p.start p.length (p.bank ix) p.digits p.width p.bitmap p.masks row
def Params.tables (p : Params d):=p.bitmap.plus (p.width.times (p.masks.plus p.masks))
def Params.output (p : Params d) (ix row : Term d):=(p.tables.plus (ix.times p.masks)).plus row
def Params.scratch (p : Params d):=p.tables.plus (p.bags.times p.masks)

structure Loaded (p : Params d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length) : Prop where
  start : p.start.eval v=originalRow s F r.val 0
  length : p.length.eval v=(F.get r).length
  raw : p.raw.eval v=inputLength s F
  digits : p.digits.eval v=addressWidth m
  width : p.width.eval v=w
  bags : p.bags.eval v=(paths s).length
  masks : p.masks.eval v=2^w

theorem Loaded.nested {p : Params d} {v : Fin d→ℕ} {s : Shape (Fin m)} {F : CNF (Fin m)} {r : Fin F.length}
    (h : Loaded p v s F w r) (j : ℕ) : Loaded p.up (extend v j) s F w r:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [Params.up,Term.lifted] <;> first | exact h.start | exact h.length | exact h.raw | exact h.digits | exact h.width | exact h.bags | exact h.masks

def tableStart (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=basis s F w+w*(2^w+2^w)
def outAddr (s : Shape (Fin m)) (F : CNF (Fin m)) (w k row : ℕ):=tableStart s F w+k*2^w+row
def workAddr (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=tableStart s F w+(paths s).length*2^w

variable {p : Params d} {v : Fin d→ℕ} {s : Shape (Fin m)} {F : CNF (Fin m)} {r : Fin F.length}
theorem bitmap_value (h : Loaded p v s F w r) : p.bitmap.eval v=basis s F w:=by
  rw [Params.bitmap,bank_address,h.raw,h.digits,h.width,h.bags];rfl
theorem bank_value (h : Loaded p v s F w r) (k : Term d) : (p.bank k).eval v=bankPos s F w (k.eval v):=by
  rw [Params.bank,bank_address,h.raw,h.digits,h.width];rfl
theorem tables_value (h : Loaded p v s F w r) : p.tables.eval v=tableStart s F w:=by
  simp only [Params.tables,Term.plus,Term.eval,Bin.eval,Term.times_value,bitmap_value h,h.width,h.masks,tableStart]
theorem output_value (h : Loaded p v s F w r) (k row : Term d) : (p.output k row).eval v=outAddr s F w (k.eval v) (row.eval v):=by
  simp only [Params.output,Term.plus,Term.eval,Bin.eval,Term.times_value,tables_value h,h.masks,outAddr]
theorem scratch_value (h : Loaded p v s F w r) : p.scratch.eval v=workAddr s F w:=by
  simp only [Params.scratch,Term.plus,Term.eval,Bin.eval,Term.times_value,tables_value h,h.bags,h.masks,workAddr]

open scoped Classical
theorem owner_read (h : Loaded p v s F w r) (conn : s.asTree.connected) (proper : s.asTree.primal F)
    (fits : ∀i,(s.asTree.atBag i).card≤w) (k : Fin (paths s).length) (ix : Term d) (val : ix.eval v=k.val)
    (mem : ℤ→Bool) (keep : ∀i < basis s F w,mem i=prepared s F w i) :
    (p.first ix).value v mem=decide (vertex s k=s.asTree.locate (clauseVars (F.get r))):=by
  have safe:=original_owner_safe s F w r k p.start p.length p.raw p.digits p.width ix v h.start h.length h.raw h.digits h.width val
  have preserve:=Expr.congr_mem _ mem (prepared s F w) (basis s F w) safe keep
  change (p.first ix).value v mem=(p.first ix).value v (prepared s F w) at preserve
  rw [preserve];apply Bool.eq_iff_iff.mpr
  exact (owner_bits s F w r fits k p.start p.length p.raw p.digits p.width ix v h.start h.length h.raw h.digits h.width val).trans
    ((owner_equiv s F r conn proper k).trans (by simp))

theorem clause_read (h : Loaded p v s F w r) (k : Fin (paths s).length) (bag : List (Fin m)) (hit : bagAt s ((paths s).get k)=some bag)
    (row : Fin (2^w)) (ix rw_ : Term d) (idx : ix.eval v=k.val) (rv : rw_.eval v=row.val)
    (mem : ℤ→Bool) (ready : MaskTable.Ready (prepared s F w) mem (basis s F w) (2^w) w) :
    (p.clause ix rw_).value v mem=clauseValue (valuation (nameList bag) w row.val) (F.get r):=by
  exact original_value s F w (2^w) row.val r k bag hit mem ready (by have:=row.isLt;omega) _ _ _ _ _ _ _ _ v
    h.start h.length ((bank_value h ix).trans (congrArg (bankPos s F w) idx)) h.digits h.width (bitmap_value h) h.masks rv

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables.clause_read
