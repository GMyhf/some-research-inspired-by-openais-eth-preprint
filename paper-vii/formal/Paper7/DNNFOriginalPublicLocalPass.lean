import Paper7.DNNFOriginalPublicLocalExecution
import Paper7.DNNFOriginalPublicLocalUpdate

/-! The same two programs are used for every file and every clause.
Only seven scalar registers vary at runtime. The mask/seed program
also applies to an empty formula with zero clauses. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter ClauseScan BagScan
open scoped Classical

def fields : Params 7:=⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6⟩
def regs (st n L a w B R : ℕ) : Fin 7→ℕ:=![st,n,L,a,w,B,R]
def originalRegs (s : Shape (Fin m)) (F : CNF (Fin m)) (w st n : ℕ):=
  regs st n (inputLength s F) (addressWidth m) w (paths s).length (2^w)
def current (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length):=
  originalRegs s F w (originalRow s F r.val 0) (F.get r).length

theorem loaded_original (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length) :
    Loaded fields (current s F w r) s F w r:=⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def warmup : Family 7:=.seq ((MaskTable.table fields.bitmap fields.masks fields.width).compile fields.scratch)
  ((grid fields (.fixed true)).compile fields.scratch)
def checkRow : Family 7:=(grid fields (condition fields)).compile fields.scratch

def preparedLocal (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :=rows 0 (prepared s F w) (warmup.rows (originalRegs s F w 0 0))
def readyLocal (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (mem : ℤ→Bool):=
  MaskTable.Ready (prepared s F w) mem (basis s F w) (2^w) w

theorem preserved {s : Shape (Fin m)} {F : CNF (Fin m)} {w : ℕ} {old new_ : ℤ→Bool}
    (h : agree (tableStart s F w) new_ old) (src : readyLocal s F w old) : readyLocal s F w new_:=by
  constructor
  · intro i hi;exact (h _ (hi.trans_le (Nat.le_add_right ..))).trans (src.1 i hi)
  · intro j hj r hr;exact (h _ (mask_below _ _ _ j r hj hr)).trans (src.2 j hj r hr)

theorem sources (s : Shape (Fin m)) (F : CNF (Fin m)) (w st n : ℕ) :
    let v:=originalRegs s F w st n
    fields.bitmap.eval v=basis s F w ∧ fields.tables.eval v=tableStart s F w ∧
    fields.scratch.eval v=workAddr s F w:=by
  let v:=originalRegs s F w st n
  have b : fields.bitmap.eval v=basis s F w:=by rw [Params.bitmap,bank_address];rfl
  have t : fields.tables.eval v=tableStart s F w:=by
    simp only [Params.tables,Term.plus,Term.eval,Bin.eval,Term.times_value,b];rfl
  refine ⟨b,t,?_⟩
  change fields.scratch.eval v=workAddr s F w
  simp only [Params.scratch,Term.plus,Term.eval,Bin.eval,Term.times_value,t];rfl

theorem prepared_values (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    readyLocal s F w (preparedLocal s F w) ∧ ∀k : Fin (paths s).length,∀r : Fin (2^w),
      preparedLocal s F w (outAddr s F w k.val r.val)=true:=by
  let v:=originalRegs s F w 0 0
  have loc:=sources s F w 0 0
  let ms:=((MaskTable.table fields.bitmap fields.masks fields.width).compile fields.scratch).rows v
  let mem:=rows 0 (prepared s F w) ms
  have ready : readyLocal s F w mem:=by
    have mask:=MaskTable.initial_masks fields.bitmap fields.masks fields.width fields.scratch v (prepared s F w)
    have room : fields.bitmap.eval v+fields.width.eval v*(fields.masks.eval v+fields.masks.eval v) ≤ fields.scratch.eval v:=by
      rw [loc.1,loc.2.2];exact Nat.le_add_right ..
    have q:=mask room
    have bb : fields.bitmap.eval v=basis s F w:=loc.1
    rw [bb] at q;exact q
  have grid_:=initial_values fields v mem
  have actual : preparedLocal s F w=rows 0 mem (initialRows fields v):=by
    change rows 0 (prepared s F w) (ms++initialRows fields v)=_;rw [Flat.rows_append]
  rw [actual]
  refine ⟨preserved (loc.2.1 ▸ grid_.2) ready,?_⟩
  intro k r
  have init:=grid_.1 k.val k.isLt r.val r.isLt
  rw [loc.2.1] at init
  exact init

def vertexDec : (t : Tree V)→DecidableEq t.Vertex
  | .single _=>inferInstanceAs (DecidableEq Unit)
  | .attach l r=>
    letI : DecidableEq l.Vertex:=vertexDec l
    letI : DecidableEq r.Vertex:=vertexDec r
    inferInstanceAs (DecidableEq (Sum l.Vertex r.Vertex))

def requirement (s : Shape (Fin m)) (k : Fin (paths s).length) (vs : Fin m→Bool) (c : Clause (Fin m)) : Bool:=by
  letI : DecidableEq s.asTree.Vertex:=vertexDec s.asTree
  exact !decide (vertex s k=s.asTree.locate (clauseVars c)) || clauseValue vs c

theorem clause_pass (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (r : Fin F.length)
    (conn : s.asTree.connected) (primal : s.asTree.primal F) (fits : ∀i,(s.asTree.atBag i).card≤w)
    (old : ℤ→Bool) (ready : readyLocal s F w old) :
    let new_:=rows 0 old (checkRow.rows (current s F w r))
    readyLocal s F w new_ ∧ ∀k : Fin (paths s).length,∀row : Fin (2^w),∀bag,bagAt s ((paths s).get k)=some bag →
      new_ (outAddr s F w k.val row.val)=(old (outAddr s F w k.val row.val) &&
        requirement s k (valuation (nameList bag) w row.val) (F.get r)):=by
  let v:=current s F w r
  have h:=loaded_original s F w r
  have actual:=grid_execution fields v old (condition fields) (fun k hk j hj=>(step_checks h k j hk hj).1)
    (fun k hk j hj=>(step_checks h k j hk hj).2)
  have tab:=tables_value h
  refine ⟨preserved (tab ▸ actual.2) ready,?_⟩
  intro k j bag hit
  have val:=actual.1 k.val k.isLt j.val j.isLt
  rw [tab] at val
  apply val.trans
  rw [accept_value h conn primal fits k j bag hit old ready]
  unfold requirement
  let Q:=vertex s k=s.asTree.locate (clauseVars (F.get r))
  have same (x y : Decidable Q) : @decide Q x=@decide Q y:=congrArg (fun t : Decidable Q=>@decide Q t) (Subsingleton.elim x y)
  exact congrArg (fun b=>old (outAddr s F w k.val j.val) && (!b || clauseValue (valuation (nameList bag) w j.val) (F.get r))) (same _ _)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables.clause_pass
