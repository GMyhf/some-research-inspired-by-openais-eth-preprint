import Paper7.DNNFOriginalPublicLocalFields
import Paper7.WordMultiTapeFormulaIndependent

/-! Both loops of the bag-by-assignment table are in a fixed finite
program. Every destination occurs once in increasing cell order. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
open WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter

def bagId (d : ℕ) : Term (d+2):=(Term.var (Fin.last d)).up
def rowId (d : ℕ) : Term (d+2):=.var (Fin.last (d+1))
def pair (v : Fin d→ℕ) (k r : ℕ):=extend (extend v k) r
def grid (p : Params d) (f : Formula (d+2)) : Schema d:=.each p.bags (.each p.masks.up
  (.set (p.up.up.output (bagId d) (rowId d)) f))
def cell (p : Params d) (f : Formula (d+2)) (v : Fin d→ℕ) (k r : ℕ) : Assignment:=
  ⟨p.tables.eval v+k*p.masks.eval v+r,f.tree (pair v k r)⟩

theorem bag_coord (v : Fin d→ℕ) (k r : ℕ) : (bagId d).eval (pair v k r)=k:=by
  simp only [bagId,pair,Term.lifted,Term.eval,extend,Fin.lastCases_last]
theorem row_coord (v : Fin d→ℕ) (k r : ℕ) : (rowId d).eval (pair v k r)=r:=by
  simp only [rowId,pair,Term.eval,extend,Fin.lastCases_last]
theorem tables_up (p : Params d) (v : Fin d→ℕ) (k : ℕ) : p.up.tables.eval (extend v k)=p.tables.eval v:=by
  simp only [Params.tables,Params.bitmap,ClauseScan.bank_address,Params.up,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted]
theorem eval_output (p : Params d) (v : Fin d→ℕ) (k r : ℕ) :
    (p.up.up.output (bagId d) (rowId d)).eval (pair v k r)=p.tables.eval v+k*p.masks.eval v+r:=by
  simp only [Params.output,Term.plus,Term.eval,Bin.eval,Term.times_value,bag_coord,row_coord]
  simp only [pair,tables_up]
  simp only [Params.up,Term.lifted]

theorem grid_tasks (p : Params d) (f : Formula (d+2)) (v : Fin d→ℕ) :
    (grid p f).tasks v=(List.range (p.bags.eval v)).flatMap (fun k=>(List.range (p.masks.eval v)).map (fun r=>cell p f v k r)):=by
  simp only [grid,Schema.tasks,Term.lifted,UniformTableau.single_map]
  congr 1;funext k;congr 1;funext r
  exact congrArg (fun dst=>(⟨dst,f.tree (pair v k r)⟩:Assignment)) (eval_output p v k r)

theorem coords (p : Params d) (f : Formula (d+2)) (v : Fin d→ℕ) (z : Assignment) :
    z∈(grid p f).tasks v ↔ ∃k<p.bags.eval v,∃r<p.masks.eval v,z=cell p f v k r:=by
  rw [grid_tasks];simp only [List.mem_flatMap,List.mem_map,List.mem_range]
  constructor <;> rintro ⟨k,hk,r,hr,eq⟩ <;> exact ⟨k,hk,r,hr,eq.symm⟩

theorem destinations (p : Params d) (f : Formula (d+2)) (v : Fin d→ℕ) :
    ((grid p f).tasks v).map Assignment.dst=List.range' (p.tables.eval v) (p.bags.eval v*p.masks.eval v):=by
  rw [grid_tasks,List.map_flatMap]
  simp only [List.map_map,Function.comp_def,cell]
  conv_rhs=>rw [←UniformTableau.tiled_range (p.tables.eval v) (p.bags.eval v) (p.masks.eval v)]
  congr 1;funext k;rw [List.range'_eq_map_range]

theorem cell_address (p : Params d) (f : Formula (d+2)) (v : Fin d→ℕ) (k r : ℕ)
    (hk : k < p.bags.eval v) (hr : r < p.masks.eval v) :
    p.tables.eval v ≤ (cell p f v k r).dst ∧ (cell p f v k r).dst < p.scratch.eval v:=by
  have mul:=Nat.mul_le_mul_right (p.masks.eval v) hk
  rw [Nat.succ_mul] at mul
  simp only [cell,Params.scratch,Term.plus,Term.eval,Bin.eval,Term.times_value]
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalTables.destinations
