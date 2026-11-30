import Paper7.DNNFOriginalPublicRawChildren

/-! A shared numeric bit table supplies the binary digits of node,
mask and gate addresses using only bounded public loops. Its size is
polynomial in the actual normalized output count and input widths. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan OrdinaryFile.Writer

def Geometry.afterStack (g : Geometry d):=Origins.Memory.limit g.afterRecords g.nodes
def Geometry.gates (g : Geometry d):=(g.nodes.times g.masks).times (.constant 5)
def Geometry.bound (g : Geometry d):=((((g.gates.plus g.nodes).plus g.masks).plus g.digits).plus g.width).plus (.constant 1)
def Geometry.available (g : Geometry d):=g.afterStack.plus (g.bound.times (g.bound.plus g.bound))
def Geometry.numerals (g : Geometry d):=(MaskTable.table g.afterStack g.bound g.bound).compile g.available
def rawNumerals : Family 5:=.seq rawChildren originalGeometry.numerals

theorem after_stack_value (g : Geometry d) (v : Fin d→ℕ):
    g.afterStack.eval v=g.afterRecords.eval v+(g.nodes.eval v+1)*((g.nodes.eval v+2)*(g.nodes.eval v+1)):=by
  simp only [Geometry.afterStack,Origins.Memory.limit,Origins.Memory.inc,Origins.Memory.levels,Origins.Memory.width,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem stack_hold {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (geo:Exact g v s F w)
    (m n : ℤ→Bool) (data:ChildData g v s F w m) (saved:agree (g.afterStack.eval v) n m):ChildData g v s F w n:=by
  rw [after_stack_value] at saved
  refine ⟨fun i hi p=>(saved _ ((inside_record g v geo i hi p).trans_le (Nat.le_add_right ..))).trans (data.records i hi p),?_⟩
  intro t ht h hh j hj
  exact (saved _ (Cuboid.inside _ _ _ _ _ _ _ (Nat.lt_succ_of_le ht) hh hj)).trans (data.stack t ht h hh j hj)

structure Numerals (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (out : ℤ→Bool):Prop where
  tree : ChildData g v s F w out
  bit : ∀j<g.bound.eval v,∀x<g.bound.eval v+g.bound.eval v,
    out (MaskTable.address (g.afterStack.eval v) (g.bound.eval v) j x)=x.testBit j

theorem all_numerals (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w):
    let v:=extracted s F w
    Numerals originalGeometry v s F w (rows 0 (SourceTape.input (bitsOf s F)) (rawNumerals.rows v)):=by
  let g:=originalGeometry
  let v:=extracted s F w
  let source:=SourceTape.input (bitsOf s F)
  let m:=rows 0 source (rawChildren.rows v)
  have data:=complete_children s F w good
  have room:g.afterStack.eval v+g.bound.eval v*(g.bound.eval v+g.bound.eval v)≤g.available.eval v:=by
    simp only [Geometry.available,Term.plus,Term.eval,Bin.eval,Term.times_value,le_refl]
  have mask:=MaskTable.initial_masks g.afterStack g.bound g.bound g.available v m room
  change Numerals g v s F w (rows _ source (rawChildren.rows v++g.numerals.rows v))
  rw [Flat.rows_append]
  exact ⟨stack_hold g v (original_geometry s F w) m _ data mask.1,mask.2⟩

theorem gates_math (g : Geometry d) (v : Fin d→ℕ):g.gates.eval v=g.nodes.eval v*g.masks.eval v*5:=by
  simp only [Geometry.gates,Term.times_value,Term.eval]
theorem bound_math (g : Geometry d) (v : Fin d→ℕ):
    g.bound.eval v=g.gates.eval v+g.nodes.eval v+g.masks.eval v+g.digits.eval v+g.width.eval v+1:=rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.all_numerals
