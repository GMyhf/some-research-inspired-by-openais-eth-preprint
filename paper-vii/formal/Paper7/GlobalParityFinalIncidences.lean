import Paper7.GlobalParitySecondCloneFile
import Paper7.GlobalParityIndexedWrite

/-! The physical traversal supplies the complete second-clone
declaration count from the same signed source that it subsequently
clones. Its final ordinary file contains every original incidence. -/
noncomputable section
namespace Paper7.GlobalParityFinalIncidences
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex DNNF.Explicit.PinnedFile
open DefinitionalCNF CNFCloning PermissionDiagonalOrder GlobalParityChronologicalNames
open scoped Classical
def total_ (p:Blocks Cl k):Printer Unit k:=p.emit keys
theorem mass_ (m:ℕ→Bool) (p:Blocks Cl k) (v:Fin k→ℕ):
    ((total_ p).text v).length=total (p.denote (clauseValue m) v):=by
  rw [total_,mass (clauseValue m) keys List.length (keys_ m)];rfl
theorem renamed (i:V→ℕ) (F:CNF V):total (rename i F)=total F:=by simp [PermissionDiagonalOrder.total,rename,List.map_map,Function.comp_def]
def next (p:Blocks Cl k):Blocks Cl (k+1):=GlobalParityScopedBlocks.forward moveC p Fin.castSucc
theorem retained (m:ℕ→Bool) (p:Blocks Cl k) (v:Fin k→ℕ) (a:ℕ):(next p).denote (clauseValue m) (extend v a)=p.denote (clauseValue m) v:=by
  rw [next,GlobalParityScopedBlocks.exactMove (clauseValue m) moveC (movedC m)]
  exact congrArg (p.denote (clauseValue m)) (show extend v a∘Fin.castSucc=v from GlobalParityLocatedBlocks.drop_ id v a)
def emit (p:Blocks Cl k) (z o:Term k):ReadPlan k:=.measured (total_ p) (GlobalParityIndexedWrite.file (idx k) z.up o.up
  (GlobalParitySecondCloneFile.form (idx k) (next p)))
theorem measured_bits (p:Printer X k) (s:ReadPlan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool):
    (ReadPlan.measured p s).bits v m=s.bits (extend v (p.text v).length) m:=rfl
def indexed {V:Type} [Fintype V] [DecidableEq V] (F:CNF V):=rename (secondIds F)
  (GlobalParityOrderedOccurrence.formula F (secondOrder F) (GlobalParitySecondTargets.signs F))
theorem complete (p:Blocks Cl k) (z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) {V:Type} [Fintype V] [DecidableEq V]
    (F:CNF V) (ids:V→ℕ) (inject:Function.Injective ids)
    (eq:p.denote (clauseValue (fun i:ℕ=>m i)) v=rename ids F)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (emit p z o).bits v m=PermissionIndexedFile.write (indexed F):=by
  let a:=fun i:ℕ=>m i;let u:=extend v (total F)
  have H:((total_ p).text v).length=total F:=by rw [mass_ a,eq,renamed]
  let Q:=GlobalParitySecondCloneFile.form (idx k) (next p)
  rw [emit,measured_bits,H]
  have low:m (z.up.eval u)=false:=by rw [Term.lifted];exact lo
  have high:m (o.up.eval u)=true:=by rw [Term.lifted];exact hi
  apply GlobalParityIndexedWrite.original (idx k) z.up o.up Q u m (indexed F) (idx_val v _) low high
  rw [GlobalParitySecondCloneFile.original F ids inject a (next p) u (idx k) (idx_val ..) ((retained a p v _).trans eq)]
  change rename _ _=rename Fin.val (rename _ _)
  simp only [rename,List.map_map,Function.comp_def]
#print axioms complete
end Paper7.GlobalParityFinalIncidences
end

