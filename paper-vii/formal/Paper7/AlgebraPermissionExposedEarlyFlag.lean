import Paper7.AlgebraPermissionExposedFreshWindow
import Paper7.AlgebraPermissionExposedRawPostFile
import Paper7.NativeBinaryCopy

/-! Read the original empty-clause flag from the postprocessor's own
source prefix. Its copy and cursor table lie above the entire solver,
so all received response words and the original register bank survive. -/
namespace Paper7.PermissionExposedEarlyFlag
open DefinitionalCNF PermissionIndexedFile NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
  Interpreter Flat BooleanTree

def limitT:Term 4:=PermissionExposedSourceFlags.limit.plus (.constant 1)
def knownLen (p:Fin 4→Term d):=p 2
def flag (p:Fin 4→Term d) (b:Term d):=b.plus (Family.Window.term p PermissionExposedSourceFlags.limit)
def program (p:Fin 4→Term d) (src off:Term d):Family d:=
  .seq (copyTemplate (knownLen p) src off)
    (PermissionExposedFreshWindow.program PermissionExposedSourceFlags.family PermissionExposedSourceFlags.L limitT p off)

theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (p:Fin 4→Term d) (src off:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (dims:Family.Window.args p v=PermissionExposedOriginalCount.dim F)
    (src_:view m (src.eval v) (write F).length=write F)
    (space:src.eval v+(write F).length≤off.eval v):
    let mid:=rows 0 m ((program p src off).rows v)
    mid ((flag p off).eval v)=decide ([]∈F) ∧ agree (off.eval v) mid m:=by
  let u:=Family.Window.args p v;let b:=off.eval v;let l:=(write F).length
  let mem:=rows 0 m (copyRows l (src.eval v) b)
  have len_:(knownLen p).eval v=l:=congrFun dims 2
  have stored:view mem b l=write F:=(copy_value l (src.eval v) b m (Or.inl space)).trans src_
  have done:=PermissionExposedFreshWindow.evaluated PermissionExposedSourceFlags.family PermissionExposedSourceFlags.L limitT p off v mem (write F)
    (congrFun dims 2) stored
  obtain ⟨save,out⟩:=done
  have flags:=PermissionExposedSourceFlags.computed F three u ⟨congrFun dims 0,congrFun dims 1,congrFun dims 2,congrFun dims 3⟩
  change (rows 0 (memory (write F)) (PermissionExposedSourceFlags.family.rows u)) (PermissionExposedSourceFlags.limit.eval u)=decide ([]∈F) ∧ _ at flags
  have fv:(flag p off).eval v=b+PermissionExposedSourceFlags.limit.eval u:=by
    change b+(Family.Window.term p PermissionExposedSourceFlags.limit).eval v=_;rw [Family.Window.term_value]
  dsimp only;rw [program,Family.rows,rows_append,copy_template,len_,fv]
  refine ⟨(out _ (Nat.lt_succ_self _)).trans flags.1,fun j hj=>(save j hj).trans (copy_other l (src.eval v) b j m (.inl hj))⟩

#print axioms computed
end Paper7.PermissionExposedEarlyFlag
