import Paper7.AlgebraPermissionExposedEarlyFile

/-! An early answer depends only on the original signed formula.
The work area following its last byte may contain arbitrary bits. -/
namespace Paper7.PermissionExposedEarlyExtension
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedEarlyMachine PermissionExposedNamedCount
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical
attribute [local instance] Classical.propDecidable

theorem actual {n:ℕ} (F:CNF (Fin n)) (three:∀c∈F,c.length≤3) (p P dt:ℕ) (m:ℤ→Bool)
    (early:Fintype.card (Position F)=0 ∨ []∈F) (input:view m (n+1) (write F).length=write F):
    let v:=PermissionExposedRawPostFile.dim F p P dt
    view (rows 0 m (program.rows v)) (dest.eval v) (n+1)=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  let v:=PermissionExposedRawPostFile.dim F p P dt;let solver:=PermissionExposedRawPostFile.family
  let pre:=rows 0 m (prepared.rows v);let reg:=rows 0 pre (solver.rows v)
  let h:=Fintype.card (Position F)
  have nn:PermissionExposedRawPostFile.X.eval v=n:=rfl
  have w:width_.eval v=n+1:=rfl
  have l:PermissionExposedRawPostFile.L.eval v=(write F).length:=rfl
  have pars:Family.Window.args args v=PermissionExposedOriginalCount.dim F:=by funext i;fin_cases i <;> rfl
  let limit:=(answer.plus width_).plus (width_.plus PermissionExposedRawPostFile.L)
  have top:answer.eval v+width_.eval v+(width_.eval v+PermissionExposedRawPostFile.L.eval v)<ceiling.eval v:=
    PermissionExposedParameterScan.room solver limit v
  have high:ceiling.eval v≤flag.eval v:=Nat.le_add_right ..
  have df:dest.eval v=flag.eval v+1:=rfl
  obtain ⟨pred,_⟩:=PermissionExposedEarlyFlag.computed F three args width_ ceiling v m pars (w ▸ input) (by rw [←l];omega)
  have guard:pre (flag.eval v)=decide ([]∈F):=pred
  have e:emptyLen.eval v=PermissionExposedRawPostFile.L.eval v ↔ h=0:=by
    rw [emptyLen,PermissionExposedOccurrenceCounter.value]
    change 3*width n F.length+1+F.length+0*(width n F.length+2)=(write F).length ↔ h=0
    exact eq_comm.trans ((PermissionExposedSourceOrdinal.total_from_file F 0).trans eq_comm)
  dsimp only;rw [program,Family.rows,rows_append,Family.rows]
  by_cases zero:h=0
  · rw [if_pos (e.mpr zero)]
    have done:=PermissionExposedEarlyWord.constant_ width_ PermissionExposedRawPostFile.X flag dest v pre (by omega)
    rw [w,nn,guard] at done;apply done.trans;rw [PermissionExposedEarlySource.no_edges F zero]
    by_cases bad:[]∈F <;> simp [bad]
  · rw [if_neg (fun eq=>zero (e.mp eq)),some_,Family.rows,rows_append]
    have inside:Inside (ceiling.eval v) (solver.rows v):=NativeFamilyGuard.inside_ceiling solver limit v
    have held:reg (flag.eval v)=decide ([]∈F):=(NativeFamilyMemory.after _ _ pre inside _ high).trans guard
    have masked:=PermissionExposedEarlyWord.masked width_ answer flag dest v reg (by omega) (by omega)
    have bad:=early.resolve_left zero
    rw [w,held,decide_eq_true bad,if_pos rfl] at masked
    apply masked.trans;rw [PermissionExposedEarlySource.zero F bad]
#print axioms actual
end Paper7.PermissionExposedEarlyExtension
