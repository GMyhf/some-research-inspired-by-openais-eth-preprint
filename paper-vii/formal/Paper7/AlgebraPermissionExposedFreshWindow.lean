import Paper7.AlgebraPermissionExposedFreshRun
import Paper7.AlgebraPermissionExposedSentinel
import Paper7.WordMultiTapeFamilyWindow

/-! A just-produced variable-length file can immediately initialize a
fresh computation in the same RAM. Its absolute offset is preserved;
all later reachable work cells are physically reset before use. -/
namespace Paper7.PermissionExposedFreshWindow
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree PermissionExposedWriting

def program (F:Family k) (sz keep:Term k) (args:Fin k→Term d) (off:Term d):Family d:=
  Family.Window.place (PermissionExposedFreshRun.run F sz keep) args off

theorem evaluated (F:Family k) (sz keep:Term k) (args:Fin k→Term d) (off:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool) (size:sz.eval (Family.Window.args args v)=xs.length)
    (input:view m (off.eval v) xs.length=xs):
    let out:=rows 0 m ((program F sz keep args off).rows v)
    agree (off.eval v) out m ∧ ∀j<keep.eval (Family.Window.args args v),
      out (off.eval v+j:ℕ)=rows 0 (memory xs) (F.rows (Family.Window.args args v)) j:=by
  let src:ℤ→Bool:=fun z=>m ((off.eval v:ℤ)+z)
  let a:=Family.Window.args args v
  have init:Corresponds (off.eval v+·) m src:=by intro i;change m ((off.eval v+i:ℕ):ℤ)=_;rw [Nat.cast_add]
  obtain ⟨same,old⟩:=Family.Window.run_exact (PermissionExposedFreshRun.run F sz keep) args off v m src init
  have prefix_:agree xs.length src (memory xs):=by
    intro i hi;let j:Fin xs.length:=⟨i,hi⟩
    have first_:m (off.eval v+i:ℕ)=xs.get j:=by
      have rel:=input.trans (List.ofFn_get xs).symm
      exact view_field m (off.eval v) xs.length xs.get rel j
    change m ((off.eval v:ℤ)+i)=_;rw [←Nat.cast_add]
    exact first_.trans (memory_at xs j).symm
  have fresh:=PermissionExposedFreshRun.fresh F sz keep a src xs size prefix_
  exact ⟨old,fun j hj=>(same j).trans (fresh j hj)⟩

#print axioms evaluated
end Paper7.PermissionExposedFreshWindow
