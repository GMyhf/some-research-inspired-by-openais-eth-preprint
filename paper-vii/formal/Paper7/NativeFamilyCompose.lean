import Paper7.WordMultiTapeFamilyWindow

/-! Parameter substitution with no address displacement has exactly
the original emitted physical rows. -/
namespace Paper7.NativeFamilyCompose
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

theorem zero_rows (F:Family k) (args:Fin k→Term d) (v:Fin d→ℕ):
    (Family.Window.place F args (.constant 0)).rows v=F.rows (Family.Window.args args v):=by
  rw [Family.Window.source_rows]
  have identity:(Flat.relocate ((Term.constant 0).eval v+·))=(id:Row→Row):=by
    funext r
    cases r
    simp only [Flat.relocate,Term.eval,Nat.zero_add,id_eq]
  rw [identity,List.map_id]

#print axioms zero_rows
end Paper7.NativeFamilyCompose
