import Paper7.NativeFamilyCompose

/-! Compose opaque physical family executions without expanding the
callee's internal source while proving its caller's memory equation. -/
namespace Paper7.NativeFamilySequencing
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem five (F G H J K:Family k) (v:Fin k→ℕ) (m:ℤ→Bool):
    rows 0 m ((Family.seq F (.seq G (.seq H (.seq J K)))).rows v)=
      rows 0 (rows 0 (rows 0 (rows 0 (rows 0 m (F.rows v)) (G.rows v)) (H.rows v)) (J.rows v)) (K.rows v):=by
  simp only [Family.rows,rows_append]

#print axioms five
end Paper7.NativeFamilySequencing
