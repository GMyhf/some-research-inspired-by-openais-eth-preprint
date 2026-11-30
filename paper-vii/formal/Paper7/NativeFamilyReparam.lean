import Paper7.WordMultiTapeFamilyWindow

namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.Window
open Interpreter

theorem zero_rows (F:Family k) (p:Fin k→Term d) (v:Fin d→ℕ):
    (place F p (.constant 0)).rows v=F.rows (args p v):=by
  rw [source_rows]
  simp only [Term.eval,Nat.zero_add]
  have same:Flat.relocate (fun x:ℕ=>x)=id:=by
    funext r
    cases r
    rfl
  rw [same,List.map_id]

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.Window
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.Window.zero_rows
