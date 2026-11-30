import Paper7.NativeFrequencyValue

/-! Public term substitution makes the entire physical frequency
checker a reusable subprogram with an exact output address. -/
namespace Paper7.NativeFrequency
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  PermissionExposedCompactRank

def params (s candidate N fields H exponentAt sourceEnd:Term k):Fin 7→Term k:=
  ![s,candidate,N,fields,H,exponentAt,sourceEnd]
def call (s candidate N fields H exponentAt sourceEnd:Term k):Family k:=
  Family.Window.place machine (params s candidate N fields H exponentAt sourceEnd) (.constant 0)
def resultT (N H sourceEnd:Term k):Term k:=
  ((PermissionBarePrefixMachine.gridA sourceEnd N).plus
    ((N.plus (.constant 1)).times (N.plus (.constant 1)))).plus ((H.plus N).plus (.constant 1))

theorem call_rows (s candidate N fields H exponentAt sourceEnd:Term k) (v:Fin k→ℕ):
    (call s candidate N fields H exponentAt sourceEnd).rows v=machine.rows
      ![s.eval v,candidate.eval v,N.eval v,fields.eval v,H.eval v,exponentAt.eval v,sourceEnd.eval v]:=by
  rw [call,NativeFamilyCompose.zero_rows]
  congr 1
  funext i;fin_cases i <;> rfl

theorem called (s candidate N fields H exponentAt sourceEnd:Term k) (v:Fin k→ℕ) (x:ℕ) (m:ℤ→Bool)
    (fieldsfit:fields.eval v+(s.eval v+1)*N.eval v≤sourceEnd.eval v)
    (exponentfit:exponentAt.eval v+H.eval v≤sourceEnd.eval v)
    (bound:x<2^(H.eval v))
    (input:view m (exponentAt.eval v) (H.eval v)=(BitStream.low (H.eval v) x []).reverse):
    let out:=rows 0 m ((call s candidate N fields H exponentAt sourceEnd).rows v)
    (∀j:ℕ,j<sourceEnd.eval v → out j=m j) ∧
      out ((resultT N H sourceEnd).eval v)=decide (x=rank
        (fun j=>decide (view m (fields.eval v+(s.eval v+1)*j) (s.eval v+1)=
          (BitStream.low (s.eval v+1) (candidate.eval v) []).reverse)) (N.eval v)):=by
  have original:=computed (s.eval v) (candidate.eval v) (N.eval v) (fields.eval v)
    (H.eval v) (exponentAt.eval v) (sourceEnd.eval v) x m fieldsfit exponentfit bound input
  dsimp only
  rw [call_rows]
  exact original

#print axioms called
end Paper7.NativeFrequency
