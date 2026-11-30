import Paper7.NativeBinaryChoice
import Paper7.NativeLocalRowFactor
import Paper7.NativeTileRowFactor

/-! One actual row-choice field dispatches the constant or selected
mode factor. Public pair enumeration preserves the unique code and
runs no extra factor for any other public candidate. -/
namespace Paper7.NativeChosenRow
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def modeFamily:Family 15:=NativeTileRowFactor.call (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14)
def modeParams (w ell n a bound t period rowAt dataAt flag buffer base dest:Term k):Fin 15→Term (k+2):=
  ![w.up.up,ell.up.up,n.up.up,a.up.up,bound.up.up,t.up.up,.var (Fin.last k).castSucc,period.up.up,
    .var (Fin.last (k+1)),rowAt.up.up,dataAt.up.up,flag.up.up,buffer.up.up,base.up.up,dest.up.up]
def mode (w ell n a bound t period rowAt dataAt flag buffer base dest:Term k):Family (k+2):=
  Family.Window.place modeFamily (modeParams w ell n a bound t period rowAt dataAt flag buffer base dest) (.constant 0)
def family (w ell n a bound t N R K period choiceWidth choiceAt rowAt columnsAt dataAt flag buffer base dest:Term k):Family k:=
  NativeBinaryChoice.choose R K choiceWidth choiceAt buffer
    (NativeLocalRowFactor.call w ell n a bound t N rowAt columnsAt dataAt flag buffer base dest)
    (mode w ell n a bound t period rowAt dataAt flag buffer base dest)

theorem mode_rows (w ell n a bound t period rowAt dataAt flag buffer base dest:Term k)
    (v:Fin k→ℕ) (u i:ℕ):
    (mode w ell n a bound t period rowAt dataAt flag buffer base dest).rows (extend (extend v u) i)=
      modeFamily.rows ![w.eval v,ell.eval v,n.eval v,a.eval v,bound.eval v,t.eval v,u,period.eval v,i,
        rowAt.eval v,dataAt.eval v,flag.eval v,buffer.eval v,base.eval v,dest.eval v]:=by
  rw [mode,NativeFamilyCompose.zero_rows]
  congr 1
  funext q
  fin_cases q <;>
    simp only [Family.Window.args,modeParams,Matrix.cons_val_zero',Matrix.cons_val_succ',Term.lifted,Term.eval,
      extend,Fin.lastCases_last,Fin.lastCases_castSucc]

#print axioms mode_rows
end Paper7.NativeChosenRow
