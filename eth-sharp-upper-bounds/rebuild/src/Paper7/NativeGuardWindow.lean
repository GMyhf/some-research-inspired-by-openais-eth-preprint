import Paper7.NativeFamilyGuardTemplate
import Paper7.NativeBinaryView

namespace Paper7.NativeGuardWindow
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem beyond (F:Family k) (flag:Term k) (v:Fin k→ℕ):
    flag.eval v<(NativeFamilyGuard.ceiling F flag).eval v:=by
  simp only [NativeFamilyGuard.ceiling,Term.plus,Term.eval,Bin.eval]
  omega

theorem cell (F:Family k) (flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (j:ℕ) (low:j≤flag.eval v):
    rows 0 m ((NativeFamilyGuard.template F flag).rows v) j=
      if m (flag.eval v) then rows 0 m (F.rows v) j else m j:=
  NativeFamilyGuard.executed F flag v m j (low.trans_lt (beyond F flag v))

theorem view_ (F:Family k) (flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (a n:ℕ)
    (fit:a+n≤flag.eval v):
    view (rows 0 m ((NativeFamilyGuard.template F flag).rows v)) a n=
      if m (flag.eval v) then view (rows 0 m (F.rows v)) a n else view m a n:=by
  cases bit:m (flag.eval v)
  · simp only [Bool.false_eq_true,if_false]
    apply view_congr
    intro j hj
    simpa only [bit,Bool.false_eq_true,if_false] using cell F flag v m (a+j) (by omega)
  · simp only [if_true]
    apply view_congr
    intro j hj
    simpa only [bit,if_true] using cell F flag v m (a+j) (by omega)

end Paper7.NativeGuardWindow
#print axioms Paper7.NativeGuardWindow.view_
