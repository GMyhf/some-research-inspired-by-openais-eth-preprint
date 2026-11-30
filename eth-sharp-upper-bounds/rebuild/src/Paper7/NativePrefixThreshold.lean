import Paper7.NativePacketWeightFile
import Paper7.AlgebraPermissionExposedSliceFile

/-! Fresh threshold bits occupy the prefix of the actual source. The
entire weight program is relocated beyond them, so no internal work can
change those guesses. The final comparison is a real binary operation. -/
namespace Paper7.NativePrefixThreshold
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision

def resultT (w a:Term d):Term d:=w.plus a
def flagT (w a:Term d):Term d:=(resultT w a).plus w
@[irreducible] def program (F:Family k) (args:Fin k→Term d) (w a:Term d):Family d:=
  .seq (Family.Window.place F args w) (lessTemplate w (.constant 0) (resultT w a) (flagT w a))

theorem value (F:Family k) (args:Fin k→Term d) (w a:Term d) (v:Fin d→ℕ) (xs:List Bool)
    (y:Fin (w.eval v)→Bool) (answer:Word (w.eval v))
    (computed:view (rows 0 (NativeBinary.memory xs) (F.rows (Family.Window.args args v))) (a.eval v) (w.eval v)=
      encode (w.eval v) answer):
    let source:=BitStream.low (w.eval v) (FiniteThreshold.number y) []++xs
    rows 0 (NativeBinary.memory source) ((program F args w a).rows v) ((flagT w a).eval v)=
      decide (FiniteThreshold.number y<answer.val):=by
  let prefix_:=BitStream.low (w.eval v) (FiniteThreshold.number y) []
  let m:=NativeBinary.memory (prefix_++xs)
  let ref_:=rows 0 (NativeBinary.memory xs) (F.rows (Family.Window.args args v))
  let mid:=rows 0 m ((Family.Window.place F args w).rows v)
  have len:prefix_.length=w.eval v:=by simp only [prefix_,BitStream.low_length,List.length_nil,Nat.add_zero]
  have source:Corresponds (w.eval v+·) m (NativeBinary.memory xs):=by
    intro j
    rw [←len]
    exact suffix_memory prefix_ xs j
  have placed:=Family.Window.run_exact F args w v m (NativeBinary.memory xs) source
  have threshold:view mid 0 (w.eval v)=prefix_:=by
    have split:=view_split m 0 prefix_ xs (memory_view (prefix_++xs))
    apply Eq.trans ?_ (by simpa only [len] using split.1)
    apply view_congr
    intro j hj
    exact placed.2 (0+j) (by omega)
  have result:view mid ((resultT w a).eval v) (w.eval v)=encode (w.eval v) answer:=by
    apply Eq.trans ?_ computed
    simp only [view_ofFn,List.ofFn_inj]
    funext j
    have at_:=placed.1 (a.eval v+j.val)
    simpa only [resultT,Term.plus,Term.eval,Bin.eval,Nat.add_assoc] using at_
  have compared:=less_value (w.eval v) 0 ((resultT w a).eval v) ((flagT w a).eval v)
    (FiniteThreshold.number y) answer.val mid
    (by simp only [flagT,resultT,Term.plus,Term.eval,Bin.eval];omega)
    (by simp only [flagT,Term.plus,Term.eval,Bin.eval];exact le_rfl)
    (FiniteThreshold.number_lt y) (ZMod.val_lt answer) threshold result
  dsimp only
  rw [program]
  simp only [Family.rows,rows_append,less_template,Term.eval]
  exact compared

#print axioms value
end Paper7.NativePrefixThreshold
