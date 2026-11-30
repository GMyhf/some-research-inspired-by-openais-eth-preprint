import Paper7.NativeEuclidRound

namespace Paper7.NativeEuclidRound
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def flag (w d:Term h):Term h:=NativeWordNonzero.flag w d
def work (w d:Term h):Term h:=(flag w d).plus (.constant 1)
def prepare (w a dst d:Term h):Family h:=
  .seq (zeroTemplate w dst) (NativeWordNonzero.program w (bAt w a) d)

theorem zero_else (w dst p len:ℕ) (m:ℤ→Bool) (disj:p+len≤dst ∨ dst+w≤p):
    view (rows 0 m (zeroRows w dst)) p len=view m p len:=by
  apply view_congr
  intro i hi
  exact map_outside w _ _ dst _ m (p+i) (by omega)

theorem prepared (w a dst d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (yw:y<2^w.eval v) (space:dst.eval v+w.eval v≤a.eval v) (fit:a.eval v+2*w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y []):
    let out:=rows 0 m ((prepare w a dst d).rows v)
    (∀j:ℕ,j<dst.eval v → out j=m j) ∧
      view out (dst.eval v) (w.eval v)=BitStream.low (w.eval v) 0 [] ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y [] ∧
      out ((flag w d).eval v)=decide (y≠0):=by
  let one:=rows 0 m (zeroRows (w.eval v) (dst.eval v))
  have xa:view one (a.eval v) (w.eval v)=BitStream.low (w.eval v) x []:=
    (zero_else _ _ _ _ m (Or.inr space)).trans ax
  have ya:view one (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y []:=
    (zero_else _ _ _ _ m (Or.inr (by omega))).trans by_
  have p:=NativeWordNonzero.computed w (bAt w a) d v one y yw
    (by change a.eval v+w.eval v+w.eval v≤_;omega) ya
  simp only [prepare,Family.rows,rows_append,zero_template]
  refine ⟨?_,?_,?_,?_,p.1⟩
  · intro j hj
    exact (p.2 j (by omega)).trans (map_old _ _ _ _ _ _ j hj)
  · exact (below_view one _ (d.eval v) _ _ p.2 (by omega)).trans (zero_value _ _ m)
  · exact (below_view one _ (d.eval v) _ _ p.2 (by omega)).trans xa
  · exact (below_view one _ (d.eval v) _ _ p.2 (by omega)).trans ya

end Paper7.NativeEuclidRound
#print axioms Paper7.NativeEuclidRound.prepared
