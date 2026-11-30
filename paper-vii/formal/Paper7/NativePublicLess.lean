import Paper7.NativePublicWord
import Paper7.AlgebraPermissionDivisionBits
import Paper7.NativeBitResultStore

namespace Paper7.NativePublicLess
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def flagAt (w dst:Term h):Term h:=dst.plus w
def program (w value n dst:Term h):Family h:=
  .seq (NativePublicWord.fill w value dst (flagAt w dst)) (lessTemplate w dst n (flagAt w dst))

theorem compared (w value n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (vf:value.eval v<2^w.eval v) (nfit:N<2^w.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v)
    (raw:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w value n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out ((flagAt w dst).eval v)=decide (value.eval v<N):=by
  have fv:(flagAt w dst).eval v=dst.eval v+w.eval v:=rfl
  let start:=rows 0 m ((NativePublicWord.fill w value dst (flagAt w dst)).rows v)
  have written:=NativePublicWord.filled w value dst (flagAt w dst) v m positive (by rw [fv])
  have old:∀i:ℕ,i<dst.eval v → start i=m i:=fun i hi=>written.1 i (by omega) (Or.inl hi)
  have nnow:view start (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m start (dst.eval v) _ _ old nf).trans raw
  have cmp:=less_value (w.eval v) (dst.eval v) (n.eval v) ((flagAt w dst).eval v)
    (value.eval v) N start (by rw [fv]) (by omega) vf nfit written.2 nnow
  simp only [program,Family.rows,rows_append,less_template]
  exact ⟨fun i hi=>(PermissionDivisionBits.less_old _ _ _ _ start (by rw [fv]) (by omega) i (by omega)).trans
    (old i hi),cmp⟩

end Paper7.NativePublicLess
#print axioms Paper7.NativePublicLess.compared
