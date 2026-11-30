import Paper7.NativePublicWord
import Paper7.AlgebraPermissionEuclideanSweep
import Paper7.NativeWordEquality

namespace Paper7.NativePublicDivision
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def divisionAt (w dst:Term h):Term h:=dst.plus w
def resultAt (w dst:Term h):Term h:=PermissionEuclideanSweep.output w (divisionAt w dst)
def program (w divisor numerator dst:Term h):Family h:=
  .seq (NativePublicWord.fill w divisor dst (divisionAt w dst))
    (PermissionDivisionPrinter.emitter w numerator dst (divisionAt w dst))

theorem result_later (w dst:Term h) (v:Fin h→ℕ):
    dst.eval v+w.eval v≤(resultAt w dst).eval v:=PermissionEuclideanSweep.later w (divisionAt w dst) v

theorem computed (w divisor numerator dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (dp:0<divisor.eval v) (df:divisor.eval v<2^w.eval v)
    (nf:N<2^w.eval v) (fits:numerator.eval v+w.eval v≤dst.eval v)
    (raw:view m (numerator.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w divisor numerator dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      view out ((resultAt w dst).eval v) (w.eval v)=BitStream.low (w.eval v) (N%divisor.eval v) [] ∧
      view out (dst.eval v) (w.eval v)=BitStream.low (w.eval v) (divisor.eval v) []:=by
  let start:=rows 0 m ((NativePublicWord.fill w divisor dst (divisionAt w dst)).rows v)
  have dv:(divisionAt w dst).eval v=dst.eval v+w.eval v:=rfl
  have first:=NativePublicWord.filled w divisor dst (divisionAt w dst) v m positive (by rw [dv])
  have old:∀i:ℕ,i<dst.eval v → start i=m i:=fun i hi=>first.1 i (by omega) (Or.inl hi)
  have nnow:view start (numerator.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m start (dst.eval v) _ _ old fits).trans raw
  have div_:=PermissionEuclideanSweep.computed w numerator dst (divisionAt w dst) v start N (divisor.eval v)
    dp nf df (by omega) (by rw [dv]) nnow first.2
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(div_.1 i (by omega)).trans (old i hi),div_.2,
    (below_view start _ ((divisionAt w dst).eval v) _ _ div_.1 (by rw [dv])).trans first.2⟩

def valueAt (w dst:Term h):Term h:=(resultAt w dst).plus w
def flagAt (w dst:Term h):Term h:=(valueAt w dst).plus w
def test (w divisor value numerator dst:Term h):Family h:=
  .seq (program w divisor numerator dst)
    (.seq (NativePublicWord.fill w value (valueAt w dst) (flagAt w dst))
      (equalTemplate w (resultAt w dst) (valueAt w dst) (flagAt w dst)))

theorem tested (w divisor value numerator dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (dp:0<divisor.eval v) (df:divisor.eval v<2^w.eval v)
    (vf:value.eval v<2^w.eval v) (nf:N<2^w.eval v) (fits:numerator.eval v+w.eval v≤dst.eval v)
    (raw:view m (numerator.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((test w divisor value numerator dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out ((flagAt w dst).eval v)=decide (N%divisor.eval v=value.eval v):=by
  have later:=result_later w dst v
  have vv:(valueAt w dst).eval v=(resultAt w dst).eval v+w.eval v:=rfl
  have fv:(flagAt w dst).eval v=(valueAt w dst).eval v+w.eval v:=rfl
  let first:=rows 0 m ((program w divisor numerator dst).rows v)
  let second:=rows 0 first ((NativePublicWord.fill w value (valueAt w dst) (flagAt w dst)).rows v)
  have div_:=computed w divisor numerator dst v m N positive dp df nf fits raw
  have val:=NativePublicWord.filled w value (valueAt w dst) (flagAt w dst) v first positive (by rw [fv])
  have old:∀i:ℕ,i<(valueAt w dst).eval v → second i=first i:=fun i hi=>val.1 i (by omega) (Or.inl hi)
  have rem:view second ((resultAt w dst).eval v) (w.eval v)=BitStream.low (w.eval v) (N%divisor.eval v) []:=
    (below_view first second ((valueAt w dst).eval v) _ _ old (by rw [vv])).trans div_.2.1
  have cmp:=NativeWordEquality.compared w (resultAt w dst) (valueAt w dst) (flagAt w dst) v second
    (N%divisor.eval v) (value.eval v) (by omega) (by rw [fv]) ((Nat.mod_lt N dp).trans df) vf rem val.2
  simp only [test,Family.rows,rows_append]
  exact ⟨fun i hi=>(cmp.1 i (by omega)).trans ((old i (by omega)).trans (div_.1 i hi)),cmp.2⟩

end Paper7.NativePublicDivision
#print axioms Paper7.NativePublicDivision.computed
#print axioms Paper7.NativePublicDivision.tested
