import Paper7.NativeMonicArrayRun
import Paper7.NativeRadixEvaluateProgram

namespace Paper7.NativeBivariateEvaluate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  NativeComplexity.IntegerWeightCode

def rowAt (w d:Term h):Term h:=NativeRadixEvaluate.answer w d
def nextAt (w ell d:Term h):Term h:=(rowAt w d).plus (w.times ell)
def answer (w ell d:Term h):Term h:=NativeRadixEvaluate.answer w (nextAt w ell d)
def program (b w D e ell data d:Term h):Family h:=
  .seq (NativeRadixEvaluate.prepare b w d)
    (.seq (NativeMonicArray.family w (.constant 0) (NativeRadixEvaluate.coefficient w d) data e (rowAt w d) ell)
      (NativeRadixEvaluate.program (b.times D) w (rowAt w d) ell (nextAt w ell d)))

theorem computed (b w D e ell data d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ→ℤ)
    (fit:data.eval v+(w.eval v*e.eval v)*ell.eval v≤d.eval v)
    (raw:∀t<ell.eval v,∀i<e.eval v,
      view m (data.eval v+(w.eval v*e.eval v)*t+w.eval v*i) (w.eval v)=encode (w.eval v) (c t i:Word (w.eval v))):
    let out:=rows 0 m ((program b w D e ell data d).rows v)
    view out ((answer w ell d).eval v) (w.eval v)=encode (w.eval v)
      (evalDigits ((2^(b.eval v*D.eval v):ℕ):ℤ) ((List.range (ell.eval v)).map
        (fun t=>evalDigits ((2^b.eval v:ℕ):ℤ) ((List.range (e.eval v)).map (c t)))):Word (w.eval v)) ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let one:=rows 0 m ((NativeRadixEvaluate.prepare b w d).rows v)
  let two:=rows 0 one ((NativeMonicArray.family w (.constant 0) (NativeRadixEvaluate.coefficient w d) data e (rowAt w d) ell).rows v)
  have prepared:=NativeRadixEvaluate.prepared b w d v m
  have lower:d.eval v≤(NativeRadixEvaluate.coefficient w d).eval v:=by
    simp only [NativeRadixEvaluate.coefficient,NativeRadixEvaluate.negativeBase,NativeRadixEvaluate.flag,
      PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  have atrow:(rowAt w d).eval v=(NativeRadixEvaluate.coefficient w d).eval v+w.eval v:=rfl
  have rowdata:∀t<ell.eval v,∀i<e.eval v,
      view one (data.eval v+(w.eval v*e.eval v)*t+w.eval v*i) (w.eval v)=encode (w.eval v) (c t i:Word (w.eval v)):=by
    intro t ht i hi
    apply (below_view m one (d.eval v) _ _ prepared.2 ?_).trans (raw t ht i hi)
    have x:=Nat.mul_le_mul_left (w.eval v) hi
    have y:=Nat.mul_le_mul_left (w.eval v*e.eval v) ht
    rw [Nat.mul_succ] at x y
    omega
  have coeffs:∀j:Fin (0+1),view one ((NativeRadixEvaluate.coefficient w d).eval v+w.eval v*j.val) (w.eval v)=
      encode (w.eval v) (-((2^b.eval v:ℕ):ℤ):Word (w.eval v)):=by
    intro j
    have jz:j.val=0:=by have:=j.isLt;omega
    simpa only [jz,Nat.mul_zero,Nat.add_zero,Int.cast_neg,Int.cast_natCast] using prepared.1
  have rows_:=NativeMonicArray.executed w (.constant 0) (NativeRadixEvaluate.coefficient w d) data e (rowAt w d) ell v one
    (fun _:Fin 1=>-((2^b.eval v:ℕ):ℤ)) c
    (by change (NativeRadixEvaluate.coefficient w d).eval v+w.eval v*(0+1)≤_;rw [atrow,Nat.mul_one])
    (by omega) (fun j=>by simpa only [Int.cast_neg,Int.cast_natCast] using coeffs j) rowdata
  have words:∀t<ell.eval v,view two ((rowAt w d).eval v+w.eval v*t) (w.eval v)=encode (w.eval v)
      (evalDigits ((2^b.eval v:ℕ):ℤ) ((List.range (e.eval v)).map (c t)):Word (w.eval v)):=by
    intro t ht
    have r:=rows_.2 t ht 0
    simpa only [Term.eval,Nat.zero_add,Nat.mul_one,Fin.val_zero,Nat.mul_zero,Nat.add_zero,NativeRadixEvaluate.linear_modulus] using r
  have last_:=NativeRadixEvaluate.computed (b.times D) w (rowAt w d) ell (nextAt w ell d) v two
    (fun t=>evalDigits ((2^b.eval v:ℕ):ℤ) ((List.range (e.eval v)).map (c t)))
    (by simp only [nextAt,Term.plus,Term.eval,Bin.eval,Term.times_value];exact le_rfl) words
  have place:(nextAt w ell d).eval v=(rowAt w d).eval v+w.eval v*ell.eval v:=by
    simp only [nextAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  simp only [program,Family.rows,rows_append]
  refine ⟨?_,?_⟩
  · simpa only [Term.times_value] using last_.1
  · intro j hj
    exact (last_.2 j (by omega)).trans ((rows_.1 j (by omega)).trans (prepared.2 j hj))

end Paper7.NativeBivariateEvaluate
#print axioms Paper7.NativeBivariateEvaluate.computed
