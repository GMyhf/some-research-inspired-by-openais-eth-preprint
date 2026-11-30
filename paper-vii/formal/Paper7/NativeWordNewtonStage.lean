import Paper7.NativeDeterminantWord
import Paper7.NativeRationalCandidateRound
import Paper7.WordSimulationInverse

namespace Paper7.NativeWordNewton
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def correction (w d:Term h):Term h:=NativeDeterminantWord.output w d
def multiplyAt (w d:Term h):Term h:=((correction w d).plus w).plus (.constant 4)
def output (w d:Term h):Term h:=NativeAffineWord.resultAt w (multiplyAt w d)
def stage (w u y two one zero d:Term h):Family h:=
  .seq (NativeDeterminantWord.program w two one u y d)
    (.seq (NativeAffineWord.program w y (correction w d) zero (multiplyAt w d))
      (copyTemplate w (output w d) y))

theorem affine_later (w d:Term h) (v:Fin h→ℕ):d.eval v≤(NativeAffineWord.resultAt w d).eval v:=by
  simp only [NativeAffineWord.resultAt,NativeAffineWord.carry,NativeAffineWord.productAt,
    Term.plus,Term.eval,Bin.eval,acc_term]
  unfold acc
  omega

theorem stage_value (w u y two one zero d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (U Y:Word (w.eval v))
    (uf:u.eval v+w.eval v≤y.eval v) (tf:two.eval v+w.eval v≤y.eval v)
    (of:one.eval v+w.eval v≤y.eval v) (zf:zero.eval v+w.eval v≤y.eval v)
    (yf:y.eval v+w.eval v≤d.eval v)
    (ub:view m (u.eval v) (w.eval v)=encode (w.eval v) U)
    (yb:view m (y.eval v) (w.eval v)=encode (w.eval v) Y)
    (tb:view m (two.eval v) (w.eval v)=encode (w.eval v) 2)
    (ob:view m (one.eval v) (w.eval v)=encode (w.eval v) 1)
    (zb:view m (zero.eval v) (w.eval v)=encode (w.eval v) 0):
    let out:=rows 0 m ((stage w u y two one zero d).rows v)
    (∀i:ℕ,i<y.eval v → out i=m i) ∧
      view out (y.eval v) (w.eval v)=encode (w.eval v) (Y*(2-U*Y)):=by
  let s1:=rows 0 m ((NativeDeterminantWord.program w two one u y d).rows v)
  let s2:=rows 0 s1 ((NativeAffineWord.program w y (correction w d) zero (multiplyAt w d)).rows v)
  have lower:d.eval v≤(correction w d).eval v:=NativeRationalCandidateRound.later w d v
  have mv:(multiplyAt w d).eval v=(correction w d).eval v+w.eval v+4:=rfl
  have ov:(multiplyAt w d).eval v≤(output w d).eval v:=affine_later w (multiplyAt w d) v
  have first:=NativeDeterminantWord.computed w two one u y d v m 2 1 U Y
    (by omega) (by omega) (by omega) yf tb ob ub yb
  have corr:view s1 ((correction w d).eval v) (w.eval v)=encode (w.eval v) (2-U*Y):=by
    simpa only [mul_one] using first.1
  have ynow:view s1 (y.eval v) (w.eval v)=encode (w.eval v) Y:=
    (below_view m s1 (d.eval v) _ _ first.2 yf).trans yb
  have znow:view s1 (zero.eval v) (w.eval v)=encode (w.eval v) 0:=
    (below_view m s1 (d.eval v) _ _ first.2 (by omega)).trans zb
  have second:=NativeAffineWord.computed w y (correction w d) zero (multiplyAt w d) v s1 Y (2-U*Y) 0
    (by omega) (by omega) (by omega) ynow corr znow
  have answer:view s2 ((output w d).eval v) (w.eval v)=encode (w.eval v) (Y*(2-U*Y)):=by
    simpa only [add_zero] using second.1
  simp only [stage,Family.rows,rows_append,copy_template]
  exact ⟨fun i hi=>(copy_other _ _ _ _ s2 (Or.inl hi)).trans
      ((second.2 i (by omega)).trans (first.2 i (by omega))),
    (copy_value _ _ _ s2 (Or.inr (by omega))).trans answer⟩

end Paper7.NativeWordNewton
#print axioms Paper7.NativeWordNewton.stage_value
