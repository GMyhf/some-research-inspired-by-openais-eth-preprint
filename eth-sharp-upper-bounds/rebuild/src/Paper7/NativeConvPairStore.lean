import Paper7.NativeConvPairStep
import Paper7.NativeEuclidRound

namespace Paper7.NativeConvPairStep
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem later (w d:Term h) (v:Fin h→ℕ):
    d.eval v≤(numerator w d).eval v ∧ d.eval v≤(denominator w d).eval v:=by
  simp only [numerator,denominator,firstMux,secondMux,oneAt,sumAt,
    NativeAffineWord.resultAt,NativeAffineWord.carry,NativeAffineWord.productAt,
    affineAt,flag,NativeWordNonzero.flag,Term.plus,Term.eval,Bin.eval,Term.times_value,acc_term]
  unfold acc
  omega

def store (w q a d:Term h):Family h:=
  .seq (program w q a (a.plus w) d)
    (.seq (copyTemplate w (numerator w d) a)
      (copyTemplate w (denominator w d) (a.plus w)))

theorem stored (w q a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (Q X Y:ℕ)
    (small:X<2^w.eval v) (qf:q.eval v+w.eval v≤a.eval v)
    (space:a.eval v+2*w.eval v≤d.eval v)
    (qb:view m (q.eval v) (w.eval v)=BitStream.low (w.eval v) Q [])
    (xb:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) X [])
    (yb:view m (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) Y []):
    let out:=rows 0 m ((store w q a d).rows v)
    (∀j:ℕ,j<a.eval v → out j=m j) ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.convStep Q (X,Y)).1 [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.convStep Q (X,Y)).2 []:=by
  let mid:=rows 0 m ((program w q a (a.plus w) d).rows v)
  let next:=rows 0 mid (copyRows (w.eval v) ((numerator w d).eval v) (a.eval v))
  have lo:=later w d v
  have core:=computed w q a (a.plus w) d v m Q X Y small (by omega) (by omega)
    (by change a.eval v+w.eval v+w.eval v≤_;omega) qb xb yb
  have first:view next (a.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.convStep Q (X,Y)).1 []:=
    (copy_value _ _ _ mid (Or.inr (by omega))).trans core.2.1
  have second:view next ((denominator w d).eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.convStep Q (X,Y)).2 []:=
    (NativeEuclidRound.copied_else _ _ _ _ _ mid (Or.inr (by omega))).trans core.2.2
  simp only [store,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    exact (copy_other _ _ _ _ next (Or.inl (by omega))).trans
      ((copy_other _ _ _ _ mid (Or.inl hj)).trans (core.1 j (by omega)))
  · exact (NativeEuclidRound.copied_else _ _ _ _ _ next (Or.inl le_rfl)).trans first
  · exact (copy_value _ _ _ next (Or.inr (by omega))).trans second

end Paper7.NativeConvPairStep
#print axioms Paper7.NativeConvPairStep.stored
