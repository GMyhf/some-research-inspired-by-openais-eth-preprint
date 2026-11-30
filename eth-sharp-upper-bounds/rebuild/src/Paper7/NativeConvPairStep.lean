import Paper7.NativeAffineWord
import Paper7.NativeRationalPair
import Paper7.NativeWordNonzero
import Paper7.NativeRadixEvaluate

namespace Paper7.NativeConvPairStep
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def flag (w d:Term h):Term h:=NativeWordNonzero.flag w d
def affineAt (w d:Term h):Term h:=(flag w d).plus (.constant 2)
def sumAt (w d:Term h):Term h:=NativeAffineWord.resultAt w (affineAt w d)
def oneAt (w d:Term h):Term h:=(sumAt w d).plus w
def firstMux (w d:Term h):Term h:=(oneAt w d).plus w
def numerator (w d:Term h):Term h:=(firstMux w d).plus ((.constant 2:Term h).times w)
def secondMux (w d:Term h):Term h:=(numerator w d).plus w
def denominator (w d:Term h):Term h:=(secondMux w d).plus ((.constant 2:Term h).times w)
def program (w q x y d:Term h):Family h:=
  .seq (NativeWordNonzero.program w x d)
    (.seq (NativeAffineWord.program w q x y (affineAt w d))
      (.seq (NativeRadixEvaluate.powerWord (.constant 0) w (oneAt w d))
        (.seq (muxTemplate w (sumAt w d) q (flag w d) (firstMux w d))
          (muxTemplate w x (oneAt w d) (flag w d) (secondMux w d)))))

theorem computed (w q x y d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (Q X Y:ℕ)
    (small:X<2^w.eval v)
    (qf:q.eval v+w.eval v≤d.eval v) (xf:x.eval v+w.eval v≤d.eval v) (yf:y.eval v+w.eval v≤d.eval v)
    (qb:view m (q.eval v) (w.eval v)=BitStream.low (w.eval v) Q [])
    (xb:view m (x.eval v) (w.eval v)=BitStream.low (w.eval v) X [])
    (yb:view m (y.eval v) (w.eval v)=BitStream.low (w.eval v) Y []):
    let out:=rows 0 m ((program w q x y d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧
      view out ((numerator w d).eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.convStep Q (X,Y)).1 [] ∧
      view out ((denominator w d).eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.convStep Q (X,Y)).2 []:=by
  let s1:=rows 0 m ((NativeWordNonzero.program w x d).rows v)
  let s2:=rows 0 s1 ((NativeAffineWord.program w q x y (affineAt w d)).rows v)
  let s3:=rows 0 s2 ((NativeRadixEvaluate.powerWord (.constant 0) w (oneAt w d)).rows v)
  let s4:=rows 0 s3 ((muxTemplate w (sumAt w d) q (flag w d) (firstMux w d)).rows v)
  have fv:(flag w d).eval v=d.eval v+w.eval v:=rfl
  have av:(affineAt w d).eval v=(flag w d).eval v+2:=rfl
  have lower:(affineAt w d).eval v≤(sumAt w d).eval v:=by
    simp only [sumAt,NativeAffineWord.resultAt,NativeAffineWord.carry,NativeAffineWord.productAt,Term.plus,Term.eval,Bin.eval]
    rw [acc_term]
    unfold acc
    omega
  have ov:(oneAt w d).eval v=(sumAt w d).eval v+w.eval v:=rfl
  have fm:(firstMux w d).eval v=(oneAt w d).eval v+w.eval v:=rfl
  have nv:(numerator w d).eval v=(firstMux w d).eval v+2*w.eval v:=by
    simp only [numerator,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have sm:(secondMux w d).eval v=(numerator w d).eval v+w.eval v:=rfl
  have dv:(denominator w d).eval v=(secondMux w d).eval v+2*w.eval v:=by
    simp only [denominator,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have nz:=NativeWordNonzero.computed w x d v m X small xf xb
  have fields (a:ℕ) (fits:a+w.eval v≤d.eval v):view s1 a (w.eval v)=view m a (w.eval v):=
    below_view m s1 (d.eval v) a (w.eval v) nz.2 fits
  have affine:=NativeAffineWord.computed w q x y (affineAt w d) v s1 (Q:Word (w.eval v)) (X:Word (w.eval v)) (Y:Word (w.eval v))
    (by omega) (by omega) (by omega)
    (by rw [encode_cast];exact (fields _ qf).trans qb)
    (by rw [encode_cast];exact (fields _ xf).trans xb)
    (by rw [encode_cast];exact (fields _ yf).trans yb)
  have sum_:view s2 ((sumAt w d).eval v) (w.eval v)=BitStream.low (w.eval v) (Q*X+Y) []:=by
    have h:=affine.1
    rw [←Nat.cast_mul,←Nat.cast_add,encode_cast] at h
    exact h
  have old2:∀j:ℕ,j<d.eval v → s2 j=m j:=fun j hj=>(affine.2 j (by omega)).trans (nz.2 j hj)
  have flag2:s2 ((flag w d).eval v)=decide (X≠0):=(affine.2 _ (by omega)).trans nz.1
  have one:=NativeRadixEvaluate.power_written (.constant 0:Term h) w (oneAt w d) v s2
  have sum3:view s3 ((sumAt w d).eval v) (w.eval v)=BitStream.low (w.eval v) (Q*X+Y) []:=
    (below_view s2 s3 ((oneAt w d).eval v) _ _ one.2 (by omega)).trans sum_
  have old3:∀j:ℕ,j<d.eval v → s3 j=m j:=fun j hj=>(one.2 j (by omega)).trans (old2 j hj)
  have q3:view s3 (q.eval v) (w.eval v)=BitStream.low (w.eval v) Q []:=
    (below_view m s3 (d.eval v) _ _ old3 qf).trans qb
  have flag3:s3 ((flag w d).eval v)=decide (X≠0):=(one.2 _ (by omega)).trans flag2
  have first:=mux_value (w.eval v) ((sumAt w d).eval v) (q.eval v) ((flag w d).eval v) ((firstMux w d).eval v) s3
    (by omega) (by omega) (by omega)
  rw [sum3,q3,flag3] at first
  have old4:∀j:ℕ,j<(firstMux w d).eval v → s4 j=s3 j:=by
    intro j hj
    dsimp only [s4]
    rw [mux_template]
    exact mux_old _ _ _ _ _ _ j hj
  have n4:view s4 ((numerator w d).eval v) (w.eval v)=
      (if decide (X≠0) then BitStream.low (w.eval v) (Q*X+Y) [] else BitStream.low (w.eval v) Q []):=by
    dsimp only [s4]
    rw [mux_template,nv]
    exact first
  have x4:view s4 (x.eval v) (w.eval v)=BitStream.low (w.eval v) X []:=
    (below_view s3 s4 ((firstMux w d).eval v) _ _ old4 (by omega)).trans
      ((below_view m s3 (d.eval v) _ _ old3 xf).trans xb)
  have o4:view s4 ((oneAt w d).eval v) (w.eval v)=BitStream.low (w.eval v) 1 []:=by
    have h:=(below_view s3 s4 ((firstMux w d).eval v) _ _ old4 (by omega)).trans one.1
    simpa only [Term.eval,pow_zero] using h
  have flag4:s4 ((flag w d).eval v)=decide (X≠0):=(old4 _ (by omega)).trans flag3
  have second:=mux_value (w.eval v) (x.eval v) ((oneAt w d).eval v) ((flag w d).eval v) ((secondMux w d).eval v) s4
    (by omega) (by omega) (by omega)
  rw [x4,o4,flag4] at second
  have run_:rows 0 m ((program w q x y d).rows v)=rows 0 s4 ((muxTemplate w x (oneAt w d) (flag w d) (secondMux w d)).rows v):=by
    simp only [s4,s3,s2,s1,program,Family.rows,rows_append]
  dsimp only
  rw [run_]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [mux_template]
    exact (mux_old _ _ _ _ ((secondMux w d).eval v) s4 j (by omega)).trans ((old4 j (by omega)).trans (old3 j hj))
  · have kept:∀j:ℕ,j<(secondMux w d).eval v → rows 0 s4 ((muxTemplate w x (oneAt w d) (flag w d) (secondMux w d)).rows v) j=s4 j:=by
      intro j hj
      rw [mux_template]
      exact mux_old _ _ _ _ _ _ j hj
    have h:=(below_view s4 _ ((secondMux w d).eval v) _ _ kept (by omega)).trans n4
    by_cases zero:X=0 <;>simpa [NativeRational.convStep,zero] using h
  · rw [mux_template,dv]
    by_cases zero:X=0 <;>simpa [NativeRational.convStep,zero] using second

end Paper7.NativeConvPairStep
#print axioms Paper7.NativeConvPairStep.computed
