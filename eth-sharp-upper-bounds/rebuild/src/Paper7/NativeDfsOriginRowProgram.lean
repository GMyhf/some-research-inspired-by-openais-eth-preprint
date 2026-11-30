import Paper7.NativeDfsOriginMultiplier
import Paper7.NativeDfsOriginVector

/-! From the two signed words of one generated Hermite row and one
complete nominal Taylor vector, update every coordinate of the live
origin accumulator. The scalar halving/Newton loop runs only once. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.WordRows
open NativeBinary FinitePrecision NativeRationalLocalProgram WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def boundAt (w d:Term h):Term h:=(Signed.valueAt w d).plus w
def program (B w n C num ln den ld src dst d:Term h):Family h:=
  .seq (Signed.ratio B w num ln den ld d) (vector n w C src (Signed.valueAt w d) dst (boundAt w d))

theorem value_late (w d:Term h) (v:Fin h→ℕ):d.eval v≤(Signed.valueAt w d).eval v:=by
  let a:=Signed.limit w d;let b:=Signed.limit w a
  have da:d.eval v≤a.eval v:=(Signed.result_later w d v).trans (Nat.le_add_right ..)
  have ab:a.eval v≤b.eval v:=(Signed.result_later w a v).trans (Nat.le_add_right ..)
  apply (da.trans ab).trans;change b.eval v≤(output w b).eval v
  simp only [output,finalAt,product,NativeRationalLocalProgram.productAt,zeroAt,inverseAt,invertAt,NativeWordNewton.accumulator,
    NativeAffineWord.resultAt,NativeAffineWord.carry,NativeAffineWord.productAt,acc_term,acc,Term.plus,Term.times_value,Term.eval,Bin.eval]
  omega

theorem row_value (B w n C num ln den ld src dst d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (A D:ℤ)
    (x:ℕ→Word (n.eval v)) (y:ℕ→Word (w.eval v)) (nz:D≠0) (height:D.natAbs≤2^B.eval v) (wide_:B.eval v<w.eval v)
    (as_:A.natAbs<2^ln.eval v) (ds_:D.natAbs<2^ld.eval v)
    (na:num.eval v+(ln.eval v+1)≤d.eval v) (da:den.eval v+(ld.eval v+1)≤d.eval v)
    (width:n.eval v≤w.eval v) (inputs:component (src.eval v) (n.eval v) (C.eval v)≤dst.eval v)
    (outputs:component (dst.eval v) (w.eval v) (C.eval v)≤d.eval v)
    (nraw:view m (num.eval v) (ln.eval v+1)=encode _ (A:Word (ln.eval v+1)))
    (draw:view m (den.eval v) (ld.eval v+1)=encode _ (D:Word (ld.eval v+1)))
    (raw:∀i<C.eval v,view m (component (src.eval v) (n.eval v) i) (n.eval v)=encode _ (x i))
    (old:∀i<C.eval v,view m (component (dst.eval v) (w.eval v) i) (w.eval v)=encode _ (y i)):
    let out:=rows 0 m ((program B w n C num ln den ld src dst d).rows v)
    let c:=value (w.eval v) (B.eval v) (oriented A D) D.natAbs
    (∀j:ℕ,j<d.eval v → (j < dst.eval v ∨ component (dst.eval v) (w.eval v) (C.eval v) ≤ j) → out j=m j) ∧
      ∀i<C.eval v,view out (component (dst.eval v) (w.eval v) i) (w.eval v)=encode _ (c*((x i).val:Word (w.eval v))+y i):=by
  let r:=Signed.ratio B w num ln den ld d;let s:=rows 0 m (r.rows v);let a:=Signed.valueAt w d
  let W:=w.eval v;let X:=src.eval v;let Y:=dst.eval v;let L:=C.eval v;let K:=n.eval v
  have ratio_:=Signed.ratio_value B w num ln den ld d v m A D nz height wide_ as_ ds_ na da nraw draw
  have lower:Y≤d.eval v:=(Nat.le_add_right Y _).trans outputs
  have bound:d.eval v≤a.eval v:=value_late w d v
  have comp:=vector_value n w C src a dst (boundAt w d) v s x y _ width inputs (outputs.trans bound) le_rfl
    (fun i hi=>(below_view m s (d.eval v) _ _ ratio_.1 ((end_cell X K i L hi).trans (inputs.trans lower))).trans (raw i hi))
    (fun i hi=>(below_view m s (d.eval v) _ _ ratio_.1 ((end_cell Y W i L hi).trans outputs)).trans (old i hi)) ratio_.2
  simp only [program,Family.rows,rows_append]
  exact ⟨fun j hj outside=>(comp.1 j (hj.trans_le (bound.trans (Nat.le_add_right ..))) outside).trans (ratio_.1 j hj),comp.2⟩
end Paper7.NativeDfsOrigin.WordRows
#print axioms Paper7.NativeDfsOrigin.WordRows.row_value
