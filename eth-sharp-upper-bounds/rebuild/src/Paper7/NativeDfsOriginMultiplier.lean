import Paper7.NativeDfsOriginSigned

/-! Direct physical evaluation of a signed Hermite row multiplier.
The denominator sign is read once at its true source location and
used on both integers before the bounded halving and Newton loops. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Signed
open NativeBinary FinitePrecision PermissionDivisionSign WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def limit (w d:Term h):Term h:=(result w d).plus w
def flag (den last:Term h):Term h:=den.plus last
def ratio (B w num ln den ld d:Term h):Family h:=
  let f:=flag den ld;let d₂:=limit w d;let d₃:=limit w d₂
  .seq (normalize num ln f w d) (.seq (normalize den ld f w d₂)
    (NativeRationalLocalProgram.program B w (result w d) (result w d₂) d₃))
def valueAt (w d:Term h):Term h:=NativeRationalLocalProgram.output w (limit w (limit w d))

theorem ratio_value (B w num ln den ld d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (A D:ℤ)
    (z:D≠0) (height:D.natAbs≤2^B.eval v) (wide_:B.eval v<w.eval v)
    (as_:A.natAbs<2^ln.eval v) (ds_:D.natAbs<2^ld.eval v)
    (na:num.eval v+(ln.eval v+1)≤d.eval v) (da:den.eval v+(ld.eval v+1)≤d.eval v)
    (nraw:view m (num.eval v) (ln.eval v+1)=encode _ (A:Word (ln.eval v+1)))
    (draw:view m (den.eval v) (ld.eval v+1)=encode _ (D:Word (ld.eval v+1))):
    let out:=rows 0 m ((ratio B w num ln den ld d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧ view out ((valueAt w d).eval v) (w.eval v)=
      encode _ (NativeRationalLocalProgram.value (w.eval v) (B.eval v) (oriented A D) D.natAbs):=by
  let f:=flag den ld;let d₂:=limit w d;let d₃:=limit w d₂;let W:=w.eval v
  let X:=rows 0 m ((normalize num ln f w d).rows v);let Y:=rows 0 X ((normalize den ld f w d₂).rows v)
  have fl:f.eval v=den.eval v+ld.eval v:=rfl
  have below:f.eval v<d.eval v:=by omega
  have high:m (f.eval v)=neg D:=PermissionGaussianSignedWord.memory_sign _ _ m D ds_ draw
  have stop₁:(result w d).eval v+W=d₂.eval v:=rfl
  have stop₂:(result w d₂).eval v+W=d₃.eval v:=rfl
  have near₁:d.eval v≤d₂.eval v:=(result_later w d v).trans (Nat.le_add_right ..)
  have near₂:d₂.eval v≤d₃.eval v:=(result_later w d₂ v).trans (Nat.le_add_right ..)
  have first_:=normalized num ln f w d v m A as_ na below nraw
  have denominator_:view X (den.eval v) (ld.eval v+1)=encode _ (D:Word (ld.eval v+1)):=
    (below_view m X (d.eval v) _ _ first_.1 da).trans draw
  have second_:=normalized den ld f w d₂ v X D ds_ (da.trans near₁) (below.trans_le near₁) denominator_
  have numXY:view Y ((result w d).eval v) W=encode _ (oriented A D:Word W):=by
    rw [(below_view X Y (d₂.eval v) _ _ second_.1 stop₁.le),first_.2,high]
    by_cases sign:D<0 <;>simp [W,oriented,neg,sign]
  have denomY:view Y ((result w d₂).eval v) W=BitStream.low W D.natAbs []:=by
    rw [second_.2,show X (f.eval v)=m (f.eval v) from first_.1 _ below,high,
      PermissionGaussianSignedWord.magnitude,encode_cast]
  have last_:=NativeRationalLocalProgram.canonical B w (result w d) (result w d₂) d₃ v Y
    (oriented A D) D.natAbs (Int.natAbs_pos.mpr z) height wide_ (stop₁.le.trans near₂) stop₂.le numXY denomY
  simp only [ratio,Family.rows,rows_append]
  exact ⟨fun i hi=>(last_.1 i (hi.trans_le (near₁.trans near₂))).trans
    ((second_.1 i (hi.trans_le near₁)).trans (first_.1 i hi)),last_.2⟩
end Paper7.NativeDfsOrigin.Signed
#print axioms Paper7.NativeDfsOrigin.Signed.ratio_value
