import Paper7.QuadraticVerifierPhysicalSignedWord
import Paper7.NativeBinaryGateTemplate

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open FinitePrecision

def fieldAt (W base : Term k):=base.plus W
def arithmeticAt (W base : Term k):=(fieldAt W base).plus (.constant 4)
def accumulator (W N acc sign mag base : Term k):Family k:=
  let flags:=fieldAt W base;let core:=arithmeticAt W base
  .seq (materialize W N mag base) (.seq (writeOpcode sign flags) (.seq (NativeBinary.callTemplate W acc base acc flags core)
    (NativeBinary.copyTemplate W (NativeBinary.callOutputTerm W core) acc)))

theorem addition (W N acc sign mag base : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (c : F) (w : Power) (z : ℤ)
    (fits:acc.eval v+W.eval v≤base.eval v) (oldSign:sign.eval v<base.eval v) (s:old (sign.eval v)=Tape.bit c)
    (digits:Bits old (base.eval v) (mag.eval v) (N.eval v+1) w) (size:limited w (N.eval v))
    (previous:NativeBinary.view old (acc.eval v) (W.eval v)=NativeBinary.encode (W.eval v) (z:Word (W.eval v))):
    let m:=rows 0 old ((accumulator W N acc sign mag base).rows v)
    NativeBinary.view m (acc.eval v) (W.eval v)=NativeBinary.encode (W.eval v) ((z+QuadraticVerifier.phase c*amount w:ℤ):Word (W.eval v)) ∧
    ∀j<base.eval v,(j<acc.eval v ∨ acc.eval v+W.eval v≤j)→m j=old j:=by
  let L:=W.eval v;let b:=base.eval v;let a:=acc.eval v
  let flags:=fieldAt W base;let core:=arithmeticAt W base
  let m1:=rows 0 old ((materialize W N mag base).rows v)
  let m2:=rows 0 m1 ((writeOpcode sign flags).rows v)
  let rs:=NativeBinary.callRows L a b a (flags.eval v) (core.eval v)
  let m3:=rows 0 m2 rs;let outAddr:=NativeBinary.callOutput L (core.eval v)
  let m4:=rows 0 m3 (NativeBinary.copyRows L outAddr a)
  have f:flags.eval v=b+L:=rfl;have d:core.eval v=flags.eval v+4:=rfl
  have widen:b≤flags.eval v:=by rw [f];omega
  have coreLarge:b≤core.eval v:=by omega
  have read_:=materialized W N mag base v old w digits size
  have sign1:m1 (sign.eval v)=Tape.bit c:=(read_.2 _ oldSign).trans s
  have op:=opcode_value sign flags v m1 c (oldSign.trans_le widen) sign1
  have common (j : ℕ) (hj:j<b):m2 j=old j:=(op.2 _ (hj.trans_le widen)).trans (read_.2 _ hj)
  have ax:NativeBinary.view m2 a L=NativeBinary.encode L (z:Word L):=(NativeBinary.below_view old m2 b a L common fits).trans previous
  have number:NativeBinary.view m2 b L=NativeBinary.encode L ((natAmount w:ℕ):Word L):=
    (NativeBinary.below_view m1 m2 (flags.eval v) b L op.2 (by omega)).trans read_.1
  have bound:a+L≤core.eval v:=fits.trans coreLarge
  have call_:=NativeBinary.call_value L a b a (flags.eval v) (core.eval v) m2 (codeOp c) (z:Word L) (z:Word L) ((natAmount w:ℕ):Word L)
    bound (by omega) bound (by omega) ax number ax op.1
  rw [signed_cast] at call_
  have outBig:core.eval v≤outAddr:=by
    dsimp [outAddr,NativeBinary.callOutput,NativeBinary.selectedAt,NativeBinary.arithmeticEnd,NativeBinary.productAt,NativeBinary.acc];omega
  have disp:a+L≤outAddr:=bound.trans outBig
  have updated:NativeBinary.view m4 a L=NativeBinary.encode L ((z+QuadraticVerifier.phase c*amount w:ℤ):Word L):=
    (NativeBinary.copy_value L outAddr a m3 (Or.inr disp)).trans call_
  have preserved:∀j<b,(j<a ∨ a+L≤j)→m4 j=old j:=by
    intro j low outside
    exact (NativeBinary.copy_other L outAddr a j m3 outside).trans ((NativeBinary.call_old L a b a (flags.eval v) (core.eval v) m2
      bound (by omega) j (low.trans_le coreLarge)).trans (common j low))
  simpa only [accumulator,Family.rows,NativeBinary.call_template,NativeBinary.copy_template,NativeBinary.call_output_term,
    Flat.rows_append] using And.intro updated preserved

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.addition

