import Paper7.AlgebraPermissionGaussianSignedWord
import Paper7.NativeBinaryMux
import Paper7.NativeBinarySubtractTemplate
import Paper7.NativeBinaryMapTemplate

/-! Conditionally negate a full residue word in RAM. Real zeroing,
complement-and-carry subtraction, and a bit-controlled multiplexor
are printed at explicit offsets beyond the preserved source bank. -/
namespace Paper7.PermissionGaussianNegate
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def scratch (w d:ℕ):=d+3*w
def mux (w d:ℕ):=scratch w d+4
def out (w d:ℕ):=mux w d+2*w
def end_ (w d:ℕ):=out w d+w
def code_ (w a flag d:ℕ):List Row:=
  zeroRows w d++subRows w d a (d+w) (scratch w d)++muxRows w (d+2*w) a flag (mux w d)

def mT (w d:Term k):=(d.plus ((Term.constant 3).times w)).plus (.constant 4)
def oT (w d:Term k):=(mT w d).plus ((Term.constant 2).times w)
def endT (w d:Term k):=(oT w d).plus w
def emit (w a flag d:Term k):Family k:=
  .seq (zeroTemplate w d) (.seq (subTemplate w d a (d.plus w) (d.plus ((Term.constant 3).times w)))
    (muxTemplate w (d.plus ((Term.constant 2).times w)) a flag (mT w d)))

theorem printed (w a flag d:Term k) (v:Fin k→ℕ):(emit w a flag d).rows v=
    code_ (w.eval v) (a.eval v) (flag.eval v) (d.eval v):=by
  simp only [emit,Family.rows,zero_template,sub_template,mux_template,code_,scratch,mux,mT,Term.plus,
    Term.times_value,Term.eval,Bin.eval,List.append_assoc]

theorem before (w a flag d:ℕ) (m:ℤ→Bool) (i:ℕ) (hi:i<d):
    rows 0 m (code_ w a flag d) i=m i:=by
  simp only [code_,rows_append]
  rw [mux_old _ _ _ _ _ _ i (by unfold mux scratch;omega),
    sub_old w d a (d+w) (scratch w d) _ le_rfl (by unfold scratch;omega) i (by omega)]
  exact map_old w _ _ d _ m i hi

theorem word (w a flag d:ℕ) (m:ℤ→Bool) (x:Word w) (ha:a+w≤d) (hf:flag<d)
    (v:view m a w=encode w x):
    view (rows 0 m (code_ w a flag d)) (out w d) w=encode w (if m flag then -x else x):=by
  let old:=rows 0 m (zeroRows w d)
  let neg:=rows 0 old (subRows w d a (d+w) (scratch w d))
  have keep (i:ℕ) (hi:i<d):old i=m i:=map_old _ _ _ _ _ _ _ hi
  have keep' (i:ℕ) (hi:i<d):neg i=m i:=
    (sub_old w d a (d+w) (scratch w d) old le_rfl (by unfold scratch;omega) i (by omega)).trans (keep i hi)
  have n:view neg (d+2*w) w=encode w (-x):=by
    have z:view old d w=encode w (0:Word w):=by simpa [encode] using zero_value w d m
    have y:=word_sub w d a (d+w) (scratch w d) old 0 x le_rfl (by omega) (by unfold scratch;omega)
      z ((below_view m old d a w keep ha).trans v)
    simpa only [show d+w+w=d+2*w by omega,zero_sub] using y
  have select_:=mux_value w (d+2*w) a flag (mux w d) neg
    (by unfold mux scratch;omega) (by unfold mux scratch;omega) (by unfold mux scratch;omega)
  simp only [code_,rows_append,out]
  change view (rows 0 neg _) _ _=_
  rw [select_,n,(below_view m neg d a w keep' ha).trans v,keep' flag hf]
  cases m flag <;> rfl

theorem absolute (w a d:ℕ) (m:ℤ→Bool) (x:ℤ) (bound:x.natAbs<2^w) (fit:a+(w+1)≤d)
    (v:view m a (w+1)=encode (w+1) (x:Word (w+1))):
    view (rows 0 m (code_ (w+1) a (a+w) d)) (out (w+1) d) (w+1)=BitStream.low (w+1) x.natAbs []:=by
  rw [word (w+1) a (a+w) d m _ fit (by omega) v,
    PermissionGaussianSignedWord.memory_sign w a m x bound v,
    PermissionGaussianSignedWord.magnitude, encode_cast]

#print axioms printed
#print axioms word
#print axioms absolute
end Paper7.PermissionGaussianNegate
