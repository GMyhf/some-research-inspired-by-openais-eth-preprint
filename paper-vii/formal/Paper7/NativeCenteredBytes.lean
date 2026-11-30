import Paper7.NativeCenteredArithmetic
import Paper7.NativeSignedChoiceFile
import Paper7.NativeCRTMergeFile

namespace Paper7.NativeCenteredBytes
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def arithmeticAt (b w:Term k):Term k:=(b.plus w).plus w
def flagAt (b w:Term k):Term k:=NativeCenteredArithmetic.flagAt (arithmeticAt b w) w
def resultAt (b w:Term k):Term k:=(flagAt b w).plus (.constant 3)
def family (b w ma xa:Term k):Family k:=
  .seq (NativeBinaryReverse.code w ma b)
    (.seq (NativeBinaryReverse.code w xa (b.plus w))
      (.seq (NativeCenteredArithmetic.family (arithmeticAt b w) w b (b.plus w))
        (NativeSignedChoiceFile.family w (b.plus w)
          (NativeCenteredArithmetic.differenceAt (arithmeticAt b w) w) (flagAt b w) (resultAt b w))))

def negative (M X:ℕ):Bool:=!decide (2*X<M)
def magnitude (M X:ℕ):ℕ:=if 2*X<M then X else M-X
def file (w M X:ℕ):List Bool:=negative M X::NativeCRTMergeFile.padded w (magnitude M X)

theorem computed (b w ma xa:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X:ℕ)
    (small:X<M) (room:M<2^(w.eval v))
    (mf:ma.eval v+w.eval v≤b.eval v) (xf:xa.eval v+w.eval v≤b.eval v)
    (mw:view mem (ma.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) M)
    (xw:view mem (xa.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) X):
    let out:=rows 0 mem ((family b w ma xa).rows v)
    view out ((resultAt b w).eval v) (w.eval v+1)=file (w.eval v) M X ∧
      ∀j:ℕ,j<b.eval v→ out j=mem j:=by
  let m1:=rows 0 mem ((NativeBinaryReverse.code w ma b).rows v)
  let m2:=rows 0 m1 ((NativeBinaryReverse.code w xa (b.plus w)).rows v)
  let m3:=rows 0 m2 ((NativeCenteredArithmetic.family (arithmeticAt b w) w b (b.plus w)).rows v)
  have aval:(arithmeticAt b w).eval v=b.eval v+w.eval v+w.eval v:=rfl
  have dval:(NativeCenteredArithmetic.differenceAt (arithmeticAt b w) w).eval v=
      (arithmeticAt b w).eval v+w.eval v:=rfl
  have fval:(flagAt b w).eval v=(arithmeticAt b w).eval v+w.eval v+w.eval v+4:=rfl
  have oval:(resultAt b w).eval v=(flagAt b w).eval v+3:=rfl
  have one:=NativeBinaryReverse.reversed w ma b v mem mf
  have M1:view m1 (b.eval v) (w.eval v)=BitStream.low (w.eval v) M []:=by
    rw [one.1,mw,NativeCRTMergeFile.padded,List.reverse_reverse]
  have X1:view m1 (xa.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) X:=
    (below_view mem m1 (b.eval v) _ _ one.2 xf).trans xw
  have two:=NativeBinaryReverse.reversed w xa (b.plus w) v m1 (by change xa.eval v+w.eval v≤b.eval v+w.eval v;omega)
  have X2:view m2 ((b.plus w).eval v) (w.eval v)=BitStream.low (w.eval v) X []:=by
    rw [two.1,X1,NativeCRTMergeFile.padded,List.reverse_reverse]
  have M2:view m2 (b.eval v) (w.eval v)=BitStream.low (w.eval v) M []:=
    (below_view m1 m2 ((b.plus w).eval v) _ _ two.2 le_rfl).trans M1
  have three:=NativeCenteredArithmetic.computed (arithmeticAt b w) w b (b.plus w) v m2 M X small room
    (by omega) (by change b.eval v+w.eval v+w.eval v≤_;exact aval.symm.le) M2 X2
  have X3:view m3 ((b.plus w).eval v) (w.eval v)=BitStream.low (w.eval v) X []:=
    (below_view m2 m3 ((arithmeticAt b w).eval v) _ _ three.2.2
      (by change b.eval v+w.eval v+w.eval v≤_;exact aval.symm.le)).trans X2
  have four:=NativeSignedChoiceFile.computed w (b.plus w)
    (NativeCenteredArithmetic.differenceAt (arithmeticAt b w) w) (flagAt b w) (resultAt b w) v m3 X (M-X)
    (by change b.eval v+w.eval v+w.eval v≤_;omega) (by omega) (by omega) X3 three.1
  have flag_:m3 ((flagAt b w).eval v)=decide (2*X<M):=three.2.1
  rw [flag_] at four
  have chosen:(if decide (2*X<M) then X else M-X)=magnitude M X:=by simp only [magnitude,decide_eq_true_eq]
  rw [chosen] at four
  dsimp only
  simp only [family,Family.rows,rows_append]
  refine ⟨four.1,?_⟩
  intro j hj
  exact (four.2 j (by omega)).trans ((three.2.2 j (by omega)).trans
    ((two.2 j (by change j<b.eval v+w.eval v;omega)).trans (one.2 j hj)))

theorem canonical_file (w M X:ℕ) (small:X<M):
    file w M X=NativeJetInteger.sign (NativeIntegerCRT.centered M X)::
      NativeCRTMergeFile.padded w (NativeIntegerCRT.centered M X).natAbs:=by
  by_cases low:2*X<M
  · simp [file,negative,magnitude,NativeIntegerCRT.centered,NativeJetInteger.sign,low]
  · have pos:0<M-X:=by omega
    have centered:NativeIntegerCRT.centered M X=-((M-X:ℕ):ℤ):=by
      rw [NativeIntegerCRT.centered,if_neg low,Int.ofNat_sub small.le]
      ring
    rw [centered]
    simp [file,negative,magnitude,NativeJetInteger.sign,low,pos]

end Paper7.NativeCenteredBytes
#print axioms Paper7.NativeCenteredBytes.computed
#print axioms Paper7.NativeCenteredBytes.canonical_file
