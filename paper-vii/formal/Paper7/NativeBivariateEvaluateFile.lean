import Paper7.NativeBivariateEvaluate
import Paper7.NativeSignedOutput
import Paper7.NativeBivariateEntry

namespace Paper7.NativeBivariateEvaluate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeComplexity.IntegerWeightCode

def rawFile (k e ell:ℕ) (c:ℕ→ℕ→ℤ):List Bool:=NativeMoment.blocks (e*ell)
  (fun j=>encode (k+1) (c (j/e) (j%e):Word (k+1)))
def params (b D e ell k:ℕ):Fin 5→ℕ:=![b,D,e,ell,k]
def wT:Term 5:=(.var 4:Term 5).plus (.constant 1)
def endT:Term 5:=(wT.times (.var 2)).times (.var 3)
def valueT:Term 5:=answer wT (.var 3) endT
def signedT:Term 5:=valueT.plus wT
def resultT:Term 5:=NativeSignedOutput.output (.var 4) signedT
def resultLength:Term 5:=(.var 4:Term 5).plus (.constant 2)
@[irreducible] def routine:Family 5:=
  .seq (program (.var 0) wT (.var 1) (.var 2) (.var 3) (.constant 0) endT)
    (NativeSignedOutput.family (.var 4) valueT signedT)
def source (b D e ell k:ℕ) (c:ℕ→ℕ→ℤ):Input:=
  RawFamily.binarySource (by decide:5≤252) (params b D e ell k) (rawFile k e ell c)
def value (b D e ell:ℕ) (c:ℕ→ℕ→ℤ):ℤ:=
  evalDigits ((2^(b*D):ℕ):ℤ) ((List.range ell).map
    (fun t=>evalDigits ((2^b:ℕ):ℤ) ((List.range e).map (c t))))
def resultFile (k:ℕ) (z:ℤ):List Bool:=PermissionDivisionSign.neg z::(BitStream.low (k+1) z.natAbs []).reverse

theorem raw_words (k e ell:ℕ) (c:ℕ→ℕ→ℤ) (t i:ℕ) (ht:t<ell) (hi:i<e):
    view (memory (rawFile k e ell c)) (((k+1)*e)*t+(k+1)*i) (k+1)=
      encode (k+1) (c t i:Word (k+1)):=by
  have pos:0<e:=by omega
  have bound:e*t+i<e*ell:=by
    have h:=Nat.mul_le_mul_left e ht
    rw [Nat.mul_succ] at h
    omega
  have h:=NativeMoment.blocks_field (k+1) (e*ell) 0 (e*t+i)
    (fun j=>encode (k+1) (c (j/e) (j%e):Word (k+1)))
    (fun _=>encode_length _) (memory (rawFile k e ell c)) bound (memory_view _)
  dsimp only at h
  rw [Nat.add_comm (e*t) i,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hi,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] at h
  simpa only [Nat.zero_add,Nat.mul_add,Nat.mul_assoc,Nat.add_comm] using h

theorem routine_value (b D e ell k:ℕ) (c:ℕ→ℕ→ℤ) (small:(value b D e ell c).natAbs<2^k):
    view (rows 0 (memory (rawFile k e ell c)) (routine.rows (params b D e ell k)))
      (resultT.eval (params b D e ell k)) (resultLength.eval (params b D e ell k))=
        resultFile k (value b D e ell c):=by
  let v:=params b D e ell k
  let m:=memory (rawFile k e ell c)
  let now:=rows 0 m ((program (.var 0) wT (.var 1) (.var 2) (.var 3) (.constant 0) endT).rows v)
  have wv:wT.eval v=k+1:=by simp only [wT,v,params,Term.plus,Term.eval,Bin.eval,Matrix.cons_val]
  have ev:endT.eval v=((k+1)*e)*ell:=by
    rw [endT,Term.times_value,Term.times_value,wv]
    rfl
  have r:=computed (.var 0:Term 5) wT (.var 1) (.var 2) (.var 3) (.constant 0) endT v m c
  rw [wv,ev] at r
  simp only [v,params,Term.eval,Matrix.cons_val,Nat.zero_add] at r
  have raw:=r le_rfl (fun t ht i hi=>raw_words k e ell c t i ht hi)
  have run_:=NativeSignedOutput.computed (.var 4:Term 5) valueT signedT v now (value b D e ell c)
    small (by change valueT.eval v+(k+1)≤valueT.eval v+wT.eval v;rw [wv]) raw.1
  have lenv:resultLength.eval v=(k+1)+1:=by
    simp only [resultLength,Term.plus,Term.eval,Bin.eval,v,params,Matrix.cons_val]
  rw [routine,Family.rows,rows_append,lenv]
  exact run_.1

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A d:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^d) ∧
      ∀b U e ell k:ℕ,∀c:ℕ→ℕ→ℤ,(value b U e ell c).natAbs<2^k→
      Fields.bits (f (source b U e ell k c))=resultFile k (value b U e ell c):=by
  obtain ⟨D,o,f,A,d,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) resultT resultLength
  exact ⟨D,o,f,A,d,run_,fun b U e ell k c small=>(out (params b U e ell k) _).trans
    (routine_value b U e ell k c small)⟩

end Paper7.NativeBivariateEvaluate
#print axioms Paper7.NativeBivariateEvaluate.ordinary
