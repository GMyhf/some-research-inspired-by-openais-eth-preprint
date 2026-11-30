import Paper7.NativeBivariatePost
import Paper7.NativePolynomialPostFile

namespace Paper7.NativeBivariatePost
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeComplexity.IntegerWeightCode

def params (k w U V n count h:ℕ):Fin 7→ℕ:=![k,w,U,V,n,count,h]
def flagT:Term 7:=(Term.var 1).times ((Term.var 4).plus (.constant 1))
def magT:Term 7:=flagT.plus (.constant 1)
def dataEndT:Term 7:=magT.plus (.var 6)
def answerT:Term 7:=NativePolynomialPost.accAt (.var 0) (.var 1) ((.var 2:Term 7).times (.var 3)) dataEndT
def answerLength:Term 7:=(.var 1:Term 7).times (((.var 4:Term 7).plus (.constant 1)).times (.var 5))
@[irreducible] def routine:Family 7:=program (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  (.constant 0) magT (.var 6) flagT dataEndT

def source (k w U V n count h:ℕ) (c:Fin (n+1)→ℤ) (x:ℤ):Input:=
  RawFamily.binarySource (by decide:7≤252) (params k w U V n count h) (NativePolynomialPost.rawFile w n h c x)
def resultFile (w U n count:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ):List Bool:=
  NativeMoment.blocks ((n+1)*count) (fun j=>encode w
    (NativeMonicHorner.reduce c ((List.range U).map (fun i=>z (U*(j/(n+1))+i)))
      ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩:Word w))

theorem routine_value (k w U V n count h:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ)
    (bounds:∀j<U*V,(z j).natAbs<2^k) (fit:count≤V)
    (size:(evalDigits ((2^(k+1):ℕ):ℤ) ((List.range (U*V)).map z)).natAbs<2^h):
    let x:=evalDigits ((2^(k+1):ℕ):ℤ) ((List.range (U*V)).map z)
    view (rows 0 (memory (NativePolynomialPost.rawFile w n h c x)) (routine.rows (params k w U V n count h)))
      (answerT.eval (params k w U V n count h)) (answerLength.eval (params k w U V n count h))=
        resultFile w U n count c z:=by
  let x:=evalDigits ((2^(k+1):ℕ):ℤ) ((List.range (U*V)).map z)
  have raw:=NativePolynomialPost.raw_words w n h c x
  have flagv:flagT.eval (params k w U V n count h)=w*(n+1):=by
    simp only [flagT,Term.times_value,Term.plus,Term.eval,Bin.eval,params,Matrix.cons_val]
  have magv:magT.eval (params k w U V n count h)=w*(n+1)+1:=by
    simp only [magT,Term.plus,Term.eval,Bin.eval,flagv]
  have endv:dataEndT.eval (params k w U V n count h)=w*(n+1)+1+h:=by
    change magT.eval (params k w U V n count h)+h=_
    rw [magv]
  have lenv:answerLength.eval (params k w U V n count h)=((n+1)*count)*w:=by
    simp only [answerLength,Term.times_value,Term.plus,Term.eval,Bin.eval,params,Matrix.cons_val]
    ring
  have result:=computed (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
    (.constant 0) magT (.var 6) flagT dataEndT
    (params k w U V n count h) (memory (NativePolynomialPost.rawFile w n h c x)) c z
  simp only [flagv,magv,endv] at result
  simp only [Term.eval,params,Matrix.cons_val] at result
  have done_:=result bounds fit (by omega) le_rfl (by omega) size
    (fun j=>by simpa only [Nat.zero_add] using raw.1 j) raw.2.2 raw.2.1
  dsimp only
  rw [routine,lenv]
  unfold resultFile
  apply NativeFixedBlocks.collected
  intro j hj
  have t:j/(n+1)<count:=(Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa only [Nat.mul_comm] using hj)
  have one:=done_.2 (j/(n+1)) t ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩
  have place:(w*(n+1))*(j/(n+1))+w*(j%(n+1))=w*j:=by
    rw [Nat.mul_assoc,←Nat.mul_add,Nat.div_add_mod]
  simpa only [Nat.add_assoc,place] using one

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀k w U V n count h:ℕ,∀c:Fin (n+1)→ℤ,∀z:ℕ→ℤ,
        (∀j<U*V,(z j).natAbs<2^k)→count≤V→
        (evalDigits ((2^(k+1):ℕ):ℤ) ((List.range (U*V)).map z)).natAbs<2^h→
        Fields.bits (f (source k w U V n count h c (evalDigits ((2^(k+1):ℕ):ℤ) ((List.range (U*V)).map z))))=
          resultFile w U n count c z:=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) answerT answerLength
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro k w U V n count h c z bounds fit size
  exact (out (params k w U V n count h) _).trans (routine_value k w U V n count h c z bounds fit size)

end Paper7.NativeBivariatePost
#print axioms Paper7.NativeBivariatePost.ordinary
