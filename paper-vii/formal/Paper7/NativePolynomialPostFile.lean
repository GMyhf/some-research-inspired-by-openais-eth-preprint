import Paper7.NativePolynomialPost

namespace Paper7.NativePolynomialPost
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeComplexity.IntegerWeightCode

def params (k w N n h:ℕ):Fin 5→ℕ:=![k,w,N,n,h]
def flagT:Term 5:=(Term.var 1).times ((Term.var 3).plus (.constant 1))
def magT:Term 5:=flagT.plus (.constant 1)
def dataEndT:Term 5:=magT.plus (.var 4)
def answerT:Term 5:=accAt (.var 0) (.var 1) (.var 2) dataEndT
def answerLength:Term 5:=(Term.var 1).times ((Term.var 3).plus (.constant 1))
@[irreducible] def routine:Family 5:=program (.var 0) (.var 1) (.var 2) (.var 3) (.constant 0) magT (.var 4) flagT dataEndT

def rawFile (w n h:ℕ) (c:Fin (n+1)→ℤ) (z:ℤ):List Bool:=
  NativeMonicHorner.coefficients w n c++(PermissionDivisionSign.neg z::(BitStream.low h z.natAbs []).reverse)
def source (k w N n h:ℕ) (c:Fin (n+1)→ℤ) (z:ℤ):Input:=
  RawFamily.binarySource (by decide:5≤252) (params k w N n h) (rawFile w n h c z)

theorem raw_words (w n h:ℕ) (c:Fin (n+1)→ℤ) (z:ℤ):
    let m:=memory (rawFile w n h c z)
    (∀j:Fin (n+1),view m (w*j.val) w=encode w (c j:Word w)) ∧
      m (w*(n+1):ℕ)=PermissionDivisionSign.neg z ∧
      view m (w*(n+1)+1) h=(BitStream.low h z.natAbs []).reverse:=by
  let xs:=NativeMonicHorner.coefficients w n c
  let ys:=PermissionDivisionSign.neg z::(BitStream.low h z.natAbs []).reverse
  let m:=memory (rawFile w n h c z)
  obtain ⟨left_,right_⟩:=view_split m 0 xs ys (memory_view _)
  have xlen:xs.length=w*(n+1):=by rw [NativeMonicHorner.coefficients_length,Nat.mul_comm]
  have ylen:ys.length=h+1:=by simp only [ys,List.length_cons,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  rw [Nat.zero_add,xlen,ylen,view] at right_
  have parts:=List.cons.inj right_
  refine ⟨?_,parts.1,parts.2⟩
  intro j
  have field:=NativeMoment.blocks_field w (n+1) 0 j.val (fun i=>encode w (NativeMonicHorner.extension c i:Word w))
    (fun _=>encode_length _) m j.isLt left_
  simpa only [Nat.zero_add,NativeMonicHorner.extension,dif_pos j.isLt] using field

theorem routine_value (k w N n h:ℕ) (c:Fin (n+1)→ℤ) (z:ℕ→ℤ)
    (bounds:∀j<N,(z j).natAbs<2^k)
    (size:(evalDigits ((2^(k+1):ℕ):ℤ) ((List.range N).map z)).natAbs<2^h):
    let x:=evalDigits ((2^(k+1):ℕ):ℤ) ((List.range N).map z)
    view (rows 0 (memory (rawFile w n h c x)) (routine.rows (params k w N n h)))
      (answerT.eval (params k w N n h)) (answerLength.eval (params k w N n h))=
        NativeMonicHorner.resultFile w n N c z:=by
  let x:=evalDigits ((2^(k+1):ℕ):ℤ) ((List.range N).map z)
  have raw:=raw_words w n h c x
  have flagv:flagT.eval (params k w N n h)=w*(n+1):=by
    simp only [flagT,Term.times_value,Term.plus,Term.eval,Bin.eval,params,Matrix.cons_val]
  have magv:magT.eval (params k w N n h)=w*(n+1)+1:=by
    simp only [magT,Term.plus,Term.eval,Bin.eval,flagv]
  have endv:dataEndT.eval (params k w N n h)=w*(n+1)+1+h:=by
    change magT.eval (params k w N n h)+h=_
    rw [magv]
  have lenv:answerLength.eval (params k w N n h)=(n+1)*w:=by
    simp only [answerLength,Term.times_value,Term.plus,Term.eval,Bin.eval,params,Matrix.cons_val]
    ring
  have result:=computed (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.constant 0) magT (.var 4) flagT dataEndT
    (params k w N n h) (memory (rawFile w n h c x)) c z
  simp only [flagv,magv,endv] at result
  simp only [Term.eval,params,Matrix.cons_val] at result
  have done_:=result bounds (by omega) le_rfl (by omega) size
    (fun j=>by simpa only [Nat.zero_add] using raw.1 j) raw.2.2 raw.2.1
  dsimp only
  rw [routine,lenv]
  dsimp only [NativeMonicHorner.resultFile,NativeMonicHorner.coefficients]
  apply NativeFixedBlocks.collected
  intro j hj
  simpa only [NativeMonicHorner.extension,dif_pos hj] using done_.2 ⟨j,hj⟩

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀k w N n h:ℕ,∀c:Fin (n+1)→ℤ,∀z:ℕ→ℤ,
        (∀j<N,(z j).natAbs<2^k)→
        (evalDigits ((2^(k+1):ℕ):ℤ) ((List.range N).map z)).natAbs<2^h→
        Fields.bits (f (source k w N n h c (evalDigits ((2^(k+1):ℕ):ℤ) ((List.range N).map z))))=
          NativeMonicHorner.resultFile w n N c z:=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) answerT answerLength
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro k w N n h c z bounds size
  exact (out (params k w N n h) _).trans (routine_value k w N n h c z bounds size)

end Paper7.NativePolynomialPost
#print axioms Paper7.NativePolynomialPost.ordinary
