import Paper7.NativeCRTAllPrimes
import Paper7.NativeCRTIterationSigned
import Paper7.NativeCenteredBytes

/-! Entire original-cutoff CRT computation, including prime tests,
all binary register updates, centered sign recovery, and full output. -/
namespace Paper7.NativeCRTIntegerFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeCRTAllPrimes

def centerWork:Term 1:=(stateAt.plus widthT).plus widthT
def resultT:Term 1:=NativeCenteredBytes.resultAt centerWork widthT
@[irreducible] def routine:Family 1:=.seq NativeCRTAllPrimes.family
  (NativeCenteredBytes.family centerWork widthT stateAt (stateAt.plus widthT))
def source (B:ℕ) (r:ℕ→ℕ):Input:=RawFamily.binarySource (by decide:1≤252) (params B) (payload B r)
def file (B:ℕ) (z:ℤ):List Bool:=NativeJetInteger.sign z::NativeCRTMergeFile.padded (NativeIntegerCRT.width B) z.natAbs

set_option maxHeartbeats 1200000 in
theorem evaluated (B:ℕ) (z:ℤ) (r:ℕ→ℕ) (bound:z.natAbs≤2^B)
    (answers:∀q<NormalBarrier.Isolation.cap B+1,q.Prime→ q≠2→ r q=(z:ZMod q).val):
    view (rows 0 (memory (payload B r)) (routine.rows (params B)))
      (resultT.eval (params B)) (NativeIntegerCRT.width B+1)=file B z:=by
  let v:=params B
  have wv:widthT.eval v=NativeIntegerCRT.width B:=width_value B
  let mid:=rows 0 (memory (payload B r)) (NativeCRTAllPrimes.family.rows v)
  let N:=NormalBarrier.Isolation.cap B+1
  let M:=(NativeCRTIteration.state r N).1
  let X:=(NativeCRTIteration.state r N).2
  have smallAnswers:∀q<N,q.Prime→ q≠2→ r q<q:=by
    intro q hq qp qtwo
    letI:Fact q.Prime:=⟨qp⟩
    rw [answers q hq qp qtwo]
    exact ZMod.val_lt _
  have first_:=NativeCRTAllPrimes.computed B r smallAnswers
  have parts:=NativeCRTInitialState.parts mid (stateAt.eval v) (NativeIntegerCRT.width B) M X first_.1
  have small:X<M:=(NativeCRTIteration.complete r N smallAnswers).1
  have room:M<2^(widthT.eval v):=by
    rw [width_value]
    exact NativeCRTIteration.word_bound B N r le_rfl
  have space:centerWork.eval v=stateAt.eval v+widthT.eval v+widthT.eval v:=rfl
  have centered:=NativeCenteredBytes.computed centerWork widthT stateAt (stateAt.plus widthT) v mid M X small room
    (by omega) (by change stateAt.eval v+widthT.eval v+widthT.eval v≤_;exact space.symm.le)
    (by rw [wv];exact parts.1)
    (by change view mid (stateAt.eval v+widthT.eval v) (widthT.eval v)=_;rw [wv];exact parts.2)
  have exact_:=NativeCRTIteration.exact_integer B z r bound answers
  have target:NativeCenteredBytes.file (NativeIntegerCRT.width B) M X=file B z:=by
    rw [NativeCenteredBytes.canonical_file _ M X small]
    rw [exact_]
    rfl
  rw [width_value,target] at centered
  rw [routine,Family.rows,rows_append]
  exact centered.1

theorem source_length (B:ℕ) (r:ℕ→ℕ):
    (source B r).1=8*(B+(NormalBarrier.Isolation.cap B+1)*NativeIntegerCRT.width B+1):=by
  change (RawFamily.file (params B) (payload B r)).length*8=_
  simp only [RawFamily.file,RawFamily.header,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,Nat.zero_add,payload_length]
  change (B+(NormalBarrier.Isolation.cap B+1)*NativeIntegerCRT.width B+1)*8=_
  ring

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
      ∀B:ℕ,∀z:ℤ,∀r:ℕ→ℕ,z.natAbs≤2^B→
        (∀q<NormalBarrier.Isolation.cap B+1,q.Prime→ q≠2→ r q=(z:ZMod q).val)→
        Fields.bits (f (source B r))=file B z:=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide)
    resultT (widthT.plus (.constant 1))
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro B z r bound answers
  have first_:=out (params B) (payload B r)
  change Fields.bits (f (source B r))=
    view (rows 0 (memory (payload B r)) (routine.rows (params B))) (resultT.eval (params B))
      (widthT.eval (params B)+1) at first_
  rw [width_value] at first_
  exact first_.trans (evaluated B z r bound answers)

theorem original_clock (A e:ℕ):∃C d:ℕ,∀B:ℕ,∀r:ℕ→ℕ,
    A*((source B r).1+1)^e≤C*(B+1)^d:=by
  have p:PolyBound (fun B=>A*(8*(B+(NormalBarrier.Isolation.cap B+1)*NativeIntegerCRT.width B+1)+1)^e):=by
    unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,bound⟩:=p
  exact ⟨C,d,fun B r=>by rw [source_length];exact bound B⟩

end Paper7.NativeCRTIntegerFile
#print axioms Paper7.NativeCRTIntegerFile.ordinary
#print axioms Paper7.NativeCRTIntegerFile.original_clock
