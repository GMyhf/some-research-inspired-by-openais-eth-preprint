import Paper7.QuantumPrimePostFile
import Paper7.NativeDfsFileCallback

/-! Execute the actual integer contraction on the generated D2 file and
then the actual radix/Horner return on the original input archive. The
surrounding time and all surrounding work space are polynomial in the
original gate file alone. The contraction time and space stay separate. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open NativeDfsControl NativeDfsControl.Files QuantumKernelRequest
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl
open CircuitBlocks.Boundary.Monomial
def originalRequest (s:Bool) (i:Source):=Fields.bits (Batch.original (B s i) (edges s i) (lefts s i) (rights s i) i.source)
def integerAnswer (s:Bool) (i:Source):=NativeCRTIntegerFile.file (B s i) (answer s i)
theorem integer_length (s:Bool) (i:Source):(integerAnswer s i).length=NativeIntegerCRT.width (B s i)+1:=by
  simp [integerAnswer,NativeCRTIntegerFile.file,NativeCRTMergeFile.padded,BitStream.low_length]
theorem answer_bound (s:Bool):∃C e:ℕ,∀i:Source,(integerAnswer s i).length≤C*(i.source.length+1)^e:=by
  obtain ⟨A,a,bound⟩:=((dims_ s).2.2.successor).computes.size_bound
  refine ⟨A,a,fun i=>?_⟩
  simpa only [integer_length,tally,List.length_replicate] using bound i
theorem original_call (s:Bool) (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(i:Source) (t W:ℕ),
      FileCall.Returns D d (Fields.word (originalRequest s i)) (Fields.word (integerAnswer s i)) t W →
      let P:=C*(i.source.length+1)^e
      ∃u≤P+t,FileCall.Returns Z o (Fields.word i.source) (Fields.word (answerFile s i)) u (P+W):=by
  let input:=QuantumMeasuredParameters.Input.source
  let back:=fun i:Source=>pair (integerAnswer s i) i.source
  let flipped:=(copy back).second.both (copy back).first
  have restored:Prints back (answerFile s):=flipped.then_ (output s)
  obtain ⟨Z,o,A,a,run_⟩:=callback (outer s) restored D d
  obtain ⟨B0,b,bound⟩:=answer_bound s
  have polynomial:PolyBound (fun n=>A*(n+B0*(n+1)^b+1)^a):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=polynomial
  refine ⟨Z,o,C,e,?_⟩
  intro i t W ok
  obtain ⟨u,fee,ret⟩:=run_ i t W ok
  let n:=i.source.length
  have l:(integerAnswer s i).length≤B0*(n+1)^b:=bound i
  have h:A*(n+(integerAnswer s i).length+1)^a≤C*(n+1)^e:=
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) a)).trans (pay n)
  exact ⟨u,fee.trans (Nat.add_le_add_right h t),space_mono ret (Nat.add_le_add_right h W)⟩
#print axioms original_call
end Paper7.QuantumPrimeRoot
end
