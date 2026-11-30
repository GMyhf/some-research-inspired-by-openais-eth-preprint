import Paper7.CircuitBlocksSupportOriginal
import Paper7.GlobalParityLengthAdvice
import Paper7.NativeAlgebraD2Post

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Support
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.Storage NativeBinary
open Monomial Monomial.SourceGraph CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] count Files.Prints

theorem any_bits {α:Type} (xs:α→Files.Word):Prints xs (fun x=>[decide (true∈xs x)]):=by
  have scan:=GlobalParityAdvice.any_file (fun x=>(xs x).length) (fun x=>(xs x).get)
  simpa only [List.ofFn_get,List.mem_iff_get] using scan

theorem positive_bits (w n:ℕ) (small:n<2^w):
    true∈(BitStream.low w n []).reverse↔0<n:=by
  rw [List.mem_reverse,low_digits,List.mem_ofFn]
  constructor
  · rintro ⟨i,on⟩
    by_contra no
    have zero:n=0:=by omega
    simp only [zero,Nat.zero_testBit,Bool.false_eq_true] at on
  · intro pos
    by_contra none
    push_neg at none
    have zero:n=0:=by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi:i<w
      · exact Bool.eq_false_iff.mpr (none ⟨i,hi⟩)
      · have bound:n<2^i:=small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt bound]
        rfl
    omega

theorem output_positive (x:Given):true∈outputFile x↔0<count x:=by
  have small:count x<2^(NativeIntegerCRT.width (budget x)):=by
    have strict:count x<2^(budget x):=(count_bound x).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self x.p.M))
    exact strict.trans_le (Nat.pow_le_pow_right (by decide) (NativeAlgebraD2.crt_room (budget x)))
  have positive:=positive_bits (NativeIntegerCRT.width (budget x)) (count x) small
  have sign_:NativeJetInteger.sign (count x:ℤ)=false:=decide_eq_false (not_lt_of_ge (Int.natCast_nonneg _))
  simpa only [outputFile,NativeCRTIntegerFile.file,sign_,Int.natAbs_natCast,List.mem_cons,Bool.true_eq_false,false_or,
    NativeCRTMergeFile.padded] using positive

def decision (x:Given):Files.Word:=[decide (0<count x)]

theorem reader:Prints outputFile decision:=by
  apply (any_bits outputFile).congr
  intro x
  apply congrArg (fun b:Bool=>[b])
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact output_positive x

set_option maxHeartbeats 1600000 in
theorem answer_size:Small Hybrid.Given.main (fun x=>(outputFile x).length):=by
  have original:Small Hybrid.Given.main (fun x=>x.source.length):=⟨26,2,original_length⟩
  have printed:Prints source (fun x=>tally (budget x)):=
    full_request.then_ ((Batch.Measured.field_ 0).reindex task)
  have bnd:Small Hybrid.Given.main budget:=by
    simpa only [tally,List.length_replicate] using original.written printed
  obtain ⟨A,e,room⟩:=bnd
  have poly:PolyBound (fun n=>(16*(A*(n+1)^e+2)^2+1)^2+2):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,b,pay⟩:=poly
  refine ⟨B,b,?_⟩
  intro x
  have width:NativeIntegerCRT.width (budget x)+1≤(16*(A*(x.main+1)^e+2)^2+1)^2+2:=by
    unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap
    have v:=Nat.pow_le_pow_left (Nat.add_le_add_right (room x) 2) 2
    have c:=Nat.add_le_add_right (Nat.mul_le_mul_left 16 v) 1
    have d:=Nat.pow_le_pow_left c 2
    omega
  have len:(outputFile x).length=NativeIntegerCRT.width (budget x)+1:=by
    simp only [outputFile,NativeCRTIntegerFile.file,List.length_cons,NativeCRTMergeFile.padded,
      List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  exact len.le.trans (width.trans (pay x.main))

end Paper7.CircuitBlocks.Boundary.Deployment.Support
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.reader
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.answer_size
