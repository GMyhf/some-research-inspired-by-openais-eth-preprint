import Paper7.WilliamsIKWProtocolVerifier

/-! Under NEXP small circuits, every exponential-time deterministic
language has one actual Merlin verifier with perfect completeness on
every alphabet and prefix-local polynomially sparse obstruction boards. -/
noncomputable section
namespace Paper7.WilliamsIKW
open CircuitLanguages ReductionLanguages
theorem original_protocol (collapse:smallCircuits) {L:Language} (exp_:EXP L) : Nonempty (Protocol L) := by
  obtain ⟨P⟩:=Deployment.setup collapse exp_
  obtain ⟨S,rounds,_,yes,no⟩:=Transcript.ProtocolShape.implemented collapse P
  obtain ⟨V,actual⟩:=Deployment.Run.interface P
  refine ⟨⟨S,V,?_,?_⟩⟩
  · intro x win Q two
    obtain ⟨m,good⟩:=yes x win Q two
    exact ⟨m,fun r=>(actual S rounds x Q two m r).mpr (good r)⟩
  · intro x lose Q two m
    obtain ⟨B,size_,few,forced⟩:=no x lose Q two m
    exact ⟨B,size_,few,fun r pass=>forced r ((actual S rounds x Q two m r).mp pass)⟩
end Paper7.WilliamsIKW
#print axioms Paper7.WilliamsIKW.original_protocol

