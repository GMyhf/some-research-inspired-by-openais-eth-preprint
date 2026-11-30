import Paper7.QuantumPrimePostFile
import Paper7.QuantumCoordinateWidthFile

/-! Recover the centered integer in every returned physical word. The same
ordinary reader converts the marginal to the sampler's signed word size. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumKernelRequest QuantumKernelRadix NativeMonicHorner NativeDfsControl.Files
open FinitePrecision QuantumMassStage
def signedWidth (s:Bool) (i:Source):=radix s i+length_ s i*2+1
theorem signed_width (s:Bool) (i:Source):signedWidth s i+1=wordWidth s i:=rfl
theorem actual_reduction (s:Bool) (i:Source):
    reduce QuantumPolynomial.monic ((List.range (length_ s i)).map (QuantumKernelRadix.poly s i).coeff)=result s i:=by
  cases s with
  | false=>exact QuantumPolynomial.recovered i.gs i.x i.z _ (degree_ false i)
  | true=>
    obtain ⟨ec,ed,_⟩:=QuantumMarginal.original i.gs i.x i.z i.J
    apply (QuantumDoubledPolynomial.coordinates i.gs i.x i.z i.J _ (degree_ true i)).trans
    funext j;fin_cases j <;>first | rfl | exact ec | exact ed
theorem monic_small (j:Fin 4):(QuantumPolynomial.monic j).natAbs≤2^0:=by fin_cases j <;>decide
theorem fits_word (s:Bool) (i:Source) (j:Fin 4):(result s i j).natAbs<2^(signedWidth s i):=by
  let c:=(QuantumKernelRadix.poly s i).coeff
  have h:=binary_bound QuantumPolynomial.monic 0 (radix s i) monic_small ((List.range (length_ s i)).map c) (by
    intro z mem;obtain ⟨a,_,rfl⟩:=List.mem_map.mp mem;exact (digits_ s i a).le) j
  rw [show reduce QuantumPolynomial.monic ((List.range (length_ s i)).map c)=result s i from actual_reduction s i,List.length_map,List.length_range] at h
  exact h
theorem centered (s:Bool) (i:Source) (j:Fin 4):
    NativeIntegerCRT.centered (2^(wordWidth s i)) ((result s i j:Word (wordWidth s i)).val)=result s i j:=by
  have h:=exact_coordinate QuantumPolynomial.monic (radix s i) 0 (length_ s i) (QuantumKernelRadix.poly s i).coeff monic_small
    (fun a _=>(digits_ s i a).le) j
  rw [actual_reduction] at h;exact h
def decoded (i:Source):=pair i.source (answerFile true i)
theorem cached:Prints decoded (fun i=>nums (QuantumTrialSource.budget i.gs+1) (QuantumMarginal.two i.gs i.x i.z i.J)):=by
  let src:=copy decoded
  let cap:=(src.first.second.then_ QuantumMassStage.public_.1).tallyAdd (constant decoded (tally 1))
  let width:=cap.tallyAdd (constant decoded (tally 1))
  have old:Prints decoded (fun i=>tally (signedWidth true i)):=
    src.second.first.then_ (predecessor (signedWidth true))
  have rr:Prints decoded (fun i=>coefficients (signedWidth true i+1) 3 (result true i)):=src.second.second.second
  have reduced_:=QuantumCoordinateWidth.computed decoded (signedWidth true) (fun i=>QuantumTrialSource.budget i.gs+1+1) (result true) old width rr (fits_word true)
  exact cap.both reduced_
#print axioms centered
#print axioms cached
end Paper7.QuantumPrimeRoot
end
