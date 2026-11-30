import Paper7.UniversalPhysicalRelabel

namespace Paper7.UniversalPhysical
open SharedCircuit BitStream MvPolynomial

def universalSource (s:ℕ) : Source :=
  let t:=TruthToNand.ofTruth (UniversalGenerator.generated s).1
  ⟨(s+1)*UniversalCodec.width s+s,t.length,
    UniversalPadding.inputMap (SerializedBox.universalNames s) t.body,t.output⟩

theorem universal_source_value (s:ℕ) (x:Fin (universalSource s).inputs→Bool) :
    (universalSource s).value x=(UniversalOutput.verifier s).eval (x∘SerializedBox.universalNames s) := by
  change (UniversalPadding.inputMap _ _).run (BoolGate.interpret x) _=_
  rw [UniversalPadding.inputMap_value]
  change (TruthToNand.ofTruth (UniversalGenerator.generated s).1).body.run _
    (TruthToNand.ofTruth (UniversalGenerator.generated s).1).output=_
  rw [TruthToNand.circuit_correct,UniversalGenerator.generated_value]

theorem universal_source_function (s:ℕ) :
    (universalSource s).value=(fun x=>(UniversalOutput.verifier s).eval (x∘SerializedBox.universalNames s)) := by
  funext x
  exact universal_source_value s x

def unname {K:Type} [Zero K] [One K] (e:Constants K) (s:ℕ)
    (q:BitStream.File (RawGate (Fin (universalSource s).inputs×Bool))) :
    BitStream.File (RawGate (UniversalExecution.Input s×Bool)) :=
  ⟨q.1,replace e (fun z=>.inl ((SerializedBox.universalNames s).symm z.1,z.2)) q.2.1,q.2.2⟩

theorem universal_generator_value {K:Type} [Field K] (e:Constants K) (s:ℕ)
    (q:BitStream.File (RawGate (Fin (universalSource s).inputs×Bool)))
    (correct:polynomial e q.2.1 q.2.2=VerifierSoft.polynomial (R:=K) (universalSource s).value) :
    polynomial e (unname e s q).2.1 (unname e s q).2.2=(VerifierFamilies.E K).polynomial s := by
  change polynomial e (replace e _ q.2.1) q.2.2=_
  rw [projection_value,correct,universal_source_function]
  exact soft_relabel (SerializedBox.universalNames s) (UniversalOutput.verifier s).eval

theorem universal_generator_bytes {K:Type} [Zero K] [One K] (e:Constants K) (s:ℕ)
    (q:BitStream.File (RawGate (Fin (universalSource s).inputs×Bool))) :
    (file (Reader.universalNames s)).bits (unname e s q)=
      (file (targetNames (universalSource s))).bits q := by
  have h:=file_relabel e ((address (universalSource s).inputs).pair Codec.flag)
    ((SerializedBox.universalNames s).prodCongr (Equiv.refl Bool)) q
  refine (file_input_put _ _ ?_ (unname e s q)).trans h
  intro z tail
  rfl
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.universal_generator_value
#print axioms Paper7.UniversalPhysical.universal_generator_bytes
