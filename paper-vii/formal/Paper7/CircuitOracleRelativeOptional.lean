import Paper7.CircuitOracleRelativeCompression
import Paper7.CircuitOracleRelativeLocal

/-! Optional decoders explicitly reject malformed words in every oracle world. -/
namespace Paper7.CircuitLanguages.Relativized.Complexity.Decoded
open Preparation ReductionLanguages

theorem valid (R : Decoder.Optional.Reader) (L : Language) (mem : Complexity.NP A L) :
    Complexity.NP A (Decoder.Optional.language R L) := by
  open Decoder.Optional in
  by_cases no : ∃z,¬L z
  · obtain ⟨fallback,bad⟩:=no
    obtain ⟨U,eq⟩:=extension R fallback
    have same : (fun x=>L (U.value x))=Decoder.Optional.language R L := by
      funext x;apply propext
      rw [eq]
      unfold Decoder.Optional.language
      cases h:R.value x <;> simp [bad]
    exact same ▸ complete U L mem
  · have all (z : Input) : L z:=by by_contra h;exact no ⟨z,h⟩
    let U : Decoder.Reader:=⟨R.device,R.port,fun x=>coded (R.value x),R.coeff,R.degree,R.reads⟩
    have same : (fun x=>status (U.value x)=true)=Decoder.Optional.language R L := by
      funext x;apply propext
      change (status (coded (R.value x))=true)↔∃z,R.value x=some z ∧ L z
      cases h:R.value x with
      | none=>simp [coded,status,RawWriter.sourceCell,Fields.word]
      | some z=>simp [coded,status,RawWriter.sourceCell,Fields.word,all]
    exact same ▸ complete U _ (lift_np A _ bitNP)

theorem optional (weak : W A) (L F : Language) (member : Complexity.NP A L)
    (hyp : ∀k : ℕ,Nonempty (Decoder.Optional.Family F k)) :
    (∀k (P : Decoder.Optional.Family F k),Complexity.NP A (Decoder.Optional.language P.reader L) ∧
      (∀q,P.reader.value q=none→¬Decoder.Optional.language P.reader L q) ∧
      (∀x,F x→(Decoder.Optional.language P.reader L (P.output x)↔L x))) ∧ StrongOn A F L := by
  refine ⟨?_,?_⟩
  · intro k P
    exact ⟨valid P.reader L member,fun q bad=>by simp [Decoder.Optional.language,bad],
      fun x good=>by simp [Decoder.Optional.language,P.restores x good]⟩
  · apply compressed weak L F member
    intro k
    obtain ⟨P⟩:=hyp k
    obtain ⟨U,extract⟩:=Decoder.Optional.extension P.reader (Fields.word [])
    exact ⟨⟨P.encoder,P.port,P.output,P.price,P.polynomial,P.prints,U,
      fun x good=>by rw [extract,P.restores x good];rfl,P.factor,P.offset,P.short⟩⟩
end Paper7.CircuitLanguages.Relativized.Complexity.Decoded
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.Decoded.optional

