import Paper7.CircuitLanguageDecoderValidity

/-! Encoders need only succeed on the stated promise family. A
short-word decoder may explicitly reject every malformed descriptor.
The NP short language rejects each failed parse. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder.Optional
open Relativized ReductionLanguages

structure Family (F : Language) (k : ℕ) where
  encoder : Decider
  port : Fin encoder.k
  output : Input→Input
  price : ℕ→ℕ
  polynomial : PolyBound price
  prints : ∀x,F x→At encoder port x (output x) (price x.1)
  reader : Reader
  restores : ∀x,F x→ reader.value (output x)=some x
  factor : ℕ
  offset : ℕ
  short : ∀x,F x→(output x).1≤factor*Fields.root k x.1+offset

theorem full (W : WeakNP) (L F : Language) (member : NP L) (hyp : ∀k : ℕ,Nonempty (Family F k)) :
    (∀k (P : Family F k),NP (language P.reader L) ∧
      (∀q,P.reader.value q=none→¬language P.reader L q) ∧ (∀x,F x→(language P.reader L (P.output x)↔L x))) ∧
    StrongOn F L := by
  refine ⟨?_,?_⟩
  · intro k P
    exact ⟨validNP P.reader L member,fun q bad=>by simp [language,bad],fun x good=>by simp [language,P.restores x good]⟩
  · apply compressed W L F member
    intro k
    obtain ⟨P⟩:=hyp k
    obtain ⟨U,extract⟩:=extension P.reader (Fields.word [])
    exact ⟨⟨P.encoder,P.port,P.output,P.price,P.polynomial,P.prints,U,
      fun x good=>by rw [extract,P.restores x good];rfl,P.factor,P.offset,P.short⟩⟩

end Paper7.CircuitLanguages.Preparation.Decoder.Optional
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.Optional.full
