import Paper7.NativeBinaryFieldMask
import Paper7.NativePublicEquality
import Paper7.NativeFieldChoiceLoop
import Paper7.NativeBinaryPaddedCodec

/-! Select an exponent by comparing the actual source-owner field
with the public current group. Rejected factors receive actual zero
bits, including empty exponent fields. -/
namespace Paper7.NativeOwnedExponent
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  CircuitLanguages.Preparation

def code (s group ownerAt h expAt dest cap:Term k):Family k:=
  .seq (NativePublicEquality.code s group ownerAt cap)
    (NativeBinaryFieldMask.codeT h expAt (NativePublicEquality.flag s group cap) dest)

theorem value (s group ownerAt h expAt dest cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (owner:ℕ) (bs:List Bool) (length_:h.eval v=bs.length)
    (ownerBound:owner<2^(s.eval v+1)) (groupBound:group.eval v<2^(s.eval v+1))
    (ownerfit:ownerAt.eval v+(s.eval v+1)≤dest.eval v)
    (expfit:expAt.eval v+h.eval v≤dest.eval v) (destfit:dest.eval v+h.eval v≤cap.eval v+1)
    (ownerField:view m (ownerAt.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) owner []).reverse)
    (expField:view m (expAt.eval v) (h.eval v)=bs):
    let out:=rows 0 m ((code s group ownerAt h expAt dest cap).rows v)
    (∀j:ℕ,j≤cap.eval v → (j<dest.eval v ∨ dest.eval v+h.eval v≤j) → out j=m j) ∧
      view out (dest.eval v) (h.eval v)=if owner=group.eval v then bs else List.replicate bs.length false:=by
  let mid:=rows 0 m ((NativePublicEquality.code s group ownerAt cap).rows v)
  have compared:=NativePublicEquality.value s group ownerAt cap v m (by omega)
  have flag_:mid ((NativePublicEquality.flag s group cap).eval v)=decide (owner=group.eval v):=by
    simpa only [ownerField,NativeFieldChoice.padded_injective _ _ _ ownerBound groupBound] using compared.1
  have exp_:view mid (expAt.eval v) (h.eval v)=bs:=by
    apply Eq.trans ?_ expField
    apply view_congr;intro j hj;exact compared.2 _ (by omega)
  have room:cap.eval v<(NativePublicEquality.flag s group cap).eval v:=by
    have available:=(ResidueDigits.space s group cap v).2
    change cap.eval v<(ResidueDigits.limit s group cap).eval v+(s.eval v+1)
    omega
  have masked:=NativeBinaryFieldMask.value (h.eval v) (expAt.eval v)
    ((NativePublicEquality.flag s group cap).eval v) (dest.eval v) mid (Or.inl expfit) (Or.inr (by omega))
  dsimp only
  simp only [code,Family.rows,rows_append,NativeBinaryFieldMask.printed]
  refine ⟨fun j hj away=>(masked.1 j away).trans (compared.2 j hj),?_⟩
  have result_:=masked.2
  rw [flag_,exp_] at result_
  simpa only [length_,decide_eq_true_eq] using result_

theorem zero_exponent (h:ℕ):NativeJetBinaryPower.exponent (List.replicate h false)=0:=by
  have zero:=NativeJetBinaryPower.padded_value h 0
  simpa only [low_zero,List.reverse_replicate,Nat.zero_mod] using zero

theorem masked_power {R:Type} [Monoid R] (x:R) (owner group:ℕ) (bs:List Bool):
    x^NativeJetBinaryPower.exponent (if owner=group then bs else List.replicate bs.length false)=
      if owner=group then x^NativeJetBinaryPower.exponent bs else 1:=by
  by_cases h:owner=group
  · simp only [if_pos h]
  · simp only [if_neg h,zero_exponent,pow_zero]

#print axioms value
#print axioms masked_power
end Paper7.NativeOwnedExponent
