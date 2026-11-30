import Paper7.NativeRationalBudgetOriginalFile

namespace Paper7.NativeRationalUnknownBudget
open CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages
open WordSimulation WordSimulation.MultiTape

def pairedDevice:Decider:=PairMedia.pack device output
def pairedOutput:Fin pairedDevice.k:=PairMedia.port device output
def pairedResult (δ M H:ℕ) (xs:Word):Input:=
  Fields.word (Tagged.pairWord (Fields.unary (NativeRational.unknownHeight M δ H)) (Fields.bits (source δ M H xs)))

theorem paired_original (δ M H:ℕ) (xs:Word):
    Decoder.At pairedDevice pairedOutput (source δ M H xs) (pairedResult δ M H xs)
      (160*2^δ*((source δ M H xs).1+1)):=by
  have run_:=Decoder.packed (original_file δ M H xs)
  rw [Fields.bits_word] at run_
  obtain ⟨t,clock,stop,head,data⟩:=run_
  have outputSize:(Fields.word (Fields.unary (NativeRational.unknownHeight M δ H))).1=
      NativeRational.unknownHeight M δ H+1:=by
    simp only [Fields.word,Fields.unary,List.length_append,List.length_replicate,List.length_singleton]
  have measured:=measured_bound (Fields.bits (source δ M H xs))
  rw [(original_fields δ M H xs).1,(original_fields δ M H xs).2.1,(original_fields δ M H xs).2.2] at measured
  have originalLength:(Fields.bits (source δ M H xs)).length=(source δ M H xs).1:=List.length_ofFn
  rw [originalLength] at measured
  have value_:NativeRational.unknownHeight M δ H≤4*2^δ*((source δ M H xs).1+1):=
    (value_bound δ M H).trans (Nat.mul_le_mul_left _ (by omega))
  have p:1≤2^δ:=Nat.one_le_pow δ 2 (by decide)
  refine ⟨t,?_,stop,head,data⟩
  · change t≤3*(source δ M H xs).1+5+1+96*2^δ*((source δ M H xs).1+1)+1+
      PairMedia.fee (Fields.word (Fields.unary (NativeRational.unknownHeight M δ H))).1 (source δ M H xs).1 at clock
    rw [outputSize,PairMedia.fee] at clock
    nlinarith [Nat.mul_le_mul_right ((source δ M H xs).1+1) p]

end Paper7.NativeRationalUnknownBudget
#print axioms Paper7.NativeRationalUnknownBudget.paired_original
