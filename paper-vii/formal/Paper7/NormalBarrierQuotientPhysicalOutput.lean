import Paper7.NormalBarrierTracePhysicalBare
import Paper7.NormalBarrierTracePhysicalZero
import Paper7.NormalBarrierQuotientBound

/-! Serialization of the entire minimum quotient and its ordinary
original-circuit machine at rank zero, including zero input arity. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.QuotientFile
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation CircuitEncoding ReductionLanguages
open QuadraticVerifier QuotientRecovery TraceSlices

def matrixBits (o : Output w) : Word := (List.finRange w).flatMap fun i =>
  RawTape.bits (o.columns[i.val]'i.isLt)
def encode (o : Output w) : Word :=
  Files.pair (tally o.rank) (Files.pair (matrixBits o) o.truth.toList)
def result (a : ZeroRank.Job) := constantOut a.w (ZeroRank.value a)
def source (a : ZeroRank.Job) := Files.pair (Code.write a.C) (tally 0)

theorem constant_file (b : Bool) (w : ℕ) :
    encode (constantOut w b) = Files.pair [] (Files.pair [] [b]) := by
  have noColumns : (List.finRange w).flatMap (fun _ => ([] : List Bool)) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  simp [encode,matrixBits,constantOut,tally,RawTape.bits,noColumns]

theorem exact (a : ZeroRank.Job) (low : dimension (ZeroRank.predicate a) ≤ 0) :
    (result a).rank = dimension (ZeroRank.predicate a) ∧
    Function.Surjective (outputMap (result a)) ∧
    (∀ x, outputBit (result a) x = ZeroRank.predicate a x) ∧
    ∀ d (L : X a.w →ₗ[F] X d) (g : X d → Bool), ZeroRank.predicate a = g ∘ L → (result a).rank ≤ d := by
  have dim := Nat.eq_zero_of_le_zero low
  refine ⟨dim.symm,?_,?_,fun _ _ _ _ => Nat.zero_le _⟩
  · exact fun y => ⟨0,funext (fun i => Fin.elim0 i)⟩
  · intro x
    rw [result,constant_value]
    let f := ZeroRank.predicate a
    have same : quotient f 0 = quotient f x := by
      funext i
      have hi := i.isLt
      change i.val < dimension (ZeroRank.predicate a) at hi
      omega
    have at0 : f 0 = ZeroRank.value a := rfl
    have identity := minimal_representation f
    exact at0.symm.trans ((congrFun identity 0).trans
      ((congrArg (quotientBit f) same).trans (congrFun identity x).symm))

theorem rank_zero :
    ∃ M : Decider, ∃ out : Fin M.k, ∃ A e : ℕ, ∀ a : ZeroRank.Job,
      let P := A*(a.w+(Code.write a.C).length+1)^e
      ∃ t ≤ P, FileCall.Returns M out (Fields.word (source a))
        (Fields.word (encode (result a))) t P := by
  have named : Prints ZeroRank.source (fun a => encode (result a)) := by
    have data := (constant ZeroRank.source []).both
      ((constant ZeroRank.source []).both ZeroRank.single_query)
    exact data.congr (fun a => (constant_file _ _).symm)
  obtain ⟨D,o,A,e,go⟩ := Bare.solve ZeroRank.Job.w ZeroRank.Job.C (fun _ => tally 0)
    (fun a => encode (result a)) (fun _ => 1) (fun _ => Nat.zero_lt_one) (TraceClock.ordinary named)
  exact ⟨D,o,A,e,fun a => by simpa [source,tally] using go a⟩

end Paper7.NormalBarrier.BinaryModulus.Physical.QuotientFile

#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.QuotientFile.exact
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.QuotientFile.rank_zero
