import Paper7.NormalBarrierPrimeEnumeration
import Paper7.NormalBarrierWeightFile

/-! Compute the original quadratic prime cap from the public width and
sparsity bound, then write every candidate in its original increasing order. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.CandidateFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

structure Input where
  w : ℕ
  t : ℕ
def Input.source (a : Input):Word:=pair (tally a.w) (tally a.t)
def Input.cap (a : Input):=Isolation.cap (a.w*a.t.choose 2+1)
def Input.list (a : Input):=2::candidates a.w a.t

theorem cap : Num Input.source Input.cap := by
  let src:=Input.source
  have w:Num src Input.w:=(copy src).first
  have t:Num src Input.t:=(copy src).second
  have twice:=Capped.totalize (MainUniform.Numbers.mul t.computes (WeightFile.decrement t).computes)
  have divided:=NativePublicNumbers.quotient_from src (fun a=>a.t*(a.t-1)) (fun _=>2)
    (fun _=>by change 0<2;decide) twice (constant src (tally 2))
  have choose:Num src (fun a=>a.t.choose 2):=divided.congr (fun a=>congrArg tally (Nat.choose_two_right a.t).symm)
  have product:=Capped.totalize (MainUniform.Numbers.mul w.computes choose.computes)
  have three:=Capped.totalize (MainUniform.Numbers.plus product.computes (MainUniform.Numbers.const src 3))
  have squared:=Capped.totalize (MainUniform.Numbers.mul three.computes three.computes)
  apply (Capped.totalize (MainUniform.Numbers.mul (MainUniform.Numbers.const src 16) squared.computes)).congr
  intro a;apply congrArg tally
  change 16*((a.w*a.t.choose 2+3)*(a.w*a.t.choose 2+3))=16*((a.w*a.t.choose 2+1+2)^2)
  ring

theorem ordinary : Prints Input.source (fun a=>names a.list) :=
  (constant Input.source (tally 2)).both (cap.then_ (PrimeFile.enumerated.reindex Input.cap))

end Paper7.NormalBarrier.Isolation.CandidateFile
#print axioms Paper7.NormalBarrier.Isolation.CandidateFile.ordinary
