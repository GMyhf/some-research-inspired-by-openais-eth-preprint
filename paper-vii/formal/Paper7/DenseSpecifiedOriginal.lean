import Paper7.DenseSpecifiedNativeChild
import Paper7.DenseSpecifiedPrice

/-! One fixed multi-tape machine, started on the issued original root
request and both raw numerical banks, returns the contraction of that
actual child at its own creation precision. No recovered weights or
local answers appear in the starting file. -/
namespace Paper7.DenseChild.Address
open NativeDfsControl NativeDfsLeaf.RingFiles NativeDfsControl.Files DensePacketRing NativeNetwork
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem original (C:ℕ) : ∃M:Decider,∃o:Fin M.k,∃J h:ℕ,∀(z:Address) (chart:Charts z),
    chart.left.promised→chart.right.promised→z.root.base.p≤C*(z.S+1)→
    ∃t≤2^(z.Lsize*((C+92)*(z.S.log2+1)))*(J*(z.source.length+1)^h),
      FileCall.Returns M o (Fields.word z.source)
        (Fields.word (block z.S z.w 1 (z.ν (contraction chart.nativeNet)))) t (J*(z.source.length+1)^h):=by
  obtain ⟨M,o,J,h,run_⟩:=machine
  refine ⟨M,o,J,h,?_⟩
  intro z chart left_ right_ fit
  obtain ⟨t,ht,done_⟩:=run_ z
  have actual:z.output=block z.S z.w 1 (z.ν (contraction chart.nativeNet)):=
    congrArg (block z.S z.w 1) (chart.original left_ right_)
  rw [actual] at done_
  exact ⟨t,ht.trans (Nat.mul_le_mul_right _ (z.price C fit)),done_⟩

end Paper7.DenseChild.Address
#print axioms Paper7.DenseChild.Address.original
