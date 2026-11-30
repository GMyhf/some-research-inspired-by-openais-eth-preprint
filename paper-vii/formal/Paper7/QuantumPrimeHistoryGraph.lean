import Paper7.QuantumPrimeDirectExecution
import Paper7.QuantumDoubledDegree
import Paper7.NativeDfsHistoryOriginal

/-! The recursive D1 machine receives the same original quantum graph
as the direct evaluator. All degree bounds concern the physical,
numbered edge fibres, including empty graphs. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumKernelRequest QuantumKernelPrime
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativePhysicalSlots.Packing
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitBlocks.Boundary.Monomial
open scoped Classical
theorem renamed {α β γ δ:Type*} [Fintype α] [Fintype β] [DecidableEq γ] [DecidableEq δ]
    (e:α≃β) (v:γ≃δ) (f:α→γ) (i:δ):
    Fintype.card {j:β//v (f (e.symm j))=i}≤Fintype.card {j:α//f j=v.symm i}:=by
  let p:{j:β//v (f (e.symm j))=i}→{j:α//f j=v.symm i}:=fun j=>⟨e.symm j.1,(v.apply_eq_iff_eq_symm_apply).mp j.2⟩
  apply Fintype.card_le_of_injective p
  intro x y h;exact Subtype.ext (e.symm.injective (congrArg Subtype.val h))

theorem physically_bounded (s:Bool) (j:Job):History.RootBounds (root s j) 1:=by
  let i:=j.i
  refine ⟨by change 0<4;decide,(scale_valid s j).1,?_,?_,?_,?_,?_⟩
  · exact Nat.succ_pos _
  · change 0<1+_;omega
  · simpa only [Nat.one_mul] using (scale_valid s j).2
  · intro a;apply le_trans (b:=4) _ (le_max_left ..)
    cases s with
    | false=>exact actual_degree i.gs i.x i.z true a
    | true=>exact (renamed (edgeId i.gs i.J) (leftId i.gs i.x i.z i.J) (QuantumDoubled.left i.gs i.x i.z i.J) a).trans (QuantumDoubled.left_degree ..)
  · intro a;apply le_trans (b:=4) _ (le_max_left ..)
    cases s with
    | false=>exact (actual_degree i.gs i.x i.z false a).trans (by decide)
    | true=>exact (renamed (edgeId i.gs i.J) (rightId i.gs i.x i.z) (QuantumDoubled.right i.gs i.x i.z i.J) a).trans ((QuantumDoubled.right_degree ..).trans (by decide))
theorem recursive_prime (s:Bool):∃Z:Decider,∃o:Fin Z.k,∀(j:Job) (_:j.modulus.Prime),∃t W,
    FileCall.Returns Z o (Fields.word (primeSource s j)) (Fields.word (Batch.littleReply (weights s j.i) j.modulus)) t W:=by
  obtain ⟨D,d,A,a,local_⟩:=actual_valid s
  obtain ⟨M,m,step⟩:=History.original D d 1
  obtain ⟨Z,o,B,b,outer_⟩:=prime_forward s M m
  refine ⟨Z,o,?_⟩
  intro j prime
  obtain ⟨t,W,ret⟩:=step (problem s j) _ _ (physically_bounded s j) (local_ j prime)
  obtain ⟨u,_,done_⟩:=outer_ j prime t W ret
  exact ⟨u,_,done_⟩
#print axioms physically_bounded
#print axioms recursive_prime
end Paper7.QuantumPrimeRoot
end
