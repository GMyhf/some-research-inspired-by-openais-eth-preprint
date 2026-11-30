import Paper7.QuantumPrimeHistoryGraph
import Paper7.QuantumPrimeWholeExecution

/-! The recursively evaluated D1 tree is invoked for each required
odd prime of the original quantum circuit. The bounds here only
witness halting; no child answer, time, or memory bound is an input. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open NativeDfsControl NativeDfsControl.Files QuantumKernelRequest QuantumKernelPrime
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitBlocks.Boundary.Monomial
open scoped BigOperators
theorem recursive (s:Bool):∃Z:Decider,∃o:Fin Z.k,∀i:Source,∃t W,FileCall.Returns Z o
    (Fields.word i.source) (Fields.word (answerFile s i)) t W:=by
  classical
  obtain ⟨D,d,prime_⟩:=recursive_prime s
  obtain ⟨M,m,J,j,all_⟩:=Batch.Measured.complete D d
  obtain ⟨Z,o,A,a,done_⟩:=original_call s M m
  refine ⟨Z,o,?_⟩;intro i
  let f:=QuantumPrimeRoot.M.weighted s i;let N:=Batch.Measured.N f.u
  let actual:=fun (q:Fin N) t w=>q.val.Prime→q.val≠2→FileCall.Returns D d
    (Fields.word (Batch.Measured.candidate ⟨f.u,q.val⟩)) (Fields.word (Batch.littleReply f.w q.val)) t w
  have calls (q:Fin N):∃t w,actual q t w:=by
    by_cases live:q.val.Prime ∧ q.val≠2
    · obtain ⟨t,w,returned⟩:=prime_ ⟨i,q.val⟩ live.1
      exact ⟨t,w,fun _ _=>returned⟩
    · exact ⟨0,0,fun p h=>False.elim (live ⟨p,h⟩)⟩
  choose time space run_ using calls
  obtain ⟨t,_,r⟩:=all_ f (∑q,time q) (∑q,space q) (by
    intro q hq p odd
    let j:Fin N:=⟨q,hq⟩
    exact ⟨time j,Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ j),
      space_mono (run_ j p odd) (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ j))⟩)
  have x:Batch.Measured.numeral f=integerAnswer s i:=congrArg (NativeCRTIntegerFile.file (B s i)) (sum_is_original s i)
  rw [x] at r
  obtain ⟨v,_,ret⟩:=done_ i t _ r
  exact ⟨v,_,ret⟩
#print axioms recursive
end Paper7.QuantumPrimeRoot
end
