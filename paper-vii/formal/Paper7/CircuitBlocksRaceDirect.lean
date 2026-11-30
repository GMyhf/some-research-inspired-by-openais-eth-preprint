import Paper7.CircuitBlocksDeployedOriginal
import Paper7.CircuitBlocksD2OriginalProgram

/-! Direct edge enumeration is an actual alternative on the same original
gate/ownership record, with the same complete integer answer format. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Source Monomial Monomial.SourceGraph NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] FileCall.Returns NativeNetwork.contraction

theorem direct_original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀x:Partition,
    let P:=A*(x.main+1)^e
    ∃t≤P*(1+2^x.height)*(1+2^x.M),
      FileCall.Returns D o (Fields.word x.original) (Fields.word x.outputFile) t P:=by
  obtain ⟨L,l,H,h,entries_⟩:=all_entries
  obtain ⟨V,r,G,g,contract⟩:=SourceGraph.direct_file L l
  obtain ⟨D,o,K,k,start⟩:=forward full_request V r
  obtain ⟨B,b,size_⟩:=source_size
  let size:=fun n:ℕ=>B*(n+1)^b
  let front:=fun n:ℕ=>K*(size n+1)^k
  let core:=fun n:ℕ=>G*(size n+(n+2)+1)^g
  let leaf:=fun n:ℕ=>H*(n+1)^h
  have fee:PolyBound (fun n=>front n+1+core n*(1+leaf n)+core n+4096*leaf n):=by
    dsimp only [front,core,leaf,size]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨D,o,A,e,?_⟩
  intro x
  let n:=x.main;let W:=leaf n;let z:=2^x.height
  have bound:(NativeNetwork.contraction (network x.data (entries x.sign x.mag))).natAbs≤2^x.budget:=by
    rw [accepted]
    exact (count_bound x).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  obtain ⟨t,ht,run_⟩:=contract x.budget x.data x.original x.sign x.mag (x.w+2) (z*W) W bound
    (fun q _ prime _=>entries_ x q prime)
  rw [accepted] at run_
  have typed:FileCall.Returns V r (Fields.word x.request) (Fields.word x.outputFile) t
      (G*(x.request.length+(x.w+2)+1)^g+4096*W):=run_
  obtain ⟨u,hu,done_⟩:=start x (Fields.word x.outputFile) t _ typed
  let prep:=K*(x.original.length+1)^k
  let inner:=G*(x.request.length+(x.w+2)+1)^g
  let P:=A*(n+1)^e
  let F:=(1+z)*(1+2^x.M)
  have width:x.w≤n:=by change x.w≤x.S+x.w+x.I;omega
  have sb:x.original.length+x.request.length≤size n:=size_ x
  have fc:prep≤front n:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) k)
  have ic:inner≤core n:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (by omega) g)
  have priced:front n+1+core n*(1+W)+core n+4096*W≤P:=pay n
  have space_:max prep (inner+4096*W)≤P:=by omega
  have work:prep+1+inner*(1+W)≤P:=by
    have mon:=Nat.mul_le_mul_right (1+W) ic;omega
  have one:1≤F:=by
    change 1≤(1+z)*(1+2^x.M)
    exact Nat.succ_le_of_lt (Nat.mul_pos
      (by simpa only [Nat.succ_eq_add_one,Nat.add_comm] using Nat.succ_pos z)
      (by simpa only [Nat.succ_eq_add_one,Nat.add_comm] using Nat.succ_pos (2^x.M)))
  have expand:t ≤ inner*(1+W)*F:=calc
    t≤(2^x.M+1)*inner*(1+z*W):=ht
    _≤(2^x.M+1)*inner*((1+W)*(1+z)):=Nat.mul_le_mul_left _ (by nlinarith)
    _=inner*(1+W)*F:=by dsimp only [F];ring
  have fixed:prep+1≤(prep+1)*F:=Nat.le_mul_of_pos_right _ (by omega)
  have total:u≤P*F:=calc
    u≤prep+1+t:=hu
    _≤(prep+1)*F+(inner*(1+W))*F:=Nat.add_le_add fixed expand
    _=(prep+1+inner*(1+W))*F:=(Nat.add_mul ..).symm
    _≤P*F:=Nat.mul_le_mul_right _ work
  refine ⟨u,?_,space_mono done_ space_⟩
  change u≤P*(1+z)*(1+2^x.M)
  simpa only [F,Nat.mul_assoc] using total

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.direct_original
