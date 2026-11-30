import Paper7.CircuitBlocksSparseCSPCircuit

/-! The explicitly listed circuit version has a single fixed ordinary
counting machine, with no local evaluator or running-time premise. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP.Listed
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] FileCall.Returns

theorem original (density:ℝ) (hd:0≤density) : ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∃C:ℝ,0≤C ∧
    ∀(p:Instance) (k:ℕ),2≤p.x.w→(p.x.I:ℝ)≤density*p.x.w→(∀j,(p.x.scope j).length≤k)→
      let P:=A*(p.problem.size+1)^e
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(2:ℝ)^(C*rate p.x.w (max 1 (k:ℝ))) ∧
        FileCall.Returns D o (Fields.word p.problem.source) (Fields.word p.problem.output) t P := by
  obtain ⟨L,l,B,b,local_⟩:=local_circuits
  obtain ⟨D,o,H,h,c,C,C0,go⟩:=SparseCSP.original L l density hd
  let leaf:=fun n:ℕ=>B*(n+1)^b
  let core:=fun n:ℕ=>H*(n+1)^h
  have fee:PolyBound (fun n=>core n*(1+leaf n)+core n+c*leaf n):=by
    dsimp only [core,leaf]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨D,o,A,e,C,C0,?_⟩
  intro p k width sparse high
  let n:=p.problem.size
  obtain ⟨t,ht,done_⟩:=go p.problem k (leaf n) (leaf n) width sparse high (local_ p)
  have bound:core n*(1+leaf n)+core n+c*leaf n≤A*(n+1)^e:=pay n
  have time_:core n*(1+leaf n)≤A*(n+1)^e:=by omega
  have space:core n+c*leaf n≤A*(n+1)^e:=by omega
  refine ⟨t,ht.trans ?_,space_mono done_ space⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast time_

end Paper7.CircuitBlocks.SparseCSP.Listed
#print axioms Paper7.CircuitBlocks.SparseCSP.Listed.original
