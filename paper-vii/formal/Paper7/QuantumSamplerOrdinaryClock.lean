import Paper7.QuantumSamplerPaidBranch

/-! A single ordinary file-machine with a single marginal subroutine:
a fresh nonterminal prefix pays for that original call, and each coin
reply and terminal prefix takes only ordinary polynomial time and space. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl
theorem ordinary (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(p:Packet) (t W:ℕ),p.calls D d t W →
      let P:=C*(p.scale+1)^e
      ∃u≤P+p.charge t,FileCall.Returns Z o (Fields.word p.file) (Fields.word p.out) u (P+p.charge W):=by
  obtain ⟨P,k,H,h,prep⟩:=routed
  obtain ⟨B,r,A,a,V,b,run_⟩:=picked D d
  let overhead:=fun n:ℕ=>H*(n+1)^h+1+(A*(n+2)^a+V*(n+2)^b+3*(n+1)+7)
  have poly_:PolyBound overhead:=by
    unfold overhead
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=poly_
  refine ⟨call P k B,Preparation.slot k r,C,e,?_⟩
  intro p t W ok
  let n:=p.scale;let F:=H*(p.file.length+1)^h;let Q:=A*(n+2)^a+V*(n+2)^b+3*(n+1)+7
  obtain ⟨u,hu,first⟩:=prep p;obtain ⟨v,hv,second⟩:=run_ p t W ok
  obtain ⟨j,hj,out⟩:=FileCall.executed P k B r _ _ _ u v F (Q+p.charge W) first second
  have len:p.file.length≤n:=Nat.le_add_right ..
  have f:F≤H*(n+1)^h:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) h)
  have total:H*(n+1)^h+1+Q≤C*(n+1)^e:=pay n
  change u≤F at hu;change v≤Q+p.charge t at hv
  refine ⟨j,?_,space_mono out ?_⟩
  · change j≤C*(n+1)^e+p.charge t;omega
  · change max F (Q+p.charge W)≤C*(n+1)^e+p.charge W;omega
#print axioms ordinary
end Paper7.QuantumSamplingBranch
end
