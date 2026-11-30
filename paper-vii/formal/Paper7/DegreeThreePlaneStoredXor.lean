import Paper7.DegreeThreePlaneStored

/-! The fourteen newly printed XOR slots and all retained disabled
rows agree exactly with the numeric model at their stable addresses. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Stored
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {C:Code L} {G:PhysicalGraph}
private theorem inlAt {m k:ℕ} (i:Fin m):(finSumFinEquiv (.inl i:Fin m⊕Fin k)).val=i.val:=rfl
private theorem start_ (S:Stored C G) (l r:L) (a b:Fin G.M) (la:C.mark l=a.val) (rb:C.mark r=b.val) (j:Fin 14):
    newSrc C (C.mark l) (C.mark r) j=(finSumFinEquiv (XorGraph.source G.allGraph a b j)).val:=by
  have x:=S.src a;have y:=S.src b;rw [←la] at x;rw [←rb] at y
  fin_cases j <;>first|exact x|exact y|exact S.n|exact congrArg (fun t=>t+0) S.n|exact congrArg (fun t=>t+1) S.n|exact congrArg (fun t=>t+2) S.n|exact congrArg (fun t=>t+3) S.n|exact congrArg (fun t=>t+4) S.n|exact congrArg (fun t=>t+5) S.n|exact congrArg (fun t=>t+6) S.n|exact congrArg (fun t=>t+7) S.n
private theorem stop_ (S:Stored C G) (l r:L) (a b:Fin G.M) (la:C.mark l=a.val) (rb:C.mark r=b.val) (j:Fin 14):
    newDst C (C.mark l) (C.mark r) j=(finSumFinEquiv (XorGraph.target G.allGraph a b j)).val:=by
  have x:=S.dst a;have y:=S.dst b;rw [←la] at x;rw [←rb] at y
  fin_cases j <;>first|exact x|exact y|exact S.n|exact congrArg (fun t=>t+0) S.n|exact congrArg (fun t=>t+1) S.n|exact congrArg (fun t=>t+2) S.n|exact congrArg (fun t=>t+3) S.n|exact congrArg (fun t=>t+4) S.n|exact congrArg (fun t=>t+5) S.n|exact congrArg (fun t=>t+6) S.n|exact congrArg (fun t=>t+7) S.n

theorem xor (S:Stored C G) (l r:L) (a b:Fin G.M) (la:C.mark l=a.val) (rb:C.mark r=b.val) (ne:a≠b):
    Stored (xorCode C l r) (xorOut G a b ne) where
  n:=congrArg (fun n=>n+8) S.n
  m:=congrArg (fun m=>m+14) S.m
  src:=by
    intro i;obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i;rcases x with old|j
    · change extend C.src C.m _ _=(finSumFinEquiv ((xorJob G a b ne).srcSum _)).val
      rw [Equiv.symm_apply_apply,inlAt,extend_old _ _ _ _ (S.m.symm ▸ old.isLt)];exact S.src old
    · change extend C.src C.m _ (G.M+j.val)=(finSumFinEquiv ((xorJob G a b ne).srcSum _)).val
      rw [Equiv.symm_apply_apply,show G.M+j.val=C.m+j.val by rw [S.m],extend_new]
      exact start_ S l r a b la rb j
  dst:=by
    intro i;obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i;rcases x with old|j
    · change extend C.dst C.m _ _=(finSumFinEquiv ((xorJob G a b ne).dstSum _)).val
      rw [Equiv.symm_apply_apply,inlAt,extend_old _ _ _ _ (S.m.symm ▸ old.isLt)];exact S.dst old
    · change extend C.dst C.m _ (G.M+j.val)=(finSumFinEquiv ((xorJob G a b ne).dstSum _)).val
      rw [Equiv.symm_apply_apply,show G.M+j.val=C.m+j.val by rw [S.m],extend_new]
      exact stop_ S l r a b la rb j
  active:=by
    intro i;obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i;rcases x with old|j
    · change (if old.val<C.m then _ else _)=(xorJob G a b ne).enabled _
      rw [Equiv.symm_apply_apply,if_pos (S.m.symm ▸ old.isLt),inlAt,S.active,la,rb]
      change (G.active old && decide (old.val≠a.val) && decide (old.val≠b.val))=(G.active old && decide (old≠a) && decide (old≠b))
      have da:decide (old.val≠a.val)=decide (old≠a):=Bool.decide_congr (not_congr Fin.val_inj)
      have db:decide (old.val≠b.val)=decide (old≠b):=Bool.decide_congr (not_congr Fin.val_inj)
      rw [da,db]
    · change (if G.M+j.val<C.m then _ else decide (G.M+j.val<C.m+14))=(xorJob G a b ne).enabled _
      rw [Equiv.symm_apply_apply,if_neg (by rw [S.m];omega : ¬ G.M+j.val<C.m)]
      apply decide_eq_true;rw [S.m];omega
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Stored
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Stored.xor
