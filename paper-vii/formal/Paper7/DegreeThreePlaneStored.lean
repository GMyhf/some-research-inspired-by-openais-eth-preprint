import Paper7.DegreeThreePlaneNumbered
import Paper7.DegreeThreePlaneBatchFile

/-! Numerical incidence tables agree pointwise with the physical
record, even on disabled rows. Later operations need only the stable
slot numbers and can be iterated without adding any graph certificate. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {C:Code L} {G:PhysicalGraph}
structure Stored (C:Code L) (G:PhysicalGraph):Prop where
  n:C.n=G.N
  m:C.m=G.M
  src:∀e:Fin G.M,C.src e.val=(G.src e).val
  dst:∀e:Fin G.M,C.dst e.val=(G.dst e).val
  active:∀e:Fin G.M,C.active e.val=G.active e
namespace Stored
theorem base_ (n m:ℕ):Stored (rootCode n m) (Initial.record n m) where
  n:=rfl
  m:=rfl
  src e:=at_nat (fun i=>((Initial.record n m).src i).val) e
  dst e:=at_nat (fun i=>((Initial.record n m).dst i).val) e
  active e:=decide_eq_true e.isLt

def addr (S:Stored C G) (l:L) (cap:C.mark l<C.m):Fin G.M:=⟨C.mark l,S.m ▸ cap⟩
theorem ret {W:Wired L} {R:View W C} (S:Stored C G):Stored (allCode R) G:=⟨S.n,S.m,S.src,S.dst,S.active⟩
private theorem inlAt {m k:ℕ} (i:Fin m):(finSumFinEquiv (.inl i:Fin m⊕Fin k)).val=i.val:=rfl
private theorem inrAt {m k:ℕ} (j:Fin k):(finSumFinEquiv (.inr j:Fin m⊕Fin k)).val=m+j.val:=rfl

theorem split (S:Stored C G) (l:L) (e:Fin G.M) (id:C.mark l=e.val):
    Stored (diamondCode C l) (Split.out ⟨G,e⟩) where
  n:=congrArg (fun n=>n+2) S.n
  m:=congrArg (fun m=>m+4) S.m
  src:=by
    intro i;obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i;rcases x with old|j
    · change extend C.src C.m _ _=(finSumFinEquiv ((Split.mk G e).srcSum _)).val
      rw [Equiv.symm_apply_apply,inlAt,extend_old _ _ _ _ (S.m.symm ▸ old.isLt)];exact S.src old
    · change extend C.src C.m _ (G.M+j.val)=(finSumFinEquiv ((Split.mk G e).srcSum _)).val
      rw [Equiv.symm_apply_apply,show G.M+j.val=C.m+j.val by rw [S.m],extend_new]
      have a:=S.src e;rw [←id] at a
      fin_cases j <;>first|exact a|exact S.n|exact congrArg (fun t=>t+1) S.n
  dst:=by
    intro i;obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i;rcases x with old|j
    · change extend C.dst C.m _ _=(finSumFinEquiv ((Split.mk G e).dstSum _)).val
      rw [Equiv.symm_apply_apply,inlAt,extend_old _ _ _ _ (S.m.symm ▸ old.isLt)];exact S.dst old
    · change extend C.dst C.m _ (G.M+j.val)=(finSumFinEquiv ((Split.mk G e).dstSum _)).val
      rw [Equiv.symm_apply_apply,show G.M+j.val=C.m+j.val by rw [S.m],extend_new]
      have a:=S.dst e;rw [←id] at a
      fin_cases j <;>first|exact a|exact S.n|exact congrArg (fun t=>t+1) S.n
  active:=by
    intro i;obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i;rcases x with old|j
    · change (if old.val<C.m then _ else _)=(Split.mk G e).enabled _
      rw [Equiv.symm_apply_apply,if_pos (S.m.symm ▸ old.isLt),inlAt,S.active,id]
      change (G.active old && decide (old.val≠e.val))=(G.active old && decide (old≠e))
      exact congrArg (fun bit:Bool=>G.active old && bit) (Bool.decide_congr (not_congr Fin.val_inj))
    · change (if G.M+j.val<C.m then _ else decide (G.M+j.val<C.m+4))=(Split.mk G e).enabled _
      rw [Equiv.symm_apply_apply,if_neg (by rw [S.m];omega : ¬ G.M+j.val<C.m)]
      apply decide_eq_true;rw [S.m];omega
end Stored
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Stored.split
