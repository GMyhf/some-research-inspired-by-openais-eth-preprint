import Paper7.AlgebraPermissionUniversalAuxVariables
import Paper7.AlgebraPermissionUniversalAuxClauses
import Paper7.AlgebraPermissionUniversalBundleCore

/-! The product of the actual variable and signed-clause row tensors
of the augmented CNF is exactly the old core with its private
equality vertices and three-clause components, port for port. -/
namespace Paper7.PermissionUniversalAuxFactor
open Finset DefinitionalCNF CNFCloning PermissionUniversalAux PermissionUniversalChain PermissionUniversalAuxCNF
  PermissionUniversalAuxPorts PermissionUniversalRowForm PermissionUniversalIndexedCNF PermissionUniversalBundleTensor
  PermissionUniversalBundleCore PermissionUniversalSoft
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (c:ℕ)
noncomputable def pulled (z:Position (actual F c)×Bool→Bool):((Position F×Inc (2*c))×Bool)→Bool:=
  fun q=>z (wires F c q.1,q.2)
def sourceBits (z:(E×Inc n)×Bool→Bool):E×Bool→Bool:=fun q=>z ((q.1,none),q.2)
def localBits (z:(E×Inc n)×Bool→Bool) (e:E):Ports n:=fun q=>z ((e,q.1),q.2)
noncomputable def delta (z:Ports n) (i:Fin n):ℤ:=if z (some (i,false),false)=z (some (i,true),false) then 1 else 0
noncomputable def binaryRows (z:Ports (2*c)):ℤ:=∏j:Fin c,PermissionUniversalAux.pin (markedPair c z j).1.1*
  PermissionUniversalAux.binary (markedPair c z j).1.2 (markedPair c z j).2.1*PermissionUniversalAux.pin (markedPair c z j).2.2

theorem ties (z:Ports (2*c)):(∏j:Fin c,∏s:Bool,delta z (pair c (j,s)))=if equalities (2*c) z then 1 else 0:=by
  rw [←Fintype.prod_prod_type (fun q:Fin c×Bool=>delta z (pair c q)),(pair c).prod_comp (delta z)]
  by_cases h:equalities (2*c) z
  · rw [if_pos h];apply prod_eq_one;intro i _;exact if_pos (h i)
  · rw [if_neg h];unfold equalities at h;push_neg at h
    obtain ⟨i,hi⟩:=h;exact prod_eq_zero (mem_univ i) (if_neg hi)

variable (z:Position (actual F c)×Bool→Bool)
local notation "Z" => pulled F c z
local notation "D" => sourceBits Z

theorem vars:
    (∏v:Var F c,PermissionUniversalRowForm.copy (owner (actual F c)) (fun e=>z (e,false)) v)=
    (∏v:V,PermissionUniversalRowForm.copy (owner F) (fun e=>D (e,false)) v)*
      ∏e:Position F,if equalities (2*c) (localBits Z e) then (1:ℤ) else 0:=by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  apply congrArg₂ (·*·)
  · apply prod_congr rfl;intro v _;exact PermissionUniversalAuxVariables.original F c _ v
  · apply prod_congr rfl;intro e _
    rw [←ties c (localBits Z e)]
    apply prod_congr rfl;intro j _;apply prod_congr rfl;intro s _
    exact PermissionUniversalAuxVariables.auxiliary F c _ e j s

omit [Fintype V] in
theorem clauses:
    (∏j:Fin (actual F c).length,disj (actual F c)[j] (fun i=>z (⟨j,i⟩,true)))=
    (∏j:Fin F.length,disj F[j] (fun i=>D (⟨j,i⟩,true)))*∏e:Position F,binaryRows c (localBits Z e):=by
  let x (q:Position (actual F c)):=z (q,true)
  let h (j:Fin (actual F c).length):ℤ:=disj (actual F c)[j] (fun i=>x ⟨j,i⟩)
  change (∏j,h j)=_
  refine Eq.trans ?_ (((row (cl F c)).prod_comp h).symm.trans ?_)
  · apply prod_congr _ (fun _ _=>rfl);ext;simp
  have tested (q:Row F c):h (row (cl F c) q)=PermissionUniversalAuxClauses.tested F c x q:=indexed (cl F c) x q
  simp_rw [tested]
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  apply congrArg₂ (·*·)
  · apply prod_congr rfl;intro j _;exact PermissionUniversalAuxClauses.original F c x j
  · apply prod_congr rfl;intro e _;unfold binaryRows;apply prod_congr rfl;intro j _
    simp_rw [PermissionUniversalAuxClauses.aux]
    rw [PermissionUniversalAuxClauses.three]
    simp only [PermissionUniversalAuxClauses.at_aux];rfl

theorem formula:PermissionUniversalSoft.formula (actual F c) z=augmented (PermissionUniversalSoft.formula F) c Z:=by
  rw [formula_eq,vars,clauses]
  unfold augmented
  rw [formula_eq]
  change _=((∏v:V,PermissionUniversalRowForm.copy (owner F) _ v)*(∏j:Fin F.length,disj F[j] _))*
    ∏e:Position F,((if equalities (2*c) (localBits Z e) then 1 else 0)*binaryRows c (localBits Z e))
  rw [prod_mul_distrib];dsimp only [sourceBits];ring

#print axioms vars
#print axioms clauses
#print axioms formula
end Paper7.PermissionUniversalAuxFactor
