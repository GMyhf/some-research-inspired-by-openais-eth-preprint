import Paper7.AlgebraPermissionDiagonalPins
import Paper7.AlgebraPermissionUniversalWired

/-! The product of the actual signed augmented CNF rows reduces to
the original CNF weight at the two path ends and exactly the genuine
internal equality indicators. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionDiagonalFormula
open Finset DefinitionalCNF CNFCloning PermissionDiagonalCNF PermissionDiagonalPorts
  PermissionDiagonalOrder PermissionDiagonalPairing PermissionDiagonalRows PermissionDiagonalPins
  PermissionUniversalWired PermissionUniversalRowForm
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (k:ℕ)
local notation "g" => copies (total F) k
local notation "A" => Segments F k
local notation "G" => actual F g



def boundary (z:Segments F k×Bool→Bool) (q:Position F×Bool):Bool:=if q.2 then z ((q.1,Fin.last k),true) else z ((q.1,0),false)
def wires (z:Segments F k×Bool→Bool) (u:Position F):Links k:=fun q=>z ((u,q.1),q.2)
noncomputable def tie (z:Segments F k×Bool→Bool) (u:Position F):ℤ:=if Stitched (wires F k z u) then 1 else 0

omit [Fintype V] in
theorem tested (z:Segments F k×Bool→Bool) (u:Position F):
    (∏i:Fin k,if z ((u,i.castSucc),true)=z ((u,i.succ),false) then (1:ℤ) else 0)=tie F k z u:=by
  unfold tie;by_cases h:Stitched (wires F k z u)
  · rw [if_pos h];apply prod_eq_one;intro i _;exact if_pos (h i)
  · rw [if_neg h];unfold Stitched at h;push_neg at h;obtain ⟨i,hi⟩:=h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem vars (z:Segments F k×Bool→Bool):
    (∏v:Var (V:=V) g,PermissionUniversalRowForm.copy (owner G) (fun q=>(lifted F k z) (q,false)) v)=
      (∏v:V,PermissionUniversalRowForm.copy (owner F) (fun q=>boundary F k z (q,false)) v)*∏u:Position F,tie F k z u:=by
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (·*·)
  · apply prod_congr rfl;intro v _
    rw [oldVar]
    simp_rw [old_false];rfl
  · let eq (p:Fin g×Bool):ℤ:=if (lifted F k z) (port F g (.inr (p.1,p.2,false)),false)=(lifted F k z) (port F g (.inr (p.1,p.2,true)),false) then 1 else 0
    have h (v:Fin g×Bool):PermissionUniversalRowForm.copy (owner G) (fun q=>(lifted F k z) (q,false)) (.inr v)=eq v:=
      newVar F g _ v.1 v.2
    simp_rw [h];rw [←(varOrder (numbering F) k).prod_comp eq,Fintype.prod_sum_type]
    have unused_ (i:Extra (total F) k):eq (varOrder (numbering F) k (.inr i))=1:=by
      unfold eq;rw [PermissionDiagonalPins.unused,PermissionDiagonalPins.unused,if_pos rfl]
    simp_rw [unused_];simp only [prod_const_one,mul_one]
    rw [Fintype.prod_prod_type];apply prod_congr rfl;intro u _
    rw [←tested]
    apply prod_congr rfl;intro i _
    rw [used];unfold eq;rw [PermissionDiagonalPins.left,PermissionDiagonalPins.right]

omit [Fintype V] in
theorem clauses (z:Segments F k×Bool→Bool):
    (∏j:Fin (G).length,disj G[j] (fun i=>(lifted F k z) (⟨j,i⟩,true)))=
      ∏j:Fin F.length,disj F[j] (fun i=>boundary F k z (⟨j,i⟩,true)):=by
  let x (q:Position G):Bool:=(lifted F k z) (q,true)
  let h (j:Fin (G).length):ℤ:=disj G[j] (fun i=>x ⟨j,i⟩)
  change (∏j,h j)=_
  refine Eq.trans ?_ (((row F g).prod_comp h).symm.trans ?_)
  · apply prod_congr _ (fun _ _=>rfl);ext;simp
  have reindexed (j:Row F g):h (row F g j)=evaluated F g x j:=PermissionDiagonalRows.indexed F g x j
  simp_rw [reindexed];rw [Fintype.prod_sum_type]
  have extra (q:Fin g×Fin 3):evaluated F g x (.inr q)=1:=
    newClause F g x (PermissionDiagonalPins.clause F k z) q.1 q.2
  simp_rw [extra];simp only [prod_const_one,mul_one]
  apply prod_congr rfl;intro i _;rw [oldClause]
  apply congrArg;funext y;exact old_true F k z ⟨i,y⟩

theorem formula (z:Segments F k×Bool→Bool):PermissionUniversalSoft.formula G (lifted F k z)=
    PermissionUniversalSoft.formula F (boundary F k z)*∏u:Position F,tie F k z u:=by
  rw [formula_eq,vars,clauses,formula_eq];ring

#print axioms vars
#print axioms clauses
#print axioms formula
end Paper7.PermissionDiagonalFormula
