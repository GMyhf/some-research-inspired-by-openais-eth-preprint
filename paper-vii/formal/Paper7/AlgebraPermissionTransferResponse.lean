import Paper7.AlgebraPermissionTransferRank
import Paper7.AlgebraPermissionClausePathSource

/-! Apply the single public row combination to every actual source
spin assignment, with its original signed weight, then sum the rows. -/
namespace Paper7.PermissionTransferResponse
open Finset DefinitionalCNF CNFCloning PermissionUniversalSoft PermissionClausePath
  PermissionTransferGrid PermissionTransferRank
open scoped BigOperators Classical
variable {U V:Type} [Fintype U] [Fintype V]

def index (a b:Bool):Fin 4:=if a then (if b then 3 else 2) else (if b then 1 else 0)
theorem pair (a b:Bool):positions (index a b)=(a,b):=by cases a <;> cases b <;> rfl

noncomputable def profile (z:U×Bool→Bool):Col (Fintype.card U):=
  ⟨(univ:Finset U).val.map (fun e=>index (z (e,false)) (z (e,true))),by simp⟩

theorem tensor (A:PermissionTransferAxis.M) (z:U×Bool→Bool):
    row A (profile z)=∏e:U,A (z (e,false)) (z (e,true)):=by
  classical
  let s:Multiset (Fin 4):=(profile z).val
  change (∏i:Fin 4,flat A i^(s.count i))=_
  calc _=∏i∈s.toFinset,flat A i^(s.count i):=by
         symm;apply prod_subset (subset_univ _);intro i _ no
         rw [Multiset.count_eq_zero.mpr (fun yes=>no (Multiset.mem_toFinset.mpr yes)),pow_zero]
       _=(s.map (flat A)).prod:=(prod_multiset_map_count ..).symm
       _=∏e:U,flat A (index (z (e,false)) (z (e,true))):=by simp only [s,profile,Finset.prod,Multiset.map_map];rfl
       _=_:=by simp [flat,pair]

theorem all_soft (θ:Sample (Fintype.card U)→ℚ)
    (dual:∀m:Col (Fintype.card U),∑s,θ s*row (point s) m=row 1 m) (W:Weights U ℚ):
    (∑s,θ s*soft W (point s))=soft W 1:=by
  unfold soft
  simp_rw [mul_sum];rw [sum_comm];apply sum_congr rfl;intro z _
  calc _=W z*∑s,θ s*row (point s) (profile z):=by
         rw [mul_sum];apply sum_congr rfl;intro s _;rw [tensor];ring
       _=_:=by rw [dual,tensor]

def integer {h:ℕ} (s:Sample h):PermissionClausePath.M:=PermissionUniversalPath.mat*
  PermissionClauseTransfer.transfer 0^(2*s.1.val)*PermissionClauseTransfer.transfer 1^(2*s.2.1.val)*
    PermissionClauseTransfer.transfer 2^(2*s.2.2.val)

theorem actual_grid {h:ℕ} (s:Sample h):(Int.castRingHom ℚ).mapMatrix (integer s)=point s:=by
  let φ:=Int.castRingHom ℚ
  have edge:φ.mapMatrix PermissionUniversalPath.mat=E:=rfl
  have tr (i:Fin 3):φ.mapMatrix (PermissionClauseTransfer.transfer i)=PermissionTransferAxis.base i:=by
    ext a b;exact (PermissionTransferAxis.source i a b).symm
  change φ.mapMatrix (integer s)=_
  simp only [integer,map_mul,map_pow,edge,tr,point,PermissionTransferGrid.grid]

theorem integral (W:Weights U ℤ):
    ∃θ:Sample (Fintype.card U)→ℚ,(∀m:Col (Fintype.card U),∑s,θ s*row (point s) m=row 1 m) ∧
      ∑s,θ s*(soft W (integer s):ℤ)=(soft W 1:ℤ):=by
  obtain ⟨θ,dual⟩:=recover (Fintype.card U)
  refine ⟨θ,dual,?_⟩
  let φ:=Int.castRingHom ℚ
  have eq (A:PermissionClausePath.M):φ (soft W A)=soft (fun z=>φ (W z)) (φ.mapMatrix A):=mapped φ W A
  change (∑s,θ s*φ (soft W (integer s)))=φ (soft W 1)
  have sample_eq (s:Sample (Fintype.card U)):φ (soft W (integer s))=soft (fun z=>φ (W z)) (point s):=
    (eq _).trans (congrArg (soft (fun z=>φ (W z))) (actual_grid s))
  rw [eq 1,map_one];simp only [sample_eq];exact all_soft θ dual _

#print axioms all_soft
#print axioms integral
end Paper7.PermissionTransferResponse
