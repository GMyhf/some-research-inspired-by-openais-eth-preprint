import Paper7.NativeGraphLabelSamples
import Paper7.PermissionBareVacancyRank
import Paper7.PermissionBareTupleFields
import Mathlib.Logic.Equiv.Fin.Basic

/-! Address the complete set of candidate tests by actual dense
indices. Its chronological one-hot prefix count represents the exact
original conditional objective with a common denominator. -/
namespace Paper7.NativeGraphLabels
open MainLayout MainConditional MainAverage PermissionUniversalBundleLabels NativePhysicalSlots.Packing
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {a E V B:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B)
local notation "Jx" => Keys (Fin V) (Fin B)
local notation "W" => NativePhysicalSlots.Packing.Label a

abbrev tests (E a:ℕ):=E*E*(NativePhysicalSlots.Packing.W a)^4
abbrev Case (E a:ℕ):=(Fin E×Fin E)×(Fin 4→NativePhysicalSlots.Packing.Label a)

def words (a:ℕ):(Fin 4→NativePhysicalSlots.Packing.Label a)≃Fin ((NativePhysicalSlots.Packing.W a)^4):=
  ((Equiv.refl (Fin 4)).arrowCongr (finFunctionFinEquiv:NativePhysicalSlots.Packing.Label a≃Fin (NativePhysicalSlots.Packing.W a))).trans finFunctionFinEquiv

def record (E a:ℕ):Case E a≃Fin (tests E a):=(Equiv.prodCongr finProdFinEquiv (words a)).trans finProdFinEquiv
def accepts (p:State Jx W) (u:Case E a):Prop:=sample x y u.1.1 u.1.2 p u.2
noncomputable def score (p:State Jx W):ℕ:=Fintype.card {z:Case E a//accepts x y p z}

theorem as_sum (p:State Jx W):score x y p=∑e:Fin E×Fin E,NativeGraphLabels.hits x y e.1 e.2 p:=by
  classical
  let parts: {z:Case E a//accepts x y p z}≃((e:Fin E×Fin E)×{u:Fin 4→W//sample x y e.1 e.2 p u}):={
    toFun:=fun z=>⟨z.val.1,z.val.2,z.property⟩
    invFun:=fun z=>⟨(z.1,z.2.val),z.2.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  exact (Fintype.card_congr parts).trans Fintype.card_sigma

theorem same_cost (p:State Jx W):cost (test x y) p=(score x y p:ℚ)/(NativePhysicalSlots.Packing.W a)^4:=by
  unfold cost
  rw [as_sum,Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_congr rfl (fun e _=>sampled ..)

noncomputable def flag (p:State Jx W) (s:ℕ):Bool:=
  if hs:s<tests E a then decide (accepts x y p ((record E a).symm ⟨s,hs⟩)) else false

theorem tally (p:State Jx W):PermissionExposedCompactRank.rank (flag x y p) (tests E a)=score x y p:=by
  let f:=flag x y p;let n:=tests E a
  let eq:{j:Fin n//f j.val=true}≃{s:Case E a//accepts x y p s}:=
    Equiv.subtypeEquiv (record E a).symm (fun j=>by
      have h:j.val<tests E a:=j.isLt
      unfold f flag;rw [dif_pos h,decide_eq_true_eq])
  let r:Fin (PermissionExposedCompactRank.rank f n)≃{j:Fin n//f j.val=true}:=(PermissionBareVacancyRank.number f n).symm
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (r.trans eq))

theorem score_bounded (p:State Jx W):score x y p≤tests E a:=by
  exact (Fintype.card_subtype_le _).trans_eq ((Fintype.card_congr (record E a)).trans (Fintype.card_fin _))

end Paper7.NativeGraphLabels
#print axioms Paper7.NativeGraphLabels.same_cost
#print axioms Paper7.NativeGraphLabels.tally
