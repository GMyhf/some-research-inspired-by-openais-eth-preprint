import Paper7.AlgebraPermissionBridgeLocal
import Paper7.AlgebraPermissionBridgeSplit

/-! Detect disconnected subproblems and forbidden endpoint degrees before
trying to split a component. Failure of either test proves exact zero. -/
namespace Paper7.PermissionBridgeLeaf
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeSplit PermissionBridgeLocal

variable {V:Type} [Fintype V] [DecidableEq V] (G:Graph V) (a d:V)

def passes:Bool:=decide (component (shadow G) a=univ ∧ (∀x,x≠a→∃y,G y x=true) ∧ (∀x,x≠d→∃y,G x y=true))

theorem necessary (p:Paths G a d):passes G a d=true:=by
  apply decide_eq_true
  refine ⟨?_,?_,fun x ne=>⟨p.val.val x,p.property.2 x ne⟩⟩
  · apply eq_univ_of_forall
    intro y;by_contra no
    obtain ⟨⟨x,hx,out⟩,_⟩:=crosses (component (shadow G) a) p.val a y (root _ _) no
    have ne:x≠d:=by intro eq;apply out;rw [eq,p.property.1];exact root _ _
    exact out (closed _ _ hx (by simp [shadow,p.property.2 x ne]))
  · intro x ne
    let y:=p.val.val.symm x
    have toX:p.val.val y=x:=p.val.val.apply_symm_apply x
    have diff:y≠d:=fun eq=>ne (toX.symm.trans ((congrArg p.val.val eq).trans p.property.1))
    exact ⟨y,toX ▸ p.property.2 y diff⟩

def leaf : Option ℕ:=if passes G a d then localCount G a d else some 0

theorem sound (k:ℕ) (ok:leaf G a d=some k):k=Nat.card (Paths G a d):=by
  unfold leaf at ok;split at ok
  next=>exact PermissionBridgeLocal.sound G a d k ok
  next no=>
    letI : IsEmpty (Paths G a d):=⟨fun p=>no (necessary G a d p)⟩
    exact (Option.some.inj ok).symm.trans (by simp)

theorem unknown (h:leaf G a d=none):passes G a d=true ∧ localCount G a d=none:=by
  unfold leaf at h;split at h
  next ok=>exact ⟨ok,h⟩
  next=>contradiction

#print axioms necessary
#print axioms sound
end Paper7.PermissionBridgeLeaf
