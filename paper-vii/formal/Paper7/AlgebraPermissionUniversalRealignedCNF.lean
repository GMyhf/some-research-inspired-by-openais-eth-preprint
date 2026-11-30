import Paper7.AlgebraPermissionUniversalAuxFactor
import Paper7.AlgebraPermissionUniversalStrandChild
import Paper7.AlgebraPermissionUniversalWord

/-! The true augmented clause list under the publicly specified
in-bundle matching. Its nominal-word hard contraction supplies the
same 19-power and path matrix as the original integer comparison. -/
namespace Paper7.PermissionUniversalRealignedCNF
open DefinitionalCNF CNFCloning SourceFormula PermissionUniversalAux PermissionUniversalChain PermissionUniversalAuxCNF
  PermissionUniversalAuxPorts PermissionUniversalAuxFactor PermissionUniversalBundleCore PermissionUniversalSoft
  PermissionUniversalPath
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (c:ℕ)

noncomputable def links:((Position F×Target (2*c))×Bool)≃(Position (actual F c)×Bool):=
  (matchAll (2*c)).trans ((wires F c).prodCongr (Equiv.refl Bool))

omit [Fintype V] in
theorem same (z:(Position F×Target (2*c))×Bool→Bool):
    pulled F c (z∘(links F c).symm)=z∘(matchAll (2*c)).symm:=by
  funext q;rcases q with ⟨u,s⟩
  change z ((matchAll (2*c)).symm ((wires F c).symm ((wires F c) u),s))=_
  rw [Equiv.symm_apply_apply];rfl

theorem integer:
    soft (fun z=>PermissionUniversalSoft.formula (actual F c) (z∘(links F c).symm)) mat=
      19^(c*Fintype.card (Position F))*soft (PermissionUniversalSoft.formula F) (mat^(2*c+1)):=by
  simp_rw [PermissionUniversalAuxFactor.formula,same];exact soft_core (PermissionUniversalSoft.formula F) c

theorem word (p:ℕ):soft (fun z=>PermissionUniversalLocal.weights (sideOwner (actual F c)) (PermissionUniversalWord.old (actual F c) p)
      (fun q=>z ((links F c).symm q))) (edge (-1:FinitePrecision.Word p))=
    ((19^(c*Fintype.card (Position F))*soft (PermissionUniversalSoft.formula F) (mat^(2*c+1)):ℤ):FinitePrecision.Word p):=by
  rw [←integer]
  let φ:=Int.castRingHom (FinitePrecision.Word p)
  change _=φ _
  rw [mapped]
  apply congrArg₂ soft
  · funext z;simp [PermissionUniversalLocal.weights,PermissionUniversalWord.old,PermissionUniversalSoft.formula,φ]
  · funext i j;simpa only [mat,map_neg,map_one] using (PermissionUniversalSoft.maps φ (-1:ℤ) i j).symm

omit [Fintype V] in
theorem within (t:Position F×Target (2*c)) (s:Bool):
    ((wires F c).symm ((links F c (t,s)).1)).1=t.1:=by
  change ((wires F c).symm ((wires F c) (t.1,(matchPort (2*c) (t.2,s)).1))).1=t.1
  rw [Equiv.symm_apply_apply]

#print axioms integer
#print axioms word
#print axioms within
end Paper7.PermissionUniversalRealignedCNF
